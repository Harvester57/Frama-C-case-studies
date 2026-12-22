#!/usr/bin/env python3
"""Independent 4-way specification-sync auditor and pure-Python evaluator for
RFC 10024 SecP384r1MLKEM1024 + RFC 8446 Section 7.1/7.3 TLS 1.3 HKDF-SHA-384.

Audits:
  1. Multi-source offline provenance manifest (reference/PROVENANCE_MANIFEST.json)
     pinning NationalSecurityAgency/Foundation@470fd9bf,
     GaloisInc/cryptol-specs@8b74f5fc (5 retained offline ML-KEM Cryptol files),
     usnistgov/ACVP-Server@c719d09b (curated P-384 CDH + invalid-point vectors
     in reference/acvp_kas_ecc_p384.json, FIPS 203 ML-KEM-1024 ACVP manifest,
     and RFC 8446 SHA2-384 TLS 1.3 KDF vectors), plus SHA-256 + byte-size pins
     for all 37 linked sibling files across p384-case-study, sha3-kdf-case-study,
     and mlkem1024-case-study.
  2. Zero-dependency pure-Python evaluators for:
     - SEC 1 / NIST SP 800-56Ar3 P-384 ECDH (canonical < p check, on-curve check)
     - NIST FIPS 203 ML-KEM-1024 (Algorithms 3-18 + Section 7.2/7.3)
     - IETF RFC 10024 SecP384r1MLKEM1024 (IANA group 0x11ED, 1665B shares,
       80B ss_ecdh || ss_mlkem, implicit rejection on tampered ML-KEM ciphertext)
     - IETF RFC 8446 Section 7.1/7.3 TLS_AES_256_GCM_SHA384 HKDF-SHA-384
       (HkdfLabel, HKDF-Expand-Label, Derive-Secret, Early/Derived/Handshake/
       Traffic/Master/App secrets, 32B AES-256-GCM key, 12B IV).
  3. 4-way constant and byte-table synchronization across pinned upstream specs,
     closed ACSL headers, C99 implementation + KAT harness, and Rocq 9.2
     formalization (skipped under --phase0).
  4. Computation and verification of reports/SHA256SUMS.json.
"""

from __future__ import annotations

import argparse
import hashlib
import hmac
import json
import pathlib
import re
import struct
from typing import Any

# ---------------------------------------------------------------------------
# Locked Protocol, Curve, ML-KEM-1024, and TLS 1.3 Constants
# ---------------------------------------------------------------------------

EXPECTED_FOUNDATION_COMMIT = "470fd9bf109e5d6efe4d721bc1da618d67642bc9"
EXPECTED_GALOIS_COMMIT = "8b74f5fc2b77fc7bbb587ba2217990b1963e9d6c"
EXPECTED_ACVP_COMMIT = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
EXPECTED_GALOIS_FILES = 5
EXPECTED_LINKED_SIBLING_FILES = 37
EXPECTED_MIN_VALID_CDH = 4
EXPECTED_MIN_INVALID_POINTS = 4

SECP384R1_MLKEM1024_GROUP_ID = 0x11ED
TLS_AES_256_GCM_SHA384_ID = 0x1302

# NIST P-384 (secp384r1) parameters (FIPS 186-5 / SEC 2)
P384_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFFFF0000000000000000FFFFFFFF
P384_A = P384_P - 3
P384_B = 0xB3312FA7E23EE7E4988E056BE3F82D19181D9C6EFE8141120314088F5013875AC656398D8A2ED19D2A85C8EDD3EC2AEF
P384_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973
P384_GX = 0xAA87CA22BE8B05378EB1C71EF320AD746E1D3B628BA79B9859F741E082542A385502F25DBF55296C3A545E3872760AB7
P384_GY = 0x3617DE4A96262C6F5D9E98BF9292DC29F8F41DBD289A147CE9DA3113B5F0B8C00A60B1CE1D7E819D7A431D7C90EA0E5F
P384_G = (P384_GX, P384_GY)
P384_P_BE = list(P384_P.to_bytes(48, "big"))
P384_N_BE = list(P384_N.to_bytes(48, "big"))

P384_COORD_BYTES = 48
P384_SCALAR_BYTES = 48
P384_UNCOMPRESSED_TAG = 0x04
P384_UNCOMPRESSED_BYTES = 97
P384_ECDH_SS_BYTES = 48

# FIPS 203 ML-KEM-1024 parameters
MLKEM_Q = 3329
MLKEM_N = 256
MLKEM_K = 4
MLKEM_ETA1 = 2
MLKEM_ETA2 = 2
MLKEM_DU = 11
MLKEM_DV = 5
MLKEM_ZETA = 17
MLKEM_EK_BYTES = 1568
MLKEM_DK_PKE_BYTES = 1536
MLKEM_DK_BYTES = 3168
MLKEM_CT_BYTES = 1568
MLKEM_SS_BYTES = 32
MLKEM_F_INVNTT_STD = 3303

# RFC 10024 SecP384r1MLKEM1024 sizes
HYBRID_CLIENT_SHARE_BYTES = P384_UNCOMPRESSED_BYTES + MLKEM_EK_BYTES  # 1665
HYBRID_SERVER_SHARE_BYTES = P384_UNCOMPRESSED_BYTES + MLKEM_CT_BYTES  # 1665
HYBRID_SS_BYTES = P384_ECDH_SS_BYTES + MLKEM_SS_BYTES  # 80

# RFC 8446 Section 7.1 / 7.3 TLS 1.3 SHA-384 constants
TLS13_SHA384_HASH_LEN = 48
TLS13_AES256_GCM_KEY_LEN = 32
TLS13_AES256_GCM_IV_LEN = 12
TLS13_LABEL_PREFIX = b"tls13 "
TLS13_LABEL_PREFIX_LEN = 6
TLS13_MAX_LABEL_LEN = 249
TLS13_MAX_CONTEXT_LEN = 255
TLS13_HKDF_LABEL_MAX_BYTES = 520
TLS13_EMPTY_SHA384 = hashlib.sha384(b"").digest()
TLS13_EMPTY_SHA384_BYTES = list(TLS13_EMPTY_SHA384)
TLS13_REQUIRED_LABELS = (
    "derived",
    "c hs traffic",
    "s hs traffic",
    "c ap traffic",
    "s ap traffic",
    "key",
    "iv",
)


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _bit_rev_7(x: int) -> int:
    r = 0
    for _ in range(7):
        r = (r << 1) | (x & 1)
        x >>= 1
    return r


_ZETAS_STD: list[int] = [pow(MLKEM_ZETA, _bit_rev_7(i), MLKEM_Q) for i in range(128)]
_ZETAS_BASEMUL: list[int] = [pow(MLKEM_ZETA, 2 * _bit_rev_7(i) + 1, MLKEM_Q) for i in range(128)]


# ---------------------------------------------------------------------------
# Pure-Python P-384 ECDH Evaluator (SEC 1 + NIST SP 800-56Ar3)
# ---------------------------------------------------------------------------


class P384Ecdh:
    """Zero-dependency pure-Python SEC 1 / SP 800-56Ar3 P-384 ECDH evaluator."""

    @staticmethod
    def is_lt_p(buf: bytes) -> bool:
        return len(buf) == P384_COORD_BYTES and int.from_bytes(buf, "big") < P384_P

    @staticmethod
    def is_valid_scalar(sk: bytes) -> bool:
        if len(sk) != P384_SCALAR_BYTES:
            return False
        d = int.from_bytes(sk, "big")
        return 1 <= d < P384_N

    @staticmethod
    def is_on_curve(x: int, y: int) -> bool:
        if not (0 <= x < P384_P and 0 <= y < P384_P):
            return False
        return (y * y - (x * x * x + P384_A * x + P384_B)) % P384_P == 0

    @staticmethod
    def ec_add(p1: tuple[int, int] | None, p2: tuple[int, int] | None) -> tuple[int, int] | None:
        if p1 is None:
            return p2
        if p2 is None:
            return p1
        x1, y1 = p1
        x2, y2 = p2
        if x1 == x2:
            if (y1 + y2) % P384_P == 0:
                return None
            lam = (3 * x1 * x1 + P384_A) * pow(2 * y1, -1, P384_P) % P384_P
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, P384_P) % P384_P
        x3 = (lam * lam - x1 - x2) % P384_P
        y3 = (lam * (x1 - x3) - y1) % P384_P
        return (x3, y3)

    @classmethod
    def ec_mul(cls, k: int, pt: tuple[int, int]) -> tuple[int, int] | None:
        res: tuple[int, int] | None = None
        addend: tuple[int, int] | None = pt
        while k > 0:
            if k & 1:
                res = cls.ec_add(res, addend)
            addend = cls.ec_add(addend, addend)
            k >>= 1
        return res

    @staticmethod
    def uncompressed_encode(pt: tuple[int, int]) -> bytes:
        return bytes([P384_UNCOMPRESSED_TAG]) + pt[0].to_bytes(48, "big") + pt[1].to_bytes(48, "big")

    @classmethod
    def uncompressed_decode(cls, pk: bytes) -> tuple[int, int] | None:
        if len(pk) != P384_UNCOMPRESSED_BYTES or pk[0] != P384_UNCOMPRESSED_TAG:
            return None
        xb = pk[1:49]
        yb = pk[49:97]
        if not (cls.is_lt_p(xb) and cls.is_lt_p(yb)):
            return None
        x = int.from_bytes(xb, "big")
        y = int.from_bytes(yb, "big")
        if not cls.is_on_curve(x, y):
            return None
        return (x, y)

    @classmethod
    def keygen(cls, sk: bytes) -> bytes | None:
        if not cls.is_valid_scalar(sk):
            return None
        pt = cls.ec_mul(int.from_bytes(sk, "big"), P384_G)
        if pt is None:
            return None
        return cls.uncompressed_encode(pt)

    @classmethod
    def shared_secret(cls, sk: bytes, peer_pk: bytes) -> bytes | None:
        if not cls.is_valid_scalar(sk):
            return None
        peer_pt = cls.uncompressed_decode(peer_pk)
        if peer_pt is None:
            return None
        pt = cls.ec_mul(int.from_bytes(sk, "big"), peer_pt)
        if pt is None:
            return None
        return pt[0].to_bytes(48, "big")


# ---------------------------------------------------------------------------
# Pure-Python FIPS 203 ML-KEM-1024 Reference Evaluator
# ---------------------------------------------------------------------------


class MlKem1024Ref:
    """Zero-dependency pure-Python NIST FIPS 203 ML-KEM-1024 evaluator."""

    @staticmethod
    def hash_h(s: bytes) -> bytes:
        return hashlib.sha3_256(s).digest()

    @staticmethod
    def hash_g(s: bytes) -> tuple[bytes, bytes]:
        digest = hashlib.sha3_512(s).digest()
        return digest[:32], digest[32:]

    @staticmethod
    def hash_j(s: bytes) -> bytes:
        return hashlib.shake_256(s).digest(32)

    @staticmethod
    def prf(eta: int, s: bytes, b: int) -> bytes:
        return hashlib.shake_256(s + bytes([b])).digest(64 * eta)

    @staticmethod
    def xof(rho: bytes, i: int, j: int, nbytes: int) -> bytes:
        return hashlib.shake_128(rho + bytes([i, j])).digest(nbytes)

    @staticmethod
    def compress(d: int, x: int) -> int:
        return (((x << d) + 1664) // MLKEM_Q) & ((1 << d) - 1)

    @staticmethod
    def decompress(d: int, y: int) -> int:
        return (MLKEM_Q * y + (1 << (d - 1))) >> d

    @staticmethod
    def bytes_to_bits(b: bytes) -> list[int]:
        bits: list[int] = []
        for byte in b:
            for j in range(8):
                bits.append((byte >> j) & 1)
        return bits

    @staticmethod
    def bits_to_bytes(bits: list[int]) -> bytes:
        out = bytearray(len(bits) // 8)
        for i, bit in enumerate(bits):
            out[i // 8] |= bit << (i % 8)
        return bytes(out)

    @classmethod
    def byte_encode(cls, d: int, coeffs: list[int]) -> bytes:
        bits: list[int] = []
        for a in coeffs:
            v = a
            for _ in range(d):
                bits.append(v & 1)
                v >>= 1
        return cls.bits_to_bytes(bits)

    @classmethod
    def byte_decode(cls, d: int, b: bytes) -> list[int]:
        modulus = MLKEM_Q if d == 12 else (1 << d)
        bits = cls.bytes_to_bits(b)
        coeffs: list[int] = []
        for i in range(MLKEM_N):
            val = 0
            for j in range(d):
                val += bits[i * d + j] << j
            coeffs.append(val % modulus)
        return coeffs

    @classmethod
    def byte_decode_12_raw(cls, b: bytes) -> list[int]:
        bits = cls.bytes_to_bits(b)
        coeffs: list[int] = []
        for i in range(MLKEM_N):
            val = 0
            for j in range(12):
                val += bits[i * 12 + j] << j
            coeffs.append(val)
        return coeffs

    @classmethod
    def sample_ntt(cls, rho: bytes, i: int, j: int) -> list[int]:
        stream = cls.xof(rho, i, j, 168 * 6)
        a: list[int] = []
        pos = 0
        while len(a) < MLKEM_N:
            b0, b1, b2 = stream[pos], stream[pos + 1], stream[pos + 2]
            pos += 3
            d1 = b0 + 256 * (b1 & 0x0F)
            d2 = (b1 >> 4) + 16 * b2
            if d1 < MLKEM_Q:
                a.append(d1)
            if d2 < MLKEM_Q and len(a) < MLKEM_N:
                a.append(d2)
        return a

    @classmethod
    def sample_poly_cbd(cls, eta: int, b: bytes) -> list[int]:
        bits = cls.bytes_to_bits(b)
        f: list[int] = []
        for i in range(MLKEM_N):
            x = sum(bits[2 * i * eta + j] for j in range(eta))
            y = sum(bits[2 * i * eta + eta + j] for j in range(eta))
            f.append((x - y) % MLKEM_Q)
        return f

    @staticmethod
    def ntt(f: list[int]) -> list[int]:
        a = list(f)
        idx = 1
        length = 128
        while length >= 2:
            for start in range(0, MLKEM_N, 2 * length):
                zeta = _ZETAS_STD[idx]
                idx += 1
                for j in range(start, start + length):
                    t = (zeta * a[j + length]) % MLKEM_Q
                    a[j + length] = (a[j] - t) % MLKEM_Q
                    a[j] = (a[j] + t) % MLKEM_Q
            length //= 2
        return a

    @staticmethod
    def inv_ntt(f_hat: list[int]) -> list[int]:
        a = list(f_hat)
        idx = 127
        length = 2
        while length <= 128:
            for start in range(0, MLKEM_N, 2 * length):
                zeta = _ZETAS_STD[idx]
                idx -= 1
                for j in range(start, start + length):
                    t = a[j]
                    a[j] = (t + a[j + length]) % MLKEM_Q
                    a[j + length] = (zeta * (a[j + length] - t)) % MLKEM_Q
            length *= 2
        return [(x * MLKEM_F_INVNTT_STD) % MLKEM_Q for x in a]

    @staticmethod
    def multiply_ntts(f_hat: list[int], g_hat: list[int]) -> list[int]:
        h = [0] * MLKEM_N
        for i in range(128):
            a0, a1 = f_hat[2 * i], f_hat[2 * i + 1]
            b0, b1 = g_hat[2 * i], g_hat[2 * i + 1]
            gamma = _ZETAS_BASEMUL[i]
            h[2 * i] = (a0 * b0 + a1 * b1 * gamma) % MLKEM_Q
            h[2 * i + 1] = (a0 * b1 + a1 * b0) % MLKEM_Q
        return h

    @staticmethod
    def poly_add(a: list[int], b: list[int]) -> list[int]:
        return [(x + y) % MLKEM_Q for x, y in zip(a, b, strict=True)]

    @staticmethod
    def poly_sub(a: list[int], b: list[int]) -> list[int]:
        return [(x - y) % MLKEM_Q for x, y in zip(a, b, strict=True)]

    @classmethod
    def check_ek(cls, ek: bytes) -> bool:
        if len(ek) != MLKEM_EK_BYTES:
            return False
        for i in range(MLKEM_K):
            coeffs = cls.byte_decode_12_raw(ek[384 * i : 384 * (i + 1)])
            if any(c >= MLKEM_Q for c in coeffs):
                return False
        return True

    @classmethod
    def check_dk(cls, dk: bytes) -> bool:
        if len(dk) != MLKEM_DK_BYTES:
            return False
        ek_pke = dk[MLKEM_DK_PKE_BYTES : MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES]
        h_ek = dk[MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES : MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES + 32]
        return cls.hash_h(ek_pke) == h_ek

    @classmethod
    def kpke_keygen(cls, d: bytes) -> tuple[bytes, bytes]:
        rho, sigma = cls.hash_g(d + bytes([MLKEM_K]))
        a_hat = [[cls.sample_ntt(rho, j, i) for j in range(MLKEM_K)] for i in range(MLKEM_K)]
        n_cnt = 0
        s: list[list[int]] = []
        for _ in range(MLKEM_K):
            s.append(cls.sample_poly_cbd(MLKEM_ETA1, cls.prf(MLKEM_ETA1, sigma, n_cnt)))
            n_cnt += 1
        e: list[list[int]] = []
        for _ in range(MLKEM_K):
            e.append(cls.sample_poly_cbd(MLKEM_ETA1, cls.prf(MLKEM_ETA1, sigma, n_cnt)))
            n_cnt += 1
        s_hat = [cls.ntt(p) for p in s]
        e_hat = [cls.ntt(p) for p in e]
        t_hat: list[list[int]] = []
        for i in range(MLKEM_K):
            acc = [0] * MLKEM_N
            for j in range(MLKEM_K):
                acc = cls.poly_add(acc, cls.multiply_ntts(a_hat[i][j], s_hat[j]))
            t_hat.append(cls.poly_add(acc, e_hat[i]))
        ek_pke = b"".join(cls.byte_encode(12, p) for p in t_hat) + rho
        dk_pke = b"".join(cls.byte_encode(12, p) for p in s_hat)
        return ek_pke, dk_pke

    @classmethod
    def kpke_encrypt(cls, ek_pke: bytes, m: bytes, r: bytes) -> bytes:
        t_hat = [cls.byte_decode(12, ek_pke[384 * i : 384 * (i + 1)]) for i in range(MLKEM_K)]
        rho = ek_pke[384 * MLKEM_K : 384 * MLKEM_K + 32]
        a_hat = [[cls.sample_ntt(rho, j, i) for j in range(MLKEM_K)] for i in range(MLKEM_K)]
        n_cnt = 0
        y: list[list[int]] = []
        for _ in range(MLKEM_K):
            y.append(cls.sample_poly_cbd(MLKEM_ETA1, cls.prf(MLKEM_ETA1, r, n_cnt)))
            n_cnt += 1
        e1: list[list[int]] = []
        for _ in range(MLKEM_K):
            e1.append(cls.sample_poly_cbd(MLKEM_ETA2, cls.prf(MLKEM_ETA2, r, n_cnt)))
            n_cnt += 1
        e2 = cls.sample_poly_cbd(MLKEM_ETA2, cls.prf(MLKEM_ETA2, r, n_cnt))
        y_hat = [cls.ntt(p) for p in y]
        u: list[list[int]] = []
        for i in range(MLKEM_K):
            acc = [0] * MLKEM_N
            for j in range(MLKEM_K):
                acc = cls.poly_add(acc, cls.multiply_ntts(a_hat[j][i], y_hat[j]))
            u.append(cls.poly_add(cls.inv_ntt(acc), e1[i]))
        mu = [cls.decompress(1, c) for c in cls.byte_decode(1, m)]
        acc_v = [0] * MLKEM_N
        for i in range(MLKEM_K):
            acc_v = cls.poly_add(acc_v, cls.multiply_ntts(t_hat[i], y_hat[i]))
        v = cls.poly_add(cls.poly_add(cls.inv_ntt(acc_v), e2), mu)
        c1 = b"".join(cls.byte_encode(MLKEM_DU, [cls.compress(MLKEM_DU, x) for x in u[i]]) for i in range(MLKEM_K))
        c2 = cls.byte_encode(MLKEM_DV, [cls.compress(MLKEM_DV, x) for x in v])
        return c1 + c2

    @classmethod
    def kpke_decrypt(cls, dk_pke: bytes, c: bytes) -> bytes:
        c1_len = 32 * MLKEM_DU * MLKEM_K
        c1, c2 = c[:c1_len], c[c1_len:]
        u = [
            [
                cls.decompress(MLKEM_DU, x)
                for x in cls.byte_decode(MLKEM_DU, c1[32 * MLKEM_DU * i : 32 * MLKEM_DU * (i + 1)])
            ]
            for i in range(MLKEM_K)
        ]
        v = [cls.decompress(MLKEM_DV, x) for x in cls.byte_decode(MLKEM_DV, c2)]
        s_hat = [cls.byte_decode(12, dk_pke[384 * i : 384 * (i + 1)]) for i in range(MLKEM_K)]
        acc = [0] * MLKEM_N
        for i in range(MLKEM_K):
            acc = cls.poly_add(acc, cls.multiply_ntts(s_hat[i], cls.ntt(u[i])))
        w = cls.poly_sub(v, cls.inv_ntt(acc))
        return cls.byte_encode(1, [cls.compress(1, x) for x in w])

    @classmethod
    def keygen_internal(cls, d: bytes, z: bytes) -> tuple[bytes, bytes]:
        ek_pke, dk_pke = cls.kpke_keygen(d)
        ek = ek_pke
        dk = dk_pke + ek + cls.hash_h(ek) + z
        return ek, dk

    @classmethod
    def encaps_internal(cls, ek: bytes, m: bytes) -> tuple[bytes, bytes]:
        k_shared, r = cls.hash_g(m + cls.hash_h(ek))
        c = cls.kpke_encrypt(ek, m, r)
        return k_shared, c

    @classmethod
    def decaps_internal(cls, dk: bytes, c: bytes) -> tuple[bytes, bool]:
        dk_pke = dk[:MLKEM_DK_PKE_BYTES]
        ek_pke = dk[MLKEM_DK_PKE_BYTES : MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES]
        h = dk[MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES : MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES + 32]
        z = dk[MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES + 32 : MLKEM_DK_BYTES]
        m_prime = cls.kpke_decrypt(dk_pke, c)
        k_prime, r_prime = cls.hash_g(m_prime + h)
        k_bar = cls.hash_j(z + c)
        c_prime = cls.kpke_encrypt(ek_pke, m_prime, r_prime)
        if c == c_prime:
            return k_prime, False
        return k_bar, True


# ---------------------------------------------------------------------------
# Pure-Python RFC 10024 SecP384r1MLKEM1024 + RFC 8446 TLS 1.3 HKDF-SHA-384
# ---------------------------------------------------------------------------


class SecP384r1MlKem1024Hybrid:
    """RFC 10024 SecP384r1MLKEM1024 hybrid KEM evaluator (IANA group 0x11ED)."""

    @staticmethod
    def client_keygen(ec_sk: bytes, mlkem_d: bytes, mlkem_z: bytes) -> tuple[bytes, bytes] | None:
        ec_pk = P384Ecdh.keygen(ec_sk)
        if ec_pk is None or len(mlkem_d) != 32 or len(mlkem_z) != 32:
            return None
        ek, dk = MlKem1024Ref.keygen_internal(mlkem_d, mlkem_z)
        return ec_pk + ek, dk

    @staticmethod
    def server_encaps(ec_sk: bytes, mlkem_m: bytes, client_share: bytes) -> tuple[bytes, bytes] | None:
        if len(client_share) != HYBRID_CLIENT_SHARE_BYTES or len(mlkem_m) != 32:
            return None
        client_ec_pk = client_share[:P384_UNCOMPRESSED_BYTES]
        client_ek = client_share[P384_UNCOMPRESSED_BYTES:]
        if not MlKem1024Ref.check_ek(client_ek):
            return None
        server_ec_pk = P384Ecdh.keygen(ec_sk)
        ss_ecdh = P384Ecdh.shared_secret(ec_sk, client_ec_pk)
        if server_ec_pk is None or ss_ecdh is None:
            return None
        ss_mlkem, ct = MlKem1024Ref.encaps_internal(client_ek, mlkem_m)
        return server_ec_pk + ct, ss_ecdh + ss_mlkem

    @staticmethod
    def client_decaps(ec_sk: bytes, mlkem_dk: bytes, server_share: bytes) -> tuple[bytes, bool] | None:
        if len(server_share) != HYBRID_SERVER_SHARE_BYTES:
            return None
        if not MlKem1024Ref.check_dk(mlkem_dk):
            return None
        server_ec_pk = server_share[:P384_UNCOMPRESSED_BYTES]
        ct = server_share[P384_UNCOMPRESSED_BYTES:]
        ss_ecdh = P384Ecdh.shared_secret(ec_sk, server_ec_pk)
        if ss_ecdh is None:
            return None
        ss_mlkem, implicit_reject = MlKem1024Ref.decaps_internal(mlkem_dk, ct)
        return ss_ecdh + ss_mlkem, implicit_reject


class Tls13HkdfSha384:
    """RFC 8446 Section 7.1 / 7.3 TLS_AES_256_GCM_SHA384 key schedule evaluator."""

    @staticmethod
    def hkdf_extract(salt: bytes, ikm: bytes) -> bytes:
        return hmac.new(salt, ikm, hashlib.sha384).digest()

    @staticmethod
    def hkdf_expand(prk: bytes, info: bytes, length: int) -> bytes:
        out = bytearray()
        t = b""
        counter = 1
        while len(out) < length:
            t = hmac.new(prk, t + info + bytes([counter]), hashlib.sha384).digest()
            out.extend(t)
            counter += 1
        return bytes(out[:length])

    @staticmethod
    def build_hkdf_label(length: int, label: bytes, context: bytes) -> bytes:
        if length > 0xFFFF or len(label) > TLS13_MAX_LABEL_LEN or len(context) > TLS13_MAX_CONTEXT_LEN:
            raise ValueError("HkdfLabel parameter out of RFC 8446 bounds")
        full_label = TLS13_LABEL_PREFIX + label
        return struct.pack("!H", length) + bytes([len(full_label)]) + full_label + bytes([len(context)]) + context

    @classmethod
    def hkdf_expand_label(cls, secret: bytes, label: bytes, context: bytes, length: int) -> bytes:
        hkdf_label = cls.build_hkdf_label(length, label, context)
        return cls.hkdf_expand(secret, hkdf_label, length)

    @classmethod
    def derive_secret(cls, secret: bytes, label: bytes, transcript_hash: bytes) -> bytes:
        return cls.hkdf_expand_label(secret, label, transcript_hash, TLS13_SHA384_HASH_LEN)

    @classmethod
    def derive_traffic_keys(cls, traffic_secret: bytes) -> tuple[bytes, bytes]:
        key = cls.hkdf_expand_label(traffic_secret, b"key", b"", TLS13_AES256_GCM_KEY_LEN)
        iv = cls.hkdf_expand_label(traffic_secret, b"iv", b"", TLS13_AES256_GCM_IV_LEN)
        return key, iv

    @classmethod
    def derive_handshake_keys(
        cls,
        psk: bytes | None,
        shared_secret: bytes,
        ch_sh_hash: bytes,
    ) -> dict[str, bytes]:
        zero48 = b"\x00" * TLS13_SHA384_HASH_LEN
        ikm_early = zero48 if (psk is None or len(psk) == 0) else psk
        early_secret = cls.hkdf_extract(zero48, ikm_early)
        derived_early = cls.derive_secret(early_secret, b"derived", TLS13_EMPTY_SHA384)
        handshake_secret = cls.hkdf_extract(derived_early, shared_secret)
        c_hs = cls.derive_secret(handshake_secret, b"c hs traffic", ch_sh_hash)
        s_hs = cls.derive_secret(handshake_secret, b"s hs traffic", ch_sh_hash)
        c_key, c_iv = cls.derive_traffic_keys(c_hs)
        s_key, s_iv = cls.derive_traffic_keys(s_hs)
        return {
            "early_secret": early_secret,
            "derived_early": derived_early,
            "handshake_secret": handshake_secret,
            "client_hs_traffic_secret": c_hs,
            "server_hs_traffic_secret": s_hs,
            "client_hs_key": c_key,
            "client_hs_iv": c_iv,
            "server_hs_key": s_key,
            "server_hs_iv": s_iv,
        }

    @classmethod
    def derive_app_keys(cls, handshake_secret: bytes, sf_hash: bytes) -> dict[str, bytes]:
        zero48 = b"\x00" * TLS13_SHA384_HASH_LEN
        derived_hs = cls.derive_secret(handshake_secret, b"derived", TLS13_EMPTY_SHA384)
        master_secret = cls.hkdf_extract(derived_hs, zero48)
        c_ap = cls.derive_secret(master_secret, b"c ap traffic", sf_hash)
        s_ap = cls.derive_secret(master_secret, b"s ap traffic", sf_hash)
        c_key, c_iv = cls.derive_traffic_keys(c_ap)
        s_key, s_iv = cls.derive_traffic_keys(s_ap)
        return {
            "derived_hs": derived_hs,
            "master_secret": master_secret,
            "client_app_traffic_secret_0": c_ap,
            "server_app_traffic_secret_0": s_ap,
            "client_app_key": c_key,
            "client_app_iv": c_iv,
            "server_app_key": s_key,
            "server_app_iv": s_iv,
        }


# ---------------------------------------------------------------------------
# Provenance Manifest & Offline Cryptol Spec Audit
# ---------------------------------------------------------------------------


def verify_galois_cryptol_params(case_dir: pathlib.Path) -> dict[str, int]:
    """Parse ML-KEM-1024 parameters directly from retained offline Galois Cryptol files."""
    spec_cry = (case_dir / "reference" / "galois_mlkem_cryptol" / "Specification.cry").read_text(encoding="utf-8")
    inst_cry = (case_dir / "reference" / "galois_mlkem_cryptol" / "Instantiations" / "ML_KEM1024.cry").read_text(
        encoding="utf-8"
    )

    def _find_int(text: str, pattern: str, label: str) -> int:
        m = re.search(pattern, text)
        if not m:
            raise RuntimeError(f"Could not parse Galois Cryptol parameter {label}")
        return int(m.group(1), 0)

    params = {
        "n": _find_int(spec_cry, r"\btype\s+n\s*=\s*(\d+)", "n"),
        "q": _find_int(spec_cry, r"\btype\s+q\s*=\s*(\d+)", "q"),
        "zeta": _find_int(spec_cry, r"\bzeta\s*=\s*(\d+)\s*:\s*Z\s+q", "zeta"),
        "k": _find_int(inst_cry, r"\btype\s+k\s*=\s*(\d+)", "k"),
        "eta_1": _find_int(inst_cry, r"\btype\s+eta_1\s*=\s*(\d+)", "eta_1"),
        "eta_2": _find_int(inst_cry, r"\btype\s+eta_2\s*=\s*(\d+)", "eta_2"),
        "d_u": _find_int(inst_cry, r"\btype\s+d_u\s*=\s*(\d+)", "d_u"),
        "d_v": _find_int(inst_cry, r"\btype\s+d_v\s*=\s*(\d+)", "d_v"),
    }
    expected = {
        "n": MLKEM_N,
        "q": MLKEM_Q,
        "zeta": MLKEM_ZETA,
        "k": MLKEM_K,
        "eta_1": MLKEM_ETA1,
        "eta_2": MLKEM_ETA2,
        "d_u": MLKEM_DU,
        "d_v": MLKEM_DV,
    }
    if params != expected:
        raise RuntimeError(f"Galois Cryptol ML-KEM-1024 parameter mismatch: got {params}, expected {expected}")
    return params


def verify_provenance_manifest(case_dir: pathlib.Path) -> dict[str, Any]:
    repo_root = case_dir.parent
    manifest_path = case_dir / "reference" / "PROVENANCE_MANIFEST.json"
    acvp_p384_path = case_dir / "reference" / "acvp_kas_ecc_p384.json"
    if not manifest_path.is_file():
        raise RuntimeError(f"Missing {manifest_path}")
    if not acvp_p384_path.is_file():
        raise RuntimeError(f"Missing {acvp_p384_path}")

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    acvp_p384 = json.loads(acvp_p384_path.read_text(encoding="utf-8"))

    sources = manifest["upstream_sources"]
    if sources["nsa_foundation"]["commit_sha"] != EXPECTED_FOUNDATION_COMMIT:
        raise RuntimeError("Unexpected NSA Foundation commit SHA in PROVENANCE_MANIFEST.json")
    if sources["galois_cryptol_specs"]["commit_sha"] != EXPECTED_GALOIS_COMMIT:
        raise RuntimeError("Unexpected Galois cryptol-specs commit SHA in PROVENANCE_MANIFEST.json")
    if sources["nist_acvp_server"]["commit_sha"] != EXPECTED_ACVP_COMMIT:
        raise RuntimeError("Unexpected NIST ACVP-Server commit SHA in PROVENANCE_MANIFEST.json")
    if acvp_p384.get("upstream_commit") != EXPECTED_ACVP_COMMIT:
        raise RuntimeError("Unexpected NIST ACVP-Server commit SHA in acvp_kas_ecc_p384.json")

    # Verify protocol parameters pinned in manifest
    pp = manifest["protocol_parameters"]
    if pp.get("iana_named_group_id_int") != SECP384R1_MLKEM1024_GROUP_ID:
        raise RuntimeError("IANA group ID mismatch in PROVENANCE_MANIFEST.json")
    if pp.get("hybrid_client_share_bytes") != HYBRID_CLIENT_SHARE_BYTES:
        raise RuntimeError("Hybrid client share size mismatch in PROVENANCE_MANIFEST.json")
    if pp.get("hybrid_server_share_bytes") != HYBRID_SERVER_SHARE_BYTES:
        raise RuntimeError("Hybrid server share size mismatch in PROVENANCE_MANIFEST.json")
    if pp.get("hybrid_ss_bytes") != HYBRID_SS_BYTES:
        raise RuntimeError("Hybrid shared secret size mismatch in PROVENANCE_MANIFEST.json")
    if pp.get("tls13_empty_sha384") != TLS13_EMPTY_SHA384.hex():
        raise RuntimeError("TLS 1.3 empty SHA-384 mismatch in PROVENANCE_MANIFEST.json")

    # Verify retained Galois Cryptol files (SHA-256 + bytes)
    galois_files: dict[str, Any] = sources["galois_cryptol_specs"]["retained_files"]
    if len(galois_files) != EXPECTED_GALOIS_FILES:
        raise RuntimeError(f"Expected {EXPECTED_GALOIS_FILES} Galois Cryptol files, got {len(galois_files)}")
    for upstream_rel, meta in galois_files.items():
        local_file = case_dir / meta["local_path"]
        if not local_file.is_file():
            raise RuntimeError(f"Missing retained Galois Cryptol file: {local_file}")
        if sha256_file(local_file) != meta["sha256"]:
            raise RuntimeError(f"SHA-256 mismatch for Galois file {upstream_rel}")
        if local_file.stat().st_size != meta["bytes"]:
            raise RuntimeError(f"Byte-size mismatch for Galois file {upstream_rel}")
    galois_params = verify_galois_cryptol_params(case_dir)

    # Verify local acvp_kas_ecc_p384.json pin + raw ACVP source metadata
    local_p384_pin = sources["nist_acvp_server"]["local_p384_vectors"]
    if sha256_file(acvp_p384_path) != local_p384_pin["sha256"]:
        raise RuntimeError("SHA-256 mismatch for reference/acvp_kas_ecc_p384.json")
    if acvp_p384_path.stat().st_size != local_p384_pin["bytes"]:
        raise RuntimeError("Byte-size mismatch for reference/acvp_kas_ecc_p384.json")
    raw_acvp_files: dict[str, Any] = sources["nist_acvp_server"]["raw_source_files"]
    for key, meta in raw_acvp_files.items():
        if not isinstance(meta.get("sha256"), str) or len(meta["sha256"]) != 64:
            raise RuntimeError(f"Invalid SHA-256 for raw ACVP source {key}")
        if EXPECTED_ACVP_COMMIT not in str(meta.get("url", "")):
            raise RuntimeError(f"Raw ACVP source URL for {key} does not pin commit {EXPECTED_ACVP_COMMIT}")

    # Verify sibling manifests commits
    for rel in sources["nsa_foundation"]["sibling_manifests"]:
        sib_m = json.loads((repo_root / rel).read_text(encoding="utf-8"))
        if sib_m.get("commit_sha") != EXPECTED_FOUNDATION_COMMIT:
            raise RuntimeError(f"Sibling Foundation manifest {rel} commit mismatch")
    mlkem_sib_m = json.loads(
        (repo_root / sources["nist_acvp_server"]["sibling_mlkem_manifest"]).read_text(encoding="utf-8")
    )
    if mlkem_sib_m.get("upstream_commit") != EXPECTED_ACVP_COMMIT:
        raise RuntimeError("Sibling ML-KEM ACVP manifest commit mismatch")

    # Verify all linked sibling C, Rocq, and reference files across all 3 sibling case studies
    linked: dict[str, Any] = manifest["linked_sibling_files"]
    if len(linked) != EXPECTED_LINKED_SIBLING_FILES or manifest.get("linked_sibling_files_count") != len(linked):
        raise RuntimeError(f"Expected {EXPECTED_LINKED_SIBLING_FILES} linked sibling files, found {len(linked)}")
    for rel, meta in linked.items():
        target = repo_root / rel
        if not target.is_file():
            raise RuntimeError(f"Missing linked sibling file: {target}")
        actual_sha = sha256_file(target)
        actual_bytes = target.stat().st_size
        if actual_sha != meta["sha256"]:
            raise RuntimeError(
                f"Linked sibling SHA-256 mismatch for {rel}: expected {meta['sha256']}, got {actual_sha}"
            )
        if actual_bytes != meta["bytes"]:
            raise RuntimeError(f"Linked sibling size mismatch for {rel}: expected {meta['bytes']}, got {actual_bytes}")

    return {
        "foundation_commit": EXPECTED_FOUNDATION_COMMIT,
        "galois_commit": EXPECTED_GALOIS_COMMIT,
        "galois_files_verified": len(galois_files),
        "galois_mlkem1024_params_verified": galois_params,
        "acvp_commit": EXPECTED_ACVP_COMMIT,
        "acvp_raw_source_files_pinned": len(raw_acvp_files),
        "linked_sibling_files_verified": len(linked),
        "_manifest": manifest,
        "_acvp_p384": acvp_p384,
    }


# ---------------------------------------------------------------------------
# Pure-Python Cryptographic Evaluation Against All Pinned Vectors
# ---------------------------------------------------------------------------


def eval_all_vectors(manifest: dict[str, Any], acvp_p384: dict[str, Any]) -> dict[str, Any]:
    # 1. P-384 CDH valid vectors
    valid_cdh = acvp_p384["valid_cdh_vectors"]
    if len(valid_cdh) < EXPECTED_MIN_VALID_CDH:
        raise RuntimeError(f"Expected at least {EXPECTED_MIN_VALID_CDH} valid P-384 CDH vectors")
    for vec in valid_cdh:
        d_cli = bytes.fromhex(vec["d_client"])
        d_srv = bytes.fromhex(vec["d_server"])
        pk_cli = P384Ecdh.keygen(d_cli)
        pk_srv = P384Ecdh.keygen(d_srv)
        if pk_cli is None or pk_cli.hex() != vec["pk_client_uncompressed"]:
            raise RuntimeError(f"P-384 client keygen mismatch on {vec['id']}")
        if pk_srv is None or pk_srv.hex() != vec["pk_server_uncompressed"]:
            raise RuntimeError(f"P-384 server keygen mismatch on {vec['id']}")
        ss_cli = P384Ecdh.shared_secret(d_cli, pk_srv)
        ss_srv = P384Ecdh.shared_secret(d_srv, pk_cli)
        if ss_cli is None or ss_srv is None or ss_cli != ss_srv or ss_cli.hex() != vec["z"]:
            raise RuntimeError(f"P-384 CDH mismatch on {vec['id']}")

    # 2. P-384 invalid-point vectors + scalar boundaries
    invalid_pts = acvp_p384["invalid_point_vectors"]
    if len(invalid_pts) < EXPECTED_MIN_INVALID_POINTS:
        raise RuntimeError(f"Expected at least {EXPECTED_MIN_INVALID_POINTS} invalid P-384 point vectors")
    noncanon_checked = False
    for vec in invalid_pts:
        pk = bytes.fromhex(vec["pk_uncompressed"])
        if P384Ecdh.uncompressed_decode(pk) is not None or vec["testPassed"] is not False:
            raise RuntimeError(f"Invalid P-384 point unexpectedly accepted: {vec['id']}")
        if vec["id"] == "neg_p384_noncanonical_x_eq_p":
            x_raw = int.from_bytes(pk[1:49], "big")
            y_raw = int.from_bytes(pk[49:97], "big")
            if x_raw != P384_P or not P384Ecdh.is_on_curve(x_raw % P384_P, y_raw):
                raise RuntimeError("Non-canonical witness invariant violated")
            noncanon_checked = True
    if not noncanon_checked:
        raise RuntimeError("Missing neg_p384_noncanonical_x_eq_p witness")
    if P384Ecdh.is_valid_scalar(b"\x00" * 48) or P384Ecdh.is_valid_scalar(P384_N.to_bytes(48, "big")):
        raise RuntimeError("P-384 scalar boundary check failed for sk=0 or sk=n")

    # 3. RFC 10024 SecP384r1MLKEM1024 hybrid golden vector + tamper test
    hv = manifest["golden_vectors"]["hybrid_rfc10024_vec0"]
    cli_ec_sk = bytes.fromhex(hv["client_ec_sk"])
    srv_ec_sk = bytes.fromhex(hv["server_ec_sk"])
    mlkem_d = bytes.fromhex(hv["mlkem_d"])
    mlkem_z = bytes.fromhex(hv["mlkem_z"])
    mlkem_m = bytes.fromhex(hv["mlkem_m"])

    cg = SecP384r1MlKem1024Hybrid.client_keygen(cli_ec_sk, mlkem_d, mlkem_z)
    if cg is None:
        raise RuntimeError("Hybrid client_keygen failed on golden vector")
    client_share, mlkem_dk = cg
    if len(client_share) != HYBRID_CLIENT_SHARE_BYTES or client_share.hex() != hv["client_share_hex"]:
        raise RuntimeError("Hybrid client_share mismatch on golden vector")
    if hashlib.sha256(client_share).hexdigest() != hv["client_share_sha256"]:
        raise RuntimeError("Hybrid client_share SHA-256 mismatch")
    if hashlib.sha256(mlkem_dk).hexdigest() != hv["mlkem_dk_sha256"]:
        raise RuntimeError("Hybrid mlkem_dk SHA-256 mismatch")

    se = SecP384r1MlKem1024Hybrid.server_encaps(srv_ec_sk, mlkem_m, client_share)
    if se is None:
        raise RuntimeError("Hybrid server_encaps failed on golden vector")
    server_share, ss_server = se
    if len(server_share) != HYBRID_SERVER_SHARE_BYTES or server_share.hex() != hv["server_share_hex"]:
        raise RuntimeError("Hybrid server_share mismatch on golden vector")
    if hashlib.sha256(server_share).hexdigest() != hv["server_share_sha256"]:
        raise RuntimeError("Hybrid server_share SHA-256 mismatch")

    cd = SecP384r1MlKem1024Hybrid.client_decaps(cli_ec_sk, mlkem_dk, server_share)
    if cd is None:
        raise RuntimeError("Hybrid client_decaps failed on golden vector")
    ss_client, rej = cd
    if rej is not False or ss_client != ss_server or ss_client.hex() != hv["hybrid_ss"]:
        raise RuntimeError("Hybrid client/server shared secret mismatch")
    if ss_client[:48].hex() != hv["ss_ecdh"] or ss_client[48:].hex() != hv["ss_mlkem"]:
        raise RuntimeError("Hybrid SP 800-56Cr2 ss_ecdh || ss_mlkem ordering mismatch")

    # Tamper ML-KEM ciphertext byte 0 (offset 97 in server_share)
    tampered_share = server_share[:97] + bytes([server_share[97] ^ 0x01]) + server_share[98:]
    cd_tamp = SecP384r1MlKem1024Hybrid.client_decaps(cli_ec_sk, mlkem_dk, tampered_share)
    if cd_tamp is None:
        raise RuntimeError("Hybrid client_decaps returned None on valid P-384 + tampered ML-KEM ct")
    ss_tamp, rej_tamp = cd_tamp
    tamp_exp = hv["tampered_ct_byte0_xor_0x01"]
    if rej_tamp is not True or ss_tamp[:48].hex() != hv["ss_ecdh"]:
        raise RuntimeError("Hybrid tampered ML-KEM ciphertext did not preserve ss_ecdh + implicit reject")
    if ss_tamp[48:].hex() != tamp_exp["ss_mlkem_implicit_reject"] or ss_tamp.hex() != tamp_exp["hybrid_ss_tampered"]:
        raise RuntimeError("Hybrid tampered ML-KEM implicit rejection secret mismatch")

    # 4. RFC 8446 Section 7.1 / 7.3 TLS 1.3 HKDF-SHA-384 golden vector
    tv = manifest["golden_vectors"]["tls13_rfc8446_sha384_vec0"]
    ch_sh_hash = hashlib.sha384(tv["ch_sh_transcript_ascii"].encode("ascii")).digest()
    sf_hash = hashlib.sha384(tv["sf_transcript_ascii"].encode("ascii")).digest()
    if ch_sh_hash.hex() != tv["ch_sh_hash"] or sf_hash.hex() != tv["sf_hash"]:
        raise RuntimeError("TLS 1.3 transcript hash mismatch")
    hs_keys = Tls13HkdfSha384.derive_handshake_keys(None, ss_client, ch_sh_hash)
    for k, val in hs_keys.items():
        if val.hex() != tv[k]:
            raise RuntimeError(f"TLS 1.3 handshake key schedule mismatch on {k}")
    app_keys = Tls13HkdfSha384.derive_app_keys(hs_keys["handshake_secret"], sf_hash)
    for k, val in app_keys.items():
        if val.hex() != tv[k]:
            raise RuntimeError(f"TLS 1.3 application key schedule mismatch on {k}")
    tamp_hs = Tls13HkdfSha384.hkdf_extract(hs_keys["derived_early"], ss_tamp)
    if tamp_hs.hex() != tamp_exp["tampered_handshake_secret"] or tamp_hs == hs_keys["handshake_secret"]:
        raise RuntimeError("TLS 1.3 tampered handshake secret mismatch")

    # 5. Official NIST ACVP TLS-v1.3-KDF-RFC8446 SHA2-384 vectors
    acvp_tls = manifest["golden_vectors"]["acvp_tls13_rfc8446_sha384"]
    for vec in acvp_tls:
        hs_k = Tls13HkdfSha384.derive_handshake_keys(
            bytes.fromhex(vec["psk"]),
            bytes.fromhex(vec["dhe"]),
            bytes.fromhex(vec["ch_sh_hash"]),
        )
        app_k = Tls13HkdfSha384.derive_app_keys(hs_k["handshake_secret"], bytes.fromhex(vec["sf_hash"]))
        if (
            hs_k["client_hs_traffic_secret"].hex() != vec["client_hs_traffic_secret"]
            or hs_k["server_hs_traffic_secret"].hex() != vec["server_hs_traffic_secret"]
            or app_k["client_app_traffic_secret_0"].hex() != vec["client_app_traffic_secret_0"]
            or app_k["server_app_traffic_secret_0"].hex() != vec["server_app_traffic_secret_0"]
        ):
            raise RuntimeError(f"NIST ACVP TLS 1.3 SHA2-384 mismatch on {vec['id']}")

    return {
        "p384_valid_cdh_passed": len(valid_cdh),
        "p384_invalid_points_rejected": len(invalid_pts),
        "p384_scalar_boundaries_rejected": True,
        "hybrid_rfc10024_golden_passed": True,
        "hybrid_tampered_ct_implicit_reject_passed": True,
        "tls13_rfc8446_golden_passed": True,
        "acvp_tls13_sha384_vectors_passed": len(acvp_tls),
    }


# ---------------------------------------------------------------------------
# 4-Way Constant, Table, and KAT Synchronization Audit (Ref/ACSL/C99/Rocq)
# ---------------------------------------------------------------------------


def _eval_acsl_ternary_table(body: str, var: str, count: int) -> list[int]:
    """Evaluate a pure ACSL ternary decision-tree logic function on 0 .. count-1."""
    expr = re.sub(r"//[^\n]*", "", body)
    expr = re.sub(r"\(\s*(?:u?int(?:8|16|32|64)_t|integer)\s*\)", "", expr)
    expr = re.sub(r"\b(0x[0-9a-fA-F]+|\d+)[uUlL]+\b", r"\1", expr)
    tokens = re.findall(r"0x[0-9a-fA-F]+|\d+|<=|>=|==|!=|&&|\|\||[A-Za-z_][A-Za-z0-9_]*|[?:()<>+-]", expr)
    pos = 0

    def parse_ternary(env: dict[str, int]) -> int:
        nonlocal pos
        val = parse_or(env)
        if pos < len(tokens) and tokens[pos] == "?":
            pos += 1
            then_val = parse_ternary(env)
            if pos >= len(tokens) or tokens[pos] != ":":
                raise RuntimeError("Malformed ternary expression in ACSL logic table")
            pos += 1
            else_val = parse_ternary(env)
            return then_val if val != 0 else else_val
        return val

    def parse_or(env: dict[str, int]) -> int:
        nonlocal pos
        val = parse_and(env)
        while pos < len(tokens) and tokens[pos] == "||":
            pos += 1
            rhs = parse_and(env)
            val = 1 if (val != 0 or rhs != 0) else 0
        return val

    def parse_and(env: dict[str, int]) -> int:
        nonlocal pos
        val = parse_cmp(env)
        while pos < len(tokens) and tokens[pos] == "&&":
            pos += 1
            rhs = parse_cmp(env)
            val = 1 if (val != 0 and rhs != 0) else 0
        return val

    def parse_cmp(env: dict[str, int]) -> int:
        nonlocal pos
        val = parse_primary(env)
        if pos < len(tokens) and tokens[pos] in ("==", "!=", "<=", ">=", "<", ">"):
            op = tokens[pos]
            pos += 1
            rhs = parse_primary(env)
            if op == "==":
                return 1 if val == rhs else 0
            if op == "!=":
                return 1 if val != rhs else 0
            if op == "<=":
                return 1 if val <= rhs else 0
            if op == ">=":
                return 1 if val >= rhs else 0
            if op == "<":
                return 1 if val < rhs else 0
            return 1 if val > rhs else 0
        return val

    def parse_primary(env: dict[str, int]) -> int:
        nonlocal pos
        if pos >= len(tokens):
            raise RuntimeError("Unexpected end of ACSL ternary expression")
        tok = tokens[pos]
        if tok == "(":
            pos += 1
            val = parse_ternary(env)
            if pos >= len(tokens) or tokens[pos] != ")":
                raise RuntimeError("Unclosed parenthesis in ACSL ternary expression")
            pos += 1
            return val
        if tok == "-":
            pos += 1
            return -parse_primary(env)
        pos += 1
        if tok == var:
            return env[var]
        return int(tok, 0)

    out: list[int] = []
    for idx in range(count):
        pos = 0
        out.append(parse_ternary({var: idx}))
    return out


def extract_c_macro_int(text: str, name: str) -> int:
    m = re.search(rf"#define\s+{re.escape(name)}\s+\(?\s*(-?(?:0x[0-9a-fA-F]+|\d+))[uUlL]*\s*\)?", text)
    if not m:
        raise RuntimeError(f"Could not locate C macro {name}")
    return int(m.group(1), 0)


def extract_c_macro_bytes(text: str, name: str, expected_len: int) -> list[int]:
    m = re.search(rf"#define\s+{re.escape(name)}\s*\\\s*\n(.*?)\}}", text, re.DOTALL)
    if not m:
        raise RuntimeError(f"Could not locate C initializer macro {name}")
    body = re.sub(r"/\*.*?\*/", "", m.group(1), flags=re.DOTALL)
    body = re.sub(r"//[^\n]*", "", body)
    tokens = re.findall(r"(0x[0-9a-fA-F]+|\d+)[uUlL]*", body)
    if len(tokens) != expected_len:
        raise RuntimeError(f"C macro {name}: expected {expected_len} bytes, got {len(tokens)}")
    return [int(t, 0) for t in tokens]


def extract_c_array(text: str, name_pattern: str, expected_len: int) -> list[int]:
    m = re.search(
        rf"(?:static\s+)?const\s+\S+\s+{name_pattern}\s*\[\s*(?:{expected_len}|[A-Za-z_][A-Za-z0-9_]*)\s*\]\s*=\s*\{{(.*?)\}}\s*;",
        text,
        re.DOTALL,
    )
    if not m:
        raise RuntimeError(f"Could not locate C array matching {name_pattern}[{expected_len}]")
    body = re.sub(r"/\*.*?\*/", "", m.group(1), flags=re.DOTALL)
    body = re.sub(r"//[^\n]*", "", body)
    tokens = re.findall(r"(-?(?:0x[0-9a-fA-F]+|\d+))[uUlL]*", body)
    if len(tokens) != expected_len:
        raise RuntimeError(f"C array {name_pattern}: expected {expected_len} entries, got {len(tokens)}")
    return [int(t, 0) for t in tokens]


def extract_acsl_logic_fn_table(text: str, name: str, count: int) -> list[int]:
    m = re.search(
        rf"logic\s+\S+\s+{re.escape(name)}\s*\(\s*integer\s+([A-Za-z_][A-Za-z0-9_]*)\s*\)\s*=(.*?);",
        text,
        re.DOTALL,
    )
    if not m:
        raise RuntimeError(f"Could not locate ACSL logic function {name}")
    return _eval_acsl_ternary_table(m.group(2), m.group(1), count)


def extract_rocq_scalar(text: str, name: str) -> int:
    m = re.search(
        rf"Definition\s+{re.escape(name)}\b[^\n]*?:=\s*(?:(?:Int64|Int)\.repr\s+)?\(?\s*(-?(?:0x[0-9a-fA-F]+|\d+))",
        text,
    )
    if not m:
        raise RuntimeError(f"Could not locate Rocq scalar Definition {name}")
    return int(m.group(1), 0)


def extract_rocq_list(text: str, name: str, expected_len: int) -> list[int]:
    m = re.search(
        rf"Definition\s+{re.escape(name)}\b[^\n]*?:=\s*\[(.*?)\]\s*\.",
        text,
        re.DOTALL,
    )
    if not m:
        raise RuntimeError(f"Could not locate Rocq list Definition {name}")
    body = re.sub(r"\(\*.*?\*\)", "", m.group(1), flags=re.DOTALL)
    items = [part.strip() for part in body.split(";") if part.strip()]
    if len(items) != expected_len:
        raise RuntimeError(f"Rocq list {name}: expected {expected_len} items, got {len(items)}")
    vals: list[int] = []
    for item in items:
        cleaned = re.sub(r"\b(?:Int64|Int)\.repr\b", "", item).strip()
        m_num = re.search(r"(-?(?:0x[0-9a-fA-F]+|\d+))", cleaned)
        if not m_num:
            raise RuntimeError(f"Rocq list {name}: could not parse element {item!r}")
        vals.append(int(m_num.group(1), 0))
    return vals


def audit_four_way_sync(
    case_dir: pathlib.Path,
    manifest: dict[str, Any],
    acvp_p384: dict[str, Any],
) -> dict[str, Any]:
    """4-way constant and byte-table sync across Ref, closed ACSL, C99, and Rocq 9.2."""
    c_dir = case_dir / "c"
    rocq_dir = case_dir / "rocq"
    if not c_dir.is_dir() or not rocq_dir.is_dir():
        raise RuntimeError("Missing c/ or rocq/ directory (use --phase0 before C/Rocq files exist)")

    required_c = (
        "secp384r1_mlkem1024_types.h",
        "p384_ecdh_spec.h",
        "p384_ecdh.c",
        "secp384r1_mlkem1024_spec.h",
        "secp384r1_mlkem1024.c",
        "tls13_hkdf_sha384_spec.h",
        "tls13_hkdf_sha384.c",
    )
    required_rocq = (
        "P384EcdhSpec.v",
        "HybridKemSpec.v",
        "Tls13HkdfSpec.v",
    )
    for fname in required_c:
        if not (c_dir / fname).is_file():
            raise RuntimeError(f"Missing required C file for 4-way sync: c/{fname}")
    for fname in required_rocq:
        if not (rocq_dir / fname).is_file():
            raise RuntimeError(f"Missing required Rocq file for 4-way sync: rocq/{fname}")

    types_h = (c_dir / "secp384r1_mlkem1024_types.h").read_text(encoding="utf-8")
    ecdh_spec_h = (c_dir / "p384_ecdh_spec.h").read_text(encoding="utf-8")
    ecdh_c = (c_dir / "p384_ecdh.c").read_text(encoding="utf-8")
    hybrid_spec_h = (c_dir / "secp384r1_mlkem1024_spec.h").read_text(encoding="utf-8")
    hybrid_c = (c_dir / "secp384r1_mlkem1024.c").read_text(encoding="utf-8")
    tls_spec_h = (c_dir / "tls13_hkdf_sha384_spec.h").read_text(encoding="utf-8")
    tls_c = (c_dir / "tls13_hkdf_sha384.c").read_text(encoding="utf-8")

    ecdh_v = (rocq_dir / "P384EcdhSpec.v").read_text(encoding="utf-8")
    hybrid_v = (rocq_dir / "HybridKemSpec.v").read_text(encoding="utf-8")
    tls_v = (rocq_dir / "Tls13HkdfSpec.v").read_text(encoding="utf-8")

    # 1. C99 macro constants
    c_macros = {
        "SECP384R1_MLKEM1024_GROUP_ID": (
            SECP384R1_MLKEM1024_GROUP_ID,
            extract_c_macro_int(types_h, "SECP384R1_MLKEM1024_GROUP_ID"),
        ),
        "TLS13_CIPHER_SUITE_ID": (
            TLS_AES_256_GCM_SHA384_ID,
            extract_c_macro_int(types_h, "TLS13_CIPHER_SUITE_ID"),
        ),
        "P384_COORD_BYTES": (P384_COORD_BYTES, extract_c_macro_int(types_h, "P384_COORD_BYTES")),
        "P384_SCALAR_BYTES": (P384_SCALAR_BYTES, extract_c_macro_int(types_h, "P384_SCALAR_BYTES")),
        "P384_UNCOMPRESSED_TAG": (P384_UNCOMPRESSED_TAG, extract_c_macro_int(types_h, "P384_UNCOMPRESSED_TAG")),
        "P384_UNCOMPRESSED_BYTES": (P384_UNCOMPRESSED_BYTES, extract_c_macro_int(types_h, "P384_UNCOMPRESSED_BYTES")),
        "P384_ECDH_SS_BYTES": (P384_ECDH_SS_BYTES, extract_c_macro_int(types_h, "P384_ECDH_SS_BYTES")),
        "HYBRID_CLIENT_SHARE_BYTES": (
            HYBRID_CLIENT_SHARE_BYTES,
            extract_c_macro_int(types_h, "HYBRID_CLIENT_SHARE_BYTES"),
        ),
        "HYBRID_SERVER_SHARE_BYTES": (
            HYBRID_SERVER_SHARE_BYTES,
            extract_c_macro_int(types_h, "HYBRID_SERVER_SHARE_BYTES"),
        ),
        "HYBRID_SS_BYTES": (HYBRID_SS_BYTES, extract_c_macro_int(types_h, "HYBRID_SS_BYTES")),
        "TLS13_SHA384_HASH_LEN": (TLS13_SHA384_HASH_LEN, extract_c_macro_int(types_h, "TLS13_SHA384_HASH_LEN")),
        "TLS13_AES256_GCM_KEY_LEN": (
            TLS13_AES256_GCM_KEY_LEN,
            extract_c_macro_int(types_h, "TLS13_AES256_GCM_KEY_LEN"),
        ),
        "TLS13_AES256_GCM_IV_LEN": (TLS13_AES256_GCM_IV_LEN, extract_c_macro_int(types_h, "TLS13_AES256_GCM_IV_LEN")),
        "TLS13_LABEL_PREFIX_LEN": (TLS13_LABEL_PREFIX_LEN, extract_c_macro_int(types_h, "TLS13_LABEL_PREFIX_LEN")),
        "TLS13_MAX_LABEL_LEN": (TLS13_MAX_LABEL_LEN, extract_c_macro_int(types_h, "TLS13_MAX_LABEL_LEN")),
        "TLS13_MAX_CONTEXT_LEN": (TLS13_MAX_CONTEXT_LEN, extract_c_macro_int(types_h, "TLS13_MAX_CONTEXT_LEN")),
        "TLS13_HKDF_LABEL_MAX_BYTES": (
            TLS13_HKDF_LABEL_MAX_BYTES,
            extract_c_macro_int(types_h, "TLS13_HKDF_LABEL_MAX_BYTES"),
        ),
    }
    for name, (exp, got) in c_macros.items():
        if exp != got:
            raise RuntimeError(f"C99 macro mismatch for {name}: expected {exp}, got {got}")

    # 2. C99 byte tables (P384_P_BE_INIT, P384_N_BE_INIT, TLS13_SHA384_EMPTY_HASH_INIT, and 7 label arrays)
    c_p384_p_be = extract_c_macro_bytes(types_h, "P384_P_BE_INIT", 48)
    c_p384_n_be = extract_c_macro_bytes(types_h, "P384_N_BE_INIT", 48)
    c_empty_sha384 = extract_c_macro_bytes(types_h, "TLS13_SHA384_EMPTY_HASH_INIT", 48)
    if c_p384_p_be != P384_P_BE:
        raise RuntimeError("c/secp384r1_mlkem1024_types.h P384_P_BE_INIT byte array mismatch")
    if c_p384_n_be != P384_N_BE:
        raise RuntimeError("c/secp384r1_mlkem1024_types.h P384_N_BE_INIT byte array mismatch")
    if c_empty_sha384 != TLS13_EMPTY_SHA384_BYTES:
        raise RuntimeError("c/secp384r1_mlkem1024_types.h TLS13_SHA384_EMPTY_HASH_INIT byte array mismatch")

    c_label_arrays = [
        ("TLS13_LABEL_DERIVED", b"derived"),
        ("TLS13_LABEL_C_HS_TRAFFIC", b"c hs traffic"),
        ("TLS13_LABEL_S_HS_TRAFFIC", b"s hs traffic"),
        ("TLS13_LABEL_C_AP_TRAFFIC", b"c ap traffic"),
        ("TLS13_LABEL_S_AP_TRAFFIC", b"s ap traffic"),
        ("TLS13_LABEL_KEY", b"key"),
        ("TLS13_LABEL_IV", b"iv"),
    ]
    for arr_name, expected_bytes in c_label_arrays:
        got_bytes = bytes(extract_c_array(tls_c, re.escape(arr_name), len(expected_bytes)))
        if got_bytes != expected_bytes:
            raise RuntimeError(
                f"c/tls13_hkdf_sha384.c {arr_name} mismatch: expected {expected_bytes!r}, got {got_bytes!r}"
            )

    # 3. Closed ACSL specifications (zero axioms inside /*@ ... */ blocks, exact prefix and empty hash tables)
    for fname, content in (
        ("p384_ecdh_spec.h", ecdh_spec_h),
        ("secp384r1_mlkem1024_spec.h", hybrid_spec_h),
        ("tls13_hkdf_sha384_spec.h", tls_spec_h),
    ):
        for acsl_block in re.findall(r"/\*@(.*?)\*/", content, flags=re.DOTALL):
            stripped = re.sub(r"//[^\n]*", "", acsl_block)
            if re.search(r"\b(?:axiom|axiomatic)\b", stripped):
                raise RuntimeError(f"Forbidden axiom/axiomatic declaration inside ACSL block of c/{fname}")
    acsl_prefix = extract_acsl_logic_fn_table(tls_spec_h, "Tls13LabelPrefixByte", 6)
    if acsl_prefix != list(TLS13_LABEL_PREFIX):
        raise RuntimeError(f"ACSL Tls13LabelPrefixByte mismatch: {acsl_prefix}")
    acsl_empty_sha384 = extract_acsl_logic_fn_table(tls_spec_h, "Tls13EmptySha384Byte", 48)
    if acsl_empty_sha384 != TLS13_EMPTY_SHA384_BYTES:
        raise RuntimeError("ACSL Tls13EmptySha384Byte mismatch")
    for tok in ("P384_P_BE_INIT", "P384_N_BE_INIT", "p384_ec_mult_ct", "p384_ec_is_point_affine", "secure_zero"):
        if tok not in ecdh_c:
            raise RuntimeError(f"c/p384_ecdh.c missing expected symbol {tok}")
    for tok in ("mlkem1024_check_ek", "mlkem1024_check_dk", "p384_ecdh_shared_secret"):
        if tok not in hybrid_c:
            raise RuntimeError(f"c/secp384r1_mlkem1024.c missing expected symbol {tok}")
    if "TLS13_SHA384_EMPTY_HASH_INIT" not in tls_c:
        raise RuntimeError("c/tls13_hkdf_sha384.c missing expected symbol TLS13_SHA384_EMPTY_HASH_INIT")

    # 4. Rocq 9.2 definitions (all scalar constants + byte tables synced 4-way with C99, ACSL, and Python)
    rocq_scalars = {
        "p384_coord_bytes": (P384_COORD_BYTES, extract_rocq_scalar(ecdh_v, "p384_coord_bytes")),
        "p384_scalar_bytes": (P384_SCALAR_BYTES, extract_rocq_scalar(ecdh_v, "p384_scalar_bytes")),
        "p384_uncompressed_tag": (P384_UNCOMPRESSED_TAG, extract_rocq_scalar(ecdh_v, "p384_uncompressed_tag")),
        "p384_uncompressed_bytes": (P384_UNCOMPRESSED_BYTES, extract_rocq_scalar(ecdh_v, "p384_uncompressed_bytes")),
        "p384_ecdh_ss_bytes": (P384_ECDH_SS_BYTES, extract_rocq_scalar(ecdh_v, "p384_ecdh_ss_bytes")),
        "secp384r1_mlkem1024_group_id": (
            SECP384R1_MLKEM1024_GROUP_ID,
            extract_rocq_scalar(hybrid_v, "secp384r1_mlkem1024_group_id"),
        ),
        "mlkem1024_ek_bytes": (MLKEM_EK_BYTES, extract_rocq_scalar(hybrid_v, "mlkem1024_ek_bytes")),
        "mlkem1024_dk_bytes": (MLKEM_DK_BYTES, extract_rocq_scalar(hybrid_v, "mlkem1024_dk_bytes")),
        "mlkem1024_ct_bytes": (MLKEM_CT_BYTES, extract_rocq_scalar(hybrid_v, "mlkem1024_ct_bytes")),
        "mlkem1024_ss_bytes": (MLKEM_SS_BYTES, extract_rocq_scalar(hybrid_v, "mlkem1024_ss_bytes")),
        "tls13_cipher_suite_id": (
            TLS_AES_256_GCM_SHA384_ID,
            extract_rocq_scalar(tls_v, "tls13_cipher_suite_id"),
        ),
        "tls13_sha384_hash_len": (TLS13_SHA384_HASH_LEN, extract_rocq_scalar(tls_v, "tls13_sha384_hash_len")),
        "tls13_aes256_gcm_key_len": (
            TLS13_AES256_GCM_KEY_LEN,
            extract_rocq_scalar(tls_v, "tls13_aes256_gcm_key_len"),
        ),
        "tls13_aes256_gcm_iv_len": (TLS13_AES256_GCM_IV_LEN, extract_rocq_scalar(tls_v, "tls13_aes256_gcm_iv_len")),
        "tls13_label_prefix_len": (TLS13_LABEL_PREFIX_LEN, extract_rocq_scalar(tls_v, "tls13_label_prefix_len")),
        "tls13_max_label_len": (TLS13_MAX_LABEL_LEN, extract_rocq_scalar(tls_v, "tls13_max_label_len")),
        "tls13_max_context_len": (TLS13_MAX_CONTEXT_LEN, extract_rocq_scalar(tls_v, "tls13_max_context_len")),
        "tls13_hkdf_label_max_bytes": (
            TLS13_HKDF_LABEL_MAX_BYTES,
            extract_rocq_scalar(tls_v, "tls13_hkdf_label_max_bytes"),
        ),
    }
    for name, (exp, got) in rocq_scalars.items():
        if exp != got:
            raise RuntimeError(f"Rocq scalar mismatch for {name}: expected {exp}, got {got}")

    if extract_rocq_list(ecdh_v, "p384_p_be", 48) != P384_P_BE:
        raise RuntimeError("rocq/P384EcdhSpec.v p384_p_be mismatch")
    if extract_rocq_list(ecdh_v, "p384_n_be", 48) != P384_N_BE:
        raise RuntimeError("rocq/P384EcdhSpec.v p384_n_be mismatch")
    if extract_rocq_list(tls_v, "tls13_label_prefix", 6) != list(TLS13_LABEL_PREFIX):
        raise RuntimeError("rocq/Tls13HkdfSpec.v tls13_label_prefix mismatch")
    if extract_rocq_list(tls_v, "tls13_empty_sha384_hash", 48) != TLS13_EMPTY_SHA384_BYTES:
        raise RuntimeError("rocq/Tls13HkdfSpec.v tls13_empty_sha384_hash mismatch")

    rocq_label_lists = [
        ("tls13_label_derived", b"derived"),
        ("tls13_label_c_hs_traffic", b"c hs traffic"),
        ("tls13_label_s_hs_traffic", b"s hs traffic"),
        ("tls13_label_c_ap_traffic", b"c ap traffic"),
        ("tls13_label_s_ap_traffic", b"s ap traffic"),
        ("tls13_label_key", b"key"),
        ("tls13_label_iv", b"iv"),
    ]
    for rname, expected_bytes in rocq_label_lists:
        got_bytes = bytes(extract_rocq_list(tls_v, rname, len(expected_bytes)))
        if got_bytes != expected_bytes:
            raise RuntimeError(f"rocq/Tls13HkdfSpec.v {rname} mismatch: expected {expected_bytes!r}, got {got_bytes!r}")

    # 5. Embedded KAT harness byte-array synchronization (strictly verified by exact array name)
    kat_harness_path = c_dir / "secp384r1_mlkem1024_kat_harness.c"
    if not kat_harness_path.is_file():
        raise RuntimeError(f"Missing KAT harness: {kat_harness_path}")
    raw_c = kat_harness_path.read_text(encoding="utf-8")
    arr_re = re.compile(
        r"static\s+const\s+uint8_t\s+([A-Za-z0-9_]+)\s*\[\s*(\d+)\s*\]\s*=\s*\{(.*?)\}\s*;",
        re.DOTALL,
    )
    c_arrays: dict[str, bytes] = {}
    for m_arr in arr_re.finditer(raw_c):
        aname, alen_s, abody = m_arr.group(1), m_arr.group(2), m_arr.group(3)
        byte_tokens = re.findall(r"0x[0-9a-fA-F]+|\b\d+\b", abody)
        if len(byte_tokens) != int(alen_s):
            raise RuntimeError(
                f"c/secp384r1_mlkem1024_kat_harness.c array {aname}: expected {alen_s} bytes, found {len(byte_tokens)}"
            )
        c_arrays[aname] = bytes(int(tok, 0) for tok in byte_tokens)

    hv = manifest["golden_vectors"]["hybrid_rfc10024_vec0"]
    tv = manifest["golden_vectors"]["tls13_rfc8446_sha384_vec0"]
    tamp = hv["tampered_ct_byte0_xor_0x01"]
    acvp_tls = manifest["golden_vectors"]["acvp_tls13_rfc8446_sha384"]

    expected_kat_arrays: list[tuple[str, str]] = []
    for idx, vec in enumerate(acvp_p384["valid_cdh_vectors"]):
        expected_kat_arrays.extend(
            [
                (f"CDH_{idx}_DC", vec["d_client"]),
                (f"CDH_{idx}_PKC", vec["pk_client_uncompressed"]),
                (f"CDH_{idx}_DS", vec["d_server"]),
                (f"CDH_{idx}_PKS", vec["pk_server_uncompressed"]),
                (f"CDH_{idx}_Z", vec["z"]),
            ]
        )
    for idx, vec in enumerate(acvp_p384["invalid_point_vectors"]):
        expected_kat_arrays.append((f"INV_PT_{idx}_PK", vec["pk_uncompressed"]))

    expected_kat_arrays.extend(
        [
            ("HYB0_CLIENT_EC_SK", hv["client_ec_sk"]),
            ("HYB0_SERVER_EC_SK", hv["server_ec_sk"]),
            ("HYB0_MLKEM_D", hv["mlkem_d"]),
            ("HYB0_MLKEM_Z", hv["mlkem_z"]),
            ("HYB0_MLKEM_M", hv["mlkem_m"]),
            ("HYB0_CLIENT_SHARE", hv["client_share_hex"]),
            ("HYB0_SERVER_SHARE", hv["server_share_hex"]),
            ("HYB0_SS_ECDH", hv["ss_ecdh"]),
            ("HYB0_SS_MLKEM", hv["ss_mlkem"]),
            ("HYB0_HYBRID_SS", hv["hybrid_ss"]),
            ("HYB0_TAMPERED_SS_MLKEM", tamp["ss_mlkem_implicit_reject"]),
            ("HYB0_TAMPERED_HYBRID_SS", tamp["hybrid_ss_tampered"]),
            ("HYB0_TAMPERED_HS_SECRET", tamp["tampered_handshake_secret"]),
            ("TLS0_EMPTY_SHA384", tv["empty_sha384"]),
            ("TLS0_CH_SH_HASH", tv["ch_sh_hash"]),
            ("TLS0_SF_HASH", tv["sf_hash"]),
            ("TLS0_EARLY_SECRET", tv["early_secret"]),
            ("TLS0_DERIVED_EARLY", tv["derived_early"]),
            ("TLS0_HANDSHAKE_SECRET", tv["handshake_secret"]),
            ("TLS0_CLIENT_HS_TRAFFIC", tv["client_hs_traffic_secret"]),
            ("TLS0_SERVER_HS_TRAFFIC", tv["server_hs_traffic_secret"]),
            ("TLS0_CLIENT_HS_KEY", tv["client_hs_key"]),
            ("TLS0_CLIENT_HS_IV", tv["client_hs_iv"]),
            ("TLS0_SERVER_HS_KEY", tv["server_hs_key"]),
            ("TLS0_SERVER_HS_IV", tv["server_hs_iv"]),
            ("TLS0_DERIVED_HS", tv["derived_hs"]),
            ("TLS0_MASTER_SECRET", tv["master_secret"]),
            ("TLS0_CLIENT_APP_TRAFFIC", tv["client_app_traffic_secret_0"]),
            ("TLS0_SERVER_APP_TRAFFIC", tv["server_app_traffic_secret_0"]),
            ("TLS0_CLIENT_APP_KEY", tv["client_app_key"]),
            ("TLS0_CLIENT_APP_IV", tv["client_app_iv"]),
            ("TLS0_SERVER_APP_KEY", tv["server_app_key"]),
            ("TLS0_SERVER_APP_IV", tv["server_app_iv"]),
        ]
    )
    for idx, vec in enumerate(acvp_tls):
        expected_kat_arrays.extend(
            [
                (f"ACVP_TLS_{idx}_PSK", vec["psk"]),
                (f"ACVP_TLS_{idx}_DHE", vec["dhe"]),
                (f"ACVP_TLS_{idx}_CH_SH", vec["ch_sh_hash"]),
                (f"ACVP_TLS_{idx}_SF", vec["sf_hash"]),
                (f"ACVP_TLS_{idx}_C_HS", vec["client_hs_traffic_secret"]),
                (f"ACVP_TLS_{idx}_S_HS", vec["server_hs_traffic_secret"]),
                (f"ACVP_TLS_{idx}_C_AP", vec["client_app_traffic_secret_0"]),
                (f"ACVP_TLS_{idx}_S_AP", vec["server_app_traffic_secret_0"]),
            ]
        )

    kat_arrays_verified = 0
    for aname, exp_hex in expected_kat_arrays:
        if aname not in c_arrays:
            raise RuntimeError(f"c/secp384r1_mlkem1024_kat_harness.c missing expected array {aname}")
        if c_arrays[aname].hex() != exp_hex.lower():
            raise RuntimeError(f"c/secp384r1_mlkem1024_kat_harness.c byte mismatch for {aname}")
        kat_arrays_verified += 1
    kat_harness_synced = True

    return {
        "status": "passed",
        "c_macros_matched": {k: v[0] for k, v in c_macros.items()},
        "rocq_scalars_matched": {k: v[0] for k, v in rocq_scalars.items()},
        "p384_p_be_matched": 48,
        "p384_n_be_matched": 48,
        "tls13_label_prefix_matched": 6,
        "tls13_empty_sha384_matched": 48,
        "tls13_labels_matched": list(TLS13_REQUIRED_LABELS),
        "c_kat_harness_synced": kat_harness_synced,
        "c_kat_arrays_verified": kat_arrays_verified,
        "sources_synced": [
            *(f"c/{f}" for f in required_c),
            "c/secp384r1_mlkem1024_kat_harness.c",
            *(f"rocq/{f}" for f in required_rocq),
        ],
    }


# ---------------------------------------------------------------------------
# SHA256SUMS.json Pinning & Verification
# ---------------------------------------------------------------------------


def collect_pin_files(case_dir: pathlib.Path) -> dict[str, dict[str, Any]]:
    entries: dict[str, dict[str, Any]] = {}
    patterns = [
        "reference/**/*",
        "c/*.h",
        "c/*.c",
        "rocq/dune-project",
        "rocq/dune",
        "rocq/*.v",
        "rocq/verify.sh",
        "wp_scripts/**/*",
        "scripts/*.sh",
        "scripts/*.py",
        "reports/*.json",
        "reports/certs/*",
    ]
    seen: set[pathlib.Path] = set()
    for pat in patterns:
        for p in sorted(case_dir.glob(pat)):
            if not p.is_file() or p.name == "SHA256SUMS.json" or p in seen:
                continue
            seen.add(p)
            rel = p.relative_to(case_dir).as_posix()
            entries[rel] = {"sha256": sha256_file(p), "bytes": p.stat().st_size}
    return dict(sorted(entries.items()))


def write_sha256sums(case_dir: pathlib.Path) -> pathlib.Path:
    sums_path = case_dir / "reports" / "SHA256SUMS.json"
    sums_path.parent.mkdir(parents=True, exist_ok=True)
    files = collect_pin_files(case_dir)
    payload = {
        "schema_version": "1.0",
        "file_count": len(files),
        "files": files,
    }
    sums_path.write_bytes((json.dumps(payload, indent=2) + "\n").encode("utf-8"))
    return sums_path


def verify_sha256sums(case_dir: pathlib.Path) -> dict[str, Any]:
    sums_path = case_dir / "reports" / "SHA256SUMS.json"
    if not sums_path.is_file():
        raise RuntimeError(f"Missing {sums_path}")
    data = json.loads(sums_path.read_text(encoding="utf-8"))
    files = data.get("files", {})
    mismatches: list[str] = []
    for rel, meta in files.items():
        p = case_dir / rel
        if not p.is_file():
            mismatches.append(f"missing:{rel}")
            continue
        actual = sha256_file(p)
        if actual != meta["sha256"]:
            mismatches.append(f"sha_mismatch:{rel}")
        if p.stat().st_size != meta["bytes"]:
            mismatches.append(f"size_mismatch:{rel}")
    if mismatches:
        raise RuntimeError(f"SHA256SUMS verification failed: {mismatches[:10]}")
    return {"verified_files": len(files), "status": "passed"}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="4-way RFC 10024/8446/ACSL/C99/Rocq sync & pure-Python SecP384r1MLKEM1024 + TLS 1.3 audit."
    )
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--write-sums", action="store_true", help="Write reports/SHA256SUMS.json")
    parser.add_argument("--verify-sums", action="store_true", help="Verify reports/SHA256SUMS.json")
    parser.add_argument(
        "--phase0",
        action="store_true",
        help="Validate provenance manifest, linked sibling pins, and pure-Python evaluators only.",
    )
    args = parser.parse_args(argv)

    case_dir = pathlib.Path(__file__).resolve().parent.parent
    prov_info = verify_provenance_manifest(case_dir)
    manifest_data = prov_info.pop("_manifest")
    acvp_p384_data = prov_info.pop("_acvp_p384")
    eval_info = eval_all_vectors(manifest_data, acvp_p384_data)

    if args.phase0:
        sync_info: dict[str, Any] = {"status": "skipped_phase0"}
    else:
        sync_info = audit_four_way_sync(case_dir, manifest_data, acvp_p384_data)

    sums_info: dict[str, Any] | None = None
    if args.verify_sums:
        sums_info = verify_sha256sums(case_dir)

    report = {
        "status": "passed",
        "phase0_only": args.phase0,
        "provenance_manifest": prov_info,
        "python_evaluator": eval_info,
        "four_way_sync": sync_info,
        "sha256sums_verified": sums_info,
    }
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

    if args.write_sums:
        sums_path = write_sha256sums(case_dir)
        print(f"[spec-sync] Wrote {sums_path.name}.")

    mode = "PHASE0" if args.phase0 else "FULL"
    print(
        f"[spec-sync] PASSED ({mode}): Foundation {prov_info['foundation_commit'][:8]}, "
        f"Galois {prov_info['galois_commit'][:8]} ({prov_info['galois_files_verified']}/5 files), "
        f"ACVP {prov_info['acvp_commit'][:8]} ({prov_info['linked_sibling_files_verified']}/37 sibling pins), "
        f"P-384 CDH {eval_info['p384_valid_cdh_passed']} valid / {eval_info['p384_invalid_points_rejected']} invalid, "
        f"RFC 10024 hybrid + RFC 8446 TLS 1.3 + {eval_info['acvp_tls13_sha384_vectors_passed']} ACVP TLS 1.3 OK."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
