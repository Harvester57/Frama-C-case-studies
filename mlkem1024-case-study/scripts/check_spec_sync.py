#!/usr/bin/env python3
"""Independent 4-way specification-sync auditor and pure-Python FIPS 203 ML-KEM-1024 evaluator.

Audits:
  1. Pinned NIST ACVP FIPS 203 ML-KEM-1024 manifest (reference/NIST_FIPS203_ACVP_MANIFEST.json)
     from usnistgov/ACVP-Server commit c719d09ba78c58c8a2083f0967c23fafb2e088bc,
     including SHA-256 + byte-size verification of the 4 linked Case Study #3 SHA-3/Keccak files.
  2. Zero-dependency pure-Python FIPS 203 ML-KEM-1024 evaluator (Algorithms 3-18 + Section 7.2/7.3)
     verifying all 20 pinned ACVP vectors (4 keyGen, 4 encap, 4 decap_valid,
     4 decap_implicit_reject, 2 ek_check_fail, 2 dk_check_fail) plus round-trip and
     Montgomery-domain NTT parity checks.
  3. Exhaustive 3329-point arithmetic parity for division-free uint64_t multiply-shift
     Compress_d(x) (d in {1, 5, 11}), Decompress_d rounding error bounds (<= ceil(q / 2^(d+1))),
     exhaustive 65536-point int16_t Barrett reduction, and Montgomery twiddle/reduction parity.
  4. 4-way constant synchronization across FIPS 203 reference, closed ACSL headers,
     C99 implementation, and Rocq 9.2 formalization (skipped under --phase0).
  5. Computation and verification of reports/SHA256SUMS.json.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
from typing import Any

# ---------------------------------------------------------------------------
# Locked FIPS 203 ML-KEM-1024 Parameters and Arithmetic Constants
# ---------------------------------------------------------------------------

EXPECTED_ACVP_REPO = "usnistgov/ACVP-Server"
EXPECTED_ACVP_COMMIT = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
EXPECTED_PARAMETER_SET = "ML-KEM-1024"
EXPECTED_MANIFEST_VECTORS = 20
EXPECTED_SOURCE_FILES = 4
EXPECTED_LINKED_FILES = 4

Q = 3329
N = 256
K = 4
ETA1 = 2
ETA2 = 2
DU = 11
DV = 5

EK_BYTES = 384 * K + 32  # 1568
DK_PKE_BYTES = 384 * K  # 1536
DK_BYTES = 768 * K + 96  # 3168
CT_BYTES = 32 * (DU * K + DV)  # 1568
SS_BYTES = 32
SEED_BYTES = 32
POLY_BYTES = 384
POLY_U_BYTES = 32 * DU  # 352
POLY_V_BYTES = 32 * DV  # 160

ZETA = 17
MONT_R = 1 << 16  # 65536
MONT_R_MOD_Q = MONT_R % Q  # 2285
MONT_R_CENTERED = MONT_R_MOD_Q - Q  # -1044
MONT_R2_MOD_Q = (MONT_R * MONT_R) % Q  # 1353
MONT_RINV_MOD_Q = 169  # 169 * 65536 == 1 (mod 3329)

QINV_INT16 = -3327  # q^-1 mod 2^16 as signed int16_t
QINV_UINT16 = 62209  # q^-1 mod 2^16 as uint16_t: (3329 * 62209) % 65536 == 1

BARRETT_V = 20159  # round(2^26 / 3329)
BARRETT_SHIFT = 26

F_INVNTT_STD = 3303  # 128^-1 mod 3329
F_INVNTT_MONT_STD = 512  # (3303 * 2^16) mod 3329 -> fqmul(x, 512) == 3303 * x (mod q)
F_INVNTT_MONT_R2 = 1441  # (3303 * 2^32) mod 3329 -> fqmul(x, 1441) == 3303 * R * x (mod q)

# Unified division-free uint64_t multiply-shift for Compress_d(x), d in {1, 5, 11}:
#   ((((uint64_t)x << d) + 1664ULL) * 2580335ULL) >> 33) & ((1U << d) - 1U)
# Exact for all integers 0 <= n <= 13,785,388 (max n for d=11 is 6,817,408);
# max product is 17,591,196,471,680 (< 2^44 << 2^64).
COMPRESS_HALF_Q = 1664
COMPRESS_MUL = 2580335  # 0x275f6f = ceil(2^33 / 3329)
COMPRESS_SHIFT = 33


def bit_rev_7(x: int) -> int:
    r = 0
    for _ in range(7):
        r = (r << 1) | (x & 1)
        x >>= 1
    return r


def to_centered(x: int) -> int:
    v = x % Q
    return v - Q if v > Q // 2 else v


ZETAS_STD: list[int] = [pow(ZETA, bit_rev_7(i), Q) for i in range(128)]
ZETAS_MONT: list[int] = [to_centered((z * MONT_R) % Q) for z in ZETAS_STD]
ZETAS_BASEMUL: list[int] = [pow(ZETA, 2 * bit_rev_7(i) + 1, Q) for i in range(128)]


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Pure-Python FIPS 203 ML-KEM-1024 Reference Evaluator
# ---------------------------------------------------------------------------


class Fips203MlKem1024:
    """Zero-dependency pure-Python implementation of NIST FIPS 203 ML-KEM-1024."""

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
    def compress_exact(d: int, x: int) -> int:
        """FIPS 203 Eq. 4.7: floor((2^d * x + 1664) / 3329) mod 2^d."""
        return (((x << d) + COMPRESS_HALF_Q) // Q) & ((1 << d) - 1)

    @staticmethod
    def compress_fast_u64(d: int, x: int) -> int:
        """Division-free constant-time uint64_t multiply-shift Compress_d(x)."""
        num = (x << d) + COMPRESS_HALF_Q
        return ((num * COMPRESS_MUL) >> COMPRESS_SHIFT) & ((1 << d) - 1)

    @staticmethod
    def decompress(d: int, y: int) -> int:
        """FIPS 203 Eq. 4.8: floor((3329 * y + 2^(d-1)) / 2^d)."""
        return (Q * y + (1 << (d - 1))) >> d

    @staticmethod
    def montgomery_reduce(a: int) -> int:
        """Exact signed Montgomery reduction modulo q=3329 with R=2^16."""
        u = (a * QINV_UINT16) & 0xFFFF
        t = u - 65536 if u >= 32768 else u
        diff = a - t * Q
        if diff % 65536 != 0:
            raise RuntimeError(f"Montgomery reduction divisibility failure for a={a}")
        return diff // 65536

    @classmethod
    def fqmul(cls, a: int, b: int) -> int:
        return cls.montgomery_reduce(a * b)

    @staticmethod
    def barrett_reduce(a: int) -> int:
        """Signed Barrett reduction over int16_t mapping into [-1664, 1664]."""
        t = (BARRETT_V * a + (1 << (BARRETT_SHIFT - 1))) >> BARRETT_SHIFT
        return a - t * Q

    @staticmethod
    def bytes_to_bits(b: bytes) -> list[int]:
        """FIPS 203 Algorithm 4."""
        bits: list[int] = []
        for byte in b:
            for j in range(8):
                bits.append((byte >> j) & 1)
        return bits

    @staticmethod
    def bits_to_bytes(bits: list[int]) -> bytes:
        """FIPS 203 Algorithm 3."""
        out = bytearray(len(bits) // 8)
        for i, bit in enumerate(bits):
            out[i // 8] |= bit << (i % 8)
        return bytes(out)

    @classmethod
    def byte_encode(cls, d: int, coeffs: list[int]) -> bytes:
        """FIPS 203 Algorithm 5."""
        bits: list[int] = []
        for a in coeffs:
            v = a
            for _ in range(d):
                bits.append(v & 1)
                v >>= 1
        return cls.bits_to_bytes(bits)

    @classmethod
    def byte_decode(cls, d: int, b: bytes) -> list[int]:
        """FIPS 203 Algorithm 6."""
        modulus = Q if d == 12 else (1 << d)
        bits = cls.bytes_to_bits(b)
        coeffs: list[int] = []
        for i in range(N):
            val = 0
            for j in range(d):
                val += bits[i * d + j] << j
            coeffs.append(val % modulus)
        return coeffs

    @classmethod
    def byte_decode_12_raw(cls, b: bytes) -> list[int]:
        """Unreduced 12-bit decoding for Section 7.2 encapsulation key modulus check."""
        bits = cls.bytes_to_bits(b)
        coeffs: list[int] = []
        for i in range(N):
            val = 0
            for j in range(12):
                val += bits[i * 12 + j] << j
            coeffs.append(val)
        return coeffs

    @classmethod
    def sample_ntt(cls, rho: bytes, i: int, j: int) -> list[int]:
        """FIPS 203 Algorithm 7: rejection sampling from XOF(rho || i || j)."""
        stream = cls.xof(rho, i, j, 168 * 6)
        a: list[int] = []
        pos = 0
        while len(a) < N:
            b0, b1, b2 = stream[pos], stream[pos + 1], stream[pos + 2]
            pos += 3
            d1 = b0 + 256 * (b1 & 0x0F)
            d2 = (b1 >> 4) + 16 * b2
            if d1 < Q:
                a.append(d1)
            if d2 < Q and len(a) < N:
                a.append(d2)
        return a

    @classmethod
    def sample_poly_cbd(cls, eta: int, b: bytes) -> list[int]:
        """FIPS 203 Algorithm 8: centered binomial distribution CBD_eta."""
        bits = cls.bytes_to_bits(b)
        f: list[int] = []
        for i in range(N):
            x = sum(bits[2 * i * eta + j] for j in range(eta))
            y = sum(bits[2 * i * eta + eta + j] for j in range(eta))
            f.append((x - y) % Q)
        return f

    @staticmethod
    def ntt(f: list[int]) -> list[int]:
        """FIPS 203 Algorithm 9: forward NTT modulo q."""
        a = list(f)
        idx = 1
        length = 128
        while length >= 2:
            for start in range(0, N, 2 * length):
                zeta = ZETAS_STD[idx]
                idx += 1
                for j in range(start, start + length):
                    t = (zeta * a[j + length]) % Q
                    a[j + length] = (a[j] - t) % Q
                    a[j] = (a[j] + t) % Q
            length //= 2
        return a

    @staticmethod
    def inv_ntt(f_hat: list[int]) -> list[int]:
        """FIPS 203 Algorithm 10: inverse NTT modulo q."""
        a = list(f_hat)
        idx = 127
        length = 2
        while length <= 128:
            for start in range(0, N, 2 * length):
                zeta = ZETAS_STD[idx]
                idx -= 1
                for j in range(start, start + length):
                    t = a[j]
                    a[j] = (t + a[j + length]) % Q
                    a[j + length] = (zeta * (a[j + length] - t)) % Q
            length *= 2
        return [(x * F_INVNTT_STD) % Q for x in a]

    @classmethod
    def ntt_mont(cls, f: list[int]) -> list[int]:
        """Signed Montgomery-twiddle NTT matching verified C99 implementation."""
        a = list(f)
        idx = 1
        length = 128
        while length >= 2:
            for start in range(0, N, 2 * length):
                zeta = ZETAS_MONT[idx]
                idx += 1
                for j in range(start, start + length):
                    t = cls.fqmul(zeta, a[j + length])
                    a[j + length] = a[j] - t
                    a[j] = a[j] + t
            length //= 2
        return [cls.barrett_reduce(x) for x in a]

    @classmethod
    def inv_ntt_mont(cls, f_hat: list[int]) -> list[int]:
        """Signed Montgomery-twiddle InvNTT (standard domain via F_INVNTT_MONT_STD=512)."""
        a = list(f_hat)
        idx = 127
        length = 2
        while length <= 128:
            for start in range(0, N, 2 * length):
                zeta = ZETAS_MONT[idx]
                idx -= 1
                for j in range(start, start + length):
                    t = a[j]
                    a[j] = cls.barrett_reduce(t + a[j + length])
                    a[j + length] = cls.fqmul(zeta, a[j + length] - t)
            length *= 2
        return [cls.fqmul(x, F_INVNTT_MONT_STD) for x in a]

    @staticmethod
    def multiply_ntts(f_hat: list[int], g_hat: list[int]) -> list[int]:
        """FIPS 203 Algorithms 11 & 12: MultiplyNTTs / BaseCaseMultiply."""
        h = [0] * N
        for i in range(128):
            a0, a1 = f_hat[2 * i], f_hat[2 * i + 1]
            b0, b1 = g_hat[2 * i], g_hat[2 * i + 1]
            gamma = ZETAS_BASEMUL[i]
            h[2 * i] = (a0 * b0 + a1 * b1 * gamma) % Q
            h[2 * i + 1] = (a0 * b1 + a1 * b0) % Q
        return h

    @classmethod
    def multiply_ntts_mont(cls, f_hat: list[int], g_hat: list[int]) -> list[int]:
        """Montgomery BaseCaseMultiply normalized back to standard domain via MONT_R2_MOD_Q."""
        h = [0] * N
        for i in range(64):
            z = ZETAS_MONT[64 + i]
            for sgn, pair in ((1, 2 * i), (-1, 2 * i + 1)):
                a0, a1 = f_hat[2 * pair], f_hat[2 * pair + 1]
                b0, b1 = g_hat[2 * pair], g_hat[2 * pair + 1]
                r0 = cls.fqmul(cls.fqmul(a1, b1), sgn * z) + cls.fqmul(a0, b0)
                r1 = cls.fqmul(a0, b1) + cls.fqmul(a1, b0)
                h[2 * pair] = cls.fqmul(r0, MONT_R2_MOD_Q)
                h[2 * pair + 1] = cls.fqmul(r1, MONT_R2_MOD_Q)
        return h

    @staticmethod
    def poly_add(a: list[int], b: list[int]) -> list[int]:
        return [(x + y) % Q for x, y in zip(a, b, strict=True)]

    @staticmethod
    def poly_sub(a: list[int], b: list[int]) -> list[int]:
        return [(x - y) % Q for x, y in zip(a, b, strict=True)]

    @classmethod
    def kpke_keygen(cls, d: bytes) -> tuple[bytes, bytes]:
        """FIPS 203 Algorithm 13: K-PKE.KeyGen."""
        rho, sigma = cls.hash_g(d + bytes([K]))
        a_hat = [[cls.sample_ntt(rho, j, i) for j in range(K)] for i in range(K)]
        n_cnt = 0
        s: list[list[int]] = []
        for _ in range(K):
            s.append(cls.sample_poly_cbd(ETA1, cls.prf(ETA1, sigma, n_cnt)))
            n_cnt += 1
        e: list[list[int]] = []
        for _ in range(K):
            e.append(cls.sample_poly_cbd(ETA1, cls.prf(ETA1, sigma, n_cnt)))
            n_cnt += 1
        s_hat = [cls.ntt(p) for p in s]
        e_hat = [cls.ntt(p) for p in e]
        t_hat: list[list[int]] = []
        for i in range(K):
            acc = [0] * N
            for j in range(K):
                acc = cls.poly_add(acc, cls.multiply_ntts(a_hat[i][j], s_hat[j]))
            t_hat.append(cls.poly_add(acc, e_hat[i]))
        ek_pke = b"".join(cls.byte_encode(12, p) for p in t_hat) + rho
        dk_pke = b"".join(cls.byte_encode(12, p) for p in s_hat)
        return ek_pke, dk_pke

    @classmethod
    def kpke_encrypt(cls, ek_pke: bytes, m: bytes, r: bytes, *, use_fast_compress: bool = False) -> bytes:
        """FIPS 203 Algorithm 14: K-PKE.Encrypt."""
        comp = cls.compress_fast_u64 if use_fast_compress else cls.compress_exact
        t_hat = [cls.byte_decode(12, ek_pke[384 * i : 384 * (i + 1)]) for i in range(K)]
        rho = ek_pke[384 * K : 384 * K + 32]
        a_hat = [[cls.sample_ntt(rho, j, i) for j in range(K)] for i in range(K)]
        n_cnt = 0
        y: list[list[int]] = []
        for _ in range(K):
            y.append(cls.sample_poly_cbd(ETA1, cls.prf(ETA1, r, n_cnt)))
            n_cnt += 1
        e1: list[list[int]] = []
        for _ in range(K):
            e1.append(cls.sample_poly_cbd(ETA2, cls.prf(ETA2, r, n_cnt)))
            n_cnt += 1
        e2 = cls.sample_poly_cbd(ETA2, cls.prf(ETA2, r, n_cnt))
        y_hat = [cls.ntt(p) for p in y]
        u: list[list[int]] = []
        for i in range(K):
            acc = [0] * N
            for j in range(K):
                acc = cls.poly_add(acc, cls.multiply_ntts(a_hat[j][i], y_hat[j]))
            u.append(cls.poly_add(cls.inv_ntt(acc), e1[i]))
        mu = [cls.decompress(1, c) for c in cls.byte_decode(1, m)]
        acc_v = [0] * N
        for i in range(K):
            acc_v = cls.poly_add(acc_v, cls.multiply_ntts(t_hat[i], y_hat[i]))
        v = cls.poly_add(cls.poly_add(cls.inv_ntt(acc_v), e2), mu)
        c1 = b"".join(cls.byte_encode(DU, [comp(DU, x) for x in u[i]]) for i in range(K))
        c2 = cls.byte_encode(DV, [comp(DV, x) for x in v])
        return c1 + c2

    @classmethod
    def kpke_decrypt(cls, dk_pke: bytes, c: bytes, *, use_fast_compress: bool = False) -> bytes:
        """FIPS 203 Algorithm 15: K-PKE.Decrypt."""
        comp = cls.compress_fast_u64 if use_fast_compress else cls.compress_exact
        c1_len = 32 * DU * K
        c1, c2 = c[:c1_len], c[c1_len:]
        u = [
            [cls.decompress(DU, x) for x in cls.byte_decode(DU, c1[32 * DU * i : 32 * DU * (i + 1)])] for i in range(K)
        ]
        v = [cls.decompress(DV, x) for x in cls.byte_decode(DV, c2)]
        s_hat = [cls.byte_decode(12, dk_pke[384 * i : 384 * (i + 1)]) for i in range(K)]
        acc = [0] * N
        for i in range(K):
            acc = cls.poly_add(acc, cls.multiply_ntts(s_hat[i], cls.ntt(u[i])))
        w = cls.poly_sub(v, cls.inv_ntt(acc))
        return cls.byte_encode(1, [comp(1, x) for x in w])

    @classmethod
    def check_ek(cls, ek: bytes) -> bool:
        """FIPS 203 Section 7.2: encapsulation key type & modulus check."""
        if len(ek) != EK_BYTES:
            return False
        for i in range(K):
            coeffs = cls.byte_decode_12_raw(ek[384 * i : 384 * (i + 1)])
            if any(c >= Q for c in coeffs):
                return False
        return True

    @classmethod
    def check_dk(cls, dk: bytes) -> bool:
        """FIPS 203 Section 7.3: decapsulation key type & hash check."""
        if len(dk) != DK_BYTES:
            return False
        ek_pke = dk[DK_PKE_BYTES : DK_PKE_BYTES + EK_BYTES]
        h_ek = dk[DK_PKE_BYTES + EK_BYTES : DK_PKE_BYTES + EK_BYTES + 32]
        return cls.hash_h(ek_pke) == h_ek

    @staticmethod
    def check_ct(c: bytes) -> bool:
        """FIPS 203 Section 7.3: ciphertext length check."""
        return len(c) == CT_BYTES

    @classmethod
    def keygen_internal(cls, d: bytes, z: bytes) -> tuple[bytes, bytes]:
        """FIPS 203 Algorithm 16: ML-KEM.KeyGen_internal."""
        ek_pke, dk_pke = cls.kpke_keygen(d)
        ek = ek_pke
        dk = dk_pke + ek + cls.hash_h(ek) + z
        return ek, dk

    @classmethod
    def encaps_internal(cls, ek: bytes, m: bytes, *, use_fast_compress: bool = False) -> tuple[bytes, bytes]:
        """FIPS 203 Algorithm 17: ML-KEM.Encaps_internal."""
        k_shared, r = cls.hash_g(m + cls.hash_h(ek))
        c = cls.kpke_encrypt(ek, m, r, use_fast_compress=use_fast_compress)
        return k_shared, c

    @classmethod
    def decaps_internal(cls, dk: bytes, c: bytes, *, use_fast_compress: bool = False) -> tuple[bytes, bool]:
        """FIPS 203 Algorithm 18: ML-KEM.Decaps_internal.

        Returns (shared_secret, implicit_rejection_triggered).
        """
        dk_pke = dk[:DK_PKE_BYTES]
        ek_pke = dk[DK_PKE_BYTES : DK_PKE_BYTES + EK_BYTES]
        h = dk[DK_PKE_BYTES + EK_BYTES : DK_PKE_BYTES + EK_BYTES + 32]
        z = dk[DK_PKE_BYTES + EK_BYTES + 32 : DK_BYTES]
        m_prime = cls.kpke_decrypt(dk_pke, c, use_fast_compress=use_fast_compress)
        k_prime, r_prime = cls.hash_g(m_prime + h)
        k_bar = cls.hash_j(z + c)
        c_prime = cls.kpke_encrypt(ek_pke, m_prime, r_prime, use_fast_compress=use_fast_compress)
        if c == c_prime:
            return k_prime, False
        return k_bar, True


# ---------------------------------------------------------------------------
# Manifest, Exhaustive Arithmetic, and 4-Way Constant Sync Audits
# ---------------------------------------------------------------------------


def verify_acvp_manifest(case_dir: pathlib.Path) -> dict[str, Any]:
    manifest_path = case_dir / "reference" / "NIST_FIPS203_ACVP_MANIFEST.json"
    if not manifest_path.is_file():
        raise RuntimeError(f"Missing {manifest_path}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    if manifest.get("upstream_repo") != EXPECTED_ACVP_REPO:
        raise RuntimeError(f"Unexpected ACVP repo: {manifest.get('upstream_repo')}")
    if manifest.get("upstream_commit") != EXPECTED_ACVP_COMMIT:
        raise RuntimeError(f"Unexpected ACVP commit: {manifest.get('upstream_commit')}")
    if manifest.get("parameter_set") != EXPECTED_PARAMETER_SET:
        raise RuntimeError(f"Unexpected parameter set: {manifest.get('parameter_set')}")

    source_files: dict[str, Any] = manifest.get("source_files", {})
    if len(source_files) != EXPECTED_SOURCE_FILES:
        raise RuntimeError(f"Expected {EXPECTED_SOURCE_FILES} ACVP source files, found {len(source_files)}")
    for key, meta in source_files.items():
        if not isinstance(meta.get("sha256"), str) or len(meta["sha256"]) != 64:
            raise RuntimeError(f"Invalid SHA-256 metadata for ACVP source {key}")
        if not isinstance(meta.get("url"), str) or EXPECTED_ACVP_COMMIT not in meta["url"]:
            raise RuntimeError(f"ACVP source URL for {key} does not pin commit {EXPECTED_ACVP_COMMIT}")

    repo_root = case_dir.parent
    linked_files: dict[str, Any] = manifest.get("linked_sha3_kdf_files", {})
    if len(linked_files) != EXPECTED_LINKED_FILES:
        raise RuntimeError(f"Expected {EXPECTED_LINKED_FILES} linked sha3-kdf files, found {len(linked_files)}")
    linked_verified = 0
    for rel, meta in linked_files.items():
        target = repo_root / rel
        if not target.is_file():
            raise RuntimeError(f"Missing linked Case Study #3 file: {target}")
        actual_sha = sha256_file(target)
        actual_bytes = target.stat().st_size
        if actual_sha != meta["sha256"]:
            raise RuntimeError(f"Linked file SHA-256 mismatch for {rel}: expected {meta['sha256']}, got {actual_sha}")
        if actual_bytes != meta["bytes"]:
            raise RuntimeError(
                f"Linked file byte-size mismatch for {rel}: expected {meta['bytes']}, got {actual_bytes}"
            )
        linked_verified += 1

    kg = manifest.get("keyGen", [])
    enc = manifest.get("encap", [])
    dec_v = manifest.get("decap_valid", [])
    dec_r = manifest.get("decap_implicit_reject", [])
    ek_f = manifest.get("ek_check_fail", [])
    dk_f = manifest.get("dk_check_fail", [])

    total = len(kg) + len(enc) + len(dec_v) + len(dec_r) + len(ek_f) + len(dk_f)
    if total != EXPECTED_MANIFEST_VECTORS or manifest.get("vectors_count") != total:
        raise RuntimeError(f"Expected {EXPECTED_MANIFEST_VECTORS} ACVP vectors, found {total}")

    kat_harness_path = case_dir / "c" / "mlkem1024_kat_harness.c"
    kat_harness_synced = False
    kat_arrays_verified = 0
    if kat_harness_path.is_file():
        raw_c = kat_harness_path.read_text(encoding="utf-8")
        arr_re = re.compile(
            r"static\s+const\s+uint8_t\s+([A-Z0-9_]+)\s*\[\s*(\d+)\s*\]\s*=\s*\{(.*?)\}\s*;",
            re.DOTALL,
        )
        c_arrays: dict[str, bytes] = {}
        for m_arr in arr_re.finditer(raw_c):
            aname, alen_s, abody = m_arr.group(1), m_arr.group(2), m_arr.group(3)
            byte_tokens = re.findall(r"0x[0-9a-fA-F]+|\b\d+\b", abody)
            if len(byte_tokens) != int(alen_s):
                raise RuntimeError(
                    f"c/mlkem1024_kat_harness.c array {aname}: expected {alen_s} bytes, found {len(byte_tokens)}"
                )
            c_arrays[aname] = bytes(int(tok, 0) for tok in byte_tokens)

        expected_arrays: list[tuple[str, str]] = []
        for idx, vec in enumerate(kg):
            for field in ("d", "z", "ek", "dk"):
                expected_arrays.append((f"KG_{idx}_{field.upper()}", vec[field]))
        for idx, vec in enumerate(enc):
            for field in ("ek", "m", "c", "k"):
                expected_arrays.append((f"ENC_{idx}_{field.upper()}", vec[field]))
        for idx, vec in enumerate(dec_v):
            for field in ("dk", "c", "k"):
                expected_arrays.append((f"DECV_{idx}_{field.upper()}", vec[field]))
        for idx, vec in enumerate(dec_r):
            for field in ("dk", "c", "k"):
                expected_arrays.append((f"DECR_{idx}_{field.upper()}", vec[field]))
        for idx, vec in enumerate(ek_f):
            expected_arrays.append((f"EK_FAIL_{idx}", vec["ek"]))
        for idx, vec in enumerate(dk_f):
            expected_arrays.append((f"DK_FAIL_{idx}", vec["dk"]))

        for aname, exp_hex in expected_arrays:
            if aname not in c_arrays:
                raise RuntimeError(f"c/mlkem1024_kat_harness.c missing byte array {aname}")
            if c_arrays[aname].hex() != exp_hex.lower():
                raise RuntimeError(f"c/mlkem1024_kat_harness.c byte array mismatch for {aname}")
            kat_arrays_verified += 1
        kat_harness_synced = True

    return {
        "upstream_repo": manifest["upstream_repo"],
        "upstream_commit": manifest["upstream_commit"],
        "parameter_set": manifest["parameter_set"],
        "source_files_pinned": len(source_files),
        "linked_sha3_kdf_files_verified": linked_verified,
        "vectors_total": total,
        "breakdown": {
            "keyGen": len(kg),
            "encap": len(enc),
            "decap_valid": len(dec_v),
            "decap_implicit_reject": len(dec_r),
            "ek_check_fail": len(ek_f),
            "dk_check_fail": len(dk_f),
        },
        "c_kat_harness_synced": kat_harness_synced,
        "c_kat_arrays_verified": kat_arrays_verified,
        "_manifest": manifest,
    }


def eval_fips203_against_manifest(manifest: dict[str, Any]) -> dict[str, Any]:
    ev = Fips203MlKem1024

    kg_passed = 0
    for vec in manifest["keyGen"]:
        d = bytes.fromhex(vec["d"])
        z = bytes.fromhex(vec["z"])
        ek, dk = ev.keygen_internal(d, z)
        if ek.hex() != vec["ek"] or dk.hex() != vec["dk"]:
            raise RuntimeError(f"FIPS 203 evaluator keyGen mismatch on {vec['id']}")
        if not ev.check_ek(ek) or not ev.check_dk(dk):
            raise RuntimeError(f"FIPS 203 evaluator key check failed on valid keyGen {vec['id']}")
        kg_passed += 1

    enc_passed = 0
    for vec in manifest["encap"]:
        ek = bytes.fromhex(vec["ek"])
        m = bytes.fromhex(vec["m"])
        if not ev.check_ek(ek):
            raise RuntimeError(f"FIPS 203 evaluator ek check failed on encap {vec['id']}")
        k_exact, c_exact = ev.encaps_internal(ek, m, use_fast_compress=False)
        k_fast, c_fast = ev.encaps_internal(ek, m, use_fast_compress=True)
        if k_exact.hex() != vec["k"] or c_exact.hex() != vec["c"]:
            raise RuntimeError(f"FIPS 203 evaluator encap mismatch on {vec['id']}")
        if k_fast != k_exact or c_fast != c_exact:
            raise RuntimeError(f"Fast multiply-shift compress diverged on encap {vec['id']}")
        if not ev.check_ct(c_exact):
            raise RuntimeError(f"Ciphertext length check failed on encap {vec['id']}")
        enc_passed += 1

    dec_valid_passed = 0
    for vec in manifest["decap_valid"]:
        dk = bytes.fromhex(vec["dk"])
        c = bytes.fromhex(vec["c"])
        if not ev.check_dk(dk) or not ev.check_ct(c):
            raise RuntimeError(f"FIPS 203 evaluator dk/ct check failed on decap_valid {vec['id']}")
        k_exact, rej_exact = ev.decaps_internal(dk, c, use_fast_compress=False)
        k_fast, rej_fast = ev.decaps_internal(dk, c, use_fast_compress=True)
        if k_exact.hex() != vec["k"] or rej_exact is not False:
            raise RuntimeError(f"FIPS 203 evaluator decap_valid mismatch on {vec['id']}")
        if k_fast != k_exact or rej_fast is not False:
            raise RuntimeError(f"Fast multiply-shift compress diverged on decap_valid {vec['id']}")
        dec_valid_passed += 1

    dec_reject_passed = 0
    for vec in manifest["decap_implicit_reject"]:
        dk = bytes.fromhex(vec["dk"])
        c = bytes.fromhex(vec["c"])
        if not ev.check_dk(dk) or not ev.check_ct(c):
            raise RuntimeError(f"FIPS 203 evaluator dk/ct check failed on decap_implicit_reject {vec['id']}")
        k_exact, rej_exact = ev.decaps_internal(dk, c, use_fast_compress=False)
        k_fast, rej_fast = ev.decaps_internal(dk, c, use_fast_compress=True)
        z = dk[DK_BYTES - 32 :]
        if k_exact.hex() != vec["k"] or rej_exact is not True or k_exact != ev.hash_j(z + c):
            raise RuntimeError(f"FIPS 203 evaluator decap_implicit_reject mismatch on {vec['id']}")
        if k_fast != k_exact or rej_fast is not True:
            raise RuntimeError(f"Fast multiply-shift compress diverged on decap_implicit_reject {vec['id']}")
        dec_reject_passed += 1

    ek_fail_passed = 0
    for vec in manifest["ek_check_fail"]:
        ek = bytes.fromhex(vec["ek"])
        if ev.check_ek(ek) is not False or vec["testPassed"] is not False:
            raise RuntimeError(f"FIPS 203 evaluator ek_check_fail mismatch on {vec['id']}")
        ek_fail_passed += 1

    dk_fail_passed = 0
    for vec in manifest["dk_check_fail"]:
        dk = bytes.fromhex(vec["dk"])
        if ev.check_dk(dk) is not False or vec["testPassed"] is not False:
            raise RuntimeError(f"FIPS 203 evaluator dk_check_fail mismatch on {vec['id']}")
        dk_fail_passed += 1

    # Round-trip KEM check using keyGen vector 0 + deterministic m
    kg0 = manifest["keyGen"][0]
    ek0 = bytes.fromhex(kg0["ek"])
    dk0 = bytes.fromhex(kg0["dk"])
    z0 = bytes.fromhex(kg0["z"])
    m0 = bytes(range(32))
    k_enc, c_enc = ev.encaps_internal(ek0, m0, use_fast_compress=True)
    k_dec, rej_dec = ev.decaps_internal(dk0, c_enc, use_fast_compress=True)
    if k_dec != k_enc or rej_dec is not False:
        raise RuntimeError("ML-KEM-1024 round-trip encapsulation/decapsulation failed")
    c_tampered = bytes([c_enc[0] ^ 0x01]) + c_enc[1:]
    k_rej, rej_flag = ev.decaps_internal(dk0, c_tampered, use_fast_compress=True)
    if rej_flag is not True or k_rej != ev.hash_j(z0 + c_tampered) or k_rej == k_enc:
        raise RuntimeError("ML-KEM-1024 tampered ciphertext implicit rejection failed")

    # Montgomery NTT / InvNTT / MultiplyNTTs parity against exact FIPS 203
    f = [(37 * i + 11) % Q for i in range(N)]
    g = [(91 * i + 203) % Q for i in range(N)]
    f_hat_std = ev.ntt(f)
    f_hat_mont = [x % Q for x in ev.ntt_mont(f)]
    if f_hat_std != f_hat_mont:
        raise RuntimeError("Montgomery NTT diverged from exact FIPS 203 Algorithm 9")
    f_back_mont = [x % Q for x in ev.inv_ntt_mont(ev.ntt_mont(f))]
    if f_back_mont != f:
        raise RuntimeError("Montgomery InvNTT(NTT(f)) != f (mod q)")
    g_hat_mont_raw = ev.ntt_mont(g)
    prod_std = ev.multiply_ntts(f_hat_std, ev.ntt(g))
    prod_mont = [x % Q for x in ev.multiply_ntts_mont(ev.ntt_mont(f), g_hat_mont_raw)]
    if prod_std != prod_mont:
        raise RuntimeError("Montgomery MultiplyNTTs diverged from exact FIPS 203 Algorithms 11-12")

    return {
        "keyGen_passed": kg_passed,
        "encap_passed": enc_passed,
        "decap_valid_passed": dec_valid_passed,
        "decap_implicit_reject_passed": dec_reject_passed,
        "ek_check_fail_passed": ek_fail_passed,
        "dk_check_fail_passed": dk_fail_passed,
        "total_vectors_passed": (
            kg_passed + enc_passed + dec_valid_passed + dec_reject_passed + ek_fail_passed + dk_fail_passed
        ),
        "roundtrip_and_tamper_verified": True,
        "montgomery_ntt_parity_verified": True,
    }


def verify_exhaustive_arith_bounds() -> dict[str, Any]:
    ev = Fips203MlKem1024

    # 1. Exhaustive 3329-point division-free Compress_d parity + Decompress_d rounding error
    compress_results: dict[str, dict[str, Any]] = {}
    for d in (1, 5, 11):
        bound = (Q + (1 << (d + 1)) - 1) // (1 << (d + 1))
        max_err = 0
        max_prod = 0
        for x in range(Q):
            exact = ev.compress_exact(d, x)
            fast = ev.compress_fast_u64(d, x)
            if fast != exact:
                raise RuntimeError(f"Compress_{d} mismatch at x={x}: exact={exact}, fast={fast}")
            num = (x << d) + COMPRESS_HALF_Q
            prod = num * COMPRESS_MUL
            if (prod >> COMPRESS_SHIFT) != (num // Q):
                raise RuntimeError(f"Compress_{d} unmasked quotient mismatch at x={x}")
            max_prod = max(max_prod, prod)
            x2 = ev.decompress(d, exact)
            err = min((x2 - x) % Q, (x - x2) % Q)
            if err > bound:
                raise RuntimeError(f"Decompress_{d} error {err} > bound {bound} at x={x}")
            max_err = max(max_err, err)
        if max_prod >= (1 << 64):
            raise RuntimeError(f"Compress_{d} uint64 overflow: max_prod={max_prod}")
        compress_results[f"d{d}"] = {
            "points_verified": Q,
            "max_product_u64": max_prod,
            "max_product_bits": max_prod.bit_length(),
            "decompress_max_mod_error": max_err,
            "decompress_fips203_bound": bound,
        }

    # 2. Exhaustive 65536-point int16_t Barrett reduction
    barrett_min, barrett_max = Q, -Q
    for a in range(-32768, 32768):
        r = ev.barrett_reduce(a)
        if (r - a) % Q != 0 or not (-1664 <= r <= 1664):
            raise RuntimeError(f"Barrett reduction failed at a={a}: r={r}")
        barrett_min = min(barrett_min, r)
        barrett_max = max(barrett_max, r)

    # 3. Montgomery constants & ZETAS_MONT / ZETAS_BASEMUL relations
    if (Q * QINV_UINT16) % MONT_R != 1 or (QINV_INT16 % MONT_R) != QINV_UINT16:
        raise RuntimeError("QINV constant identity failed")
    if (F_INVNTT_STD * 128) % Q != 1:
        raise RuntimeError("F_INVNTT_STD != 128^-1 mod q")
    if (F_INVNTT_MONT_STD * MONT_RINV_MOD_Q) % Q != F_INVNTT_STD:
        raise RuntimeError("F_INVNTT_MONT_STD identity failed")
    if (F_INVNTT_MONT_R2 * MONT_RINV_MOD_Q) % Q != (F_INVNTT_STD * MONT_R) % Q:
        raise RuntimeError("F_INVNTT_MONT_R2 identity failed")

    for i in range(64):
        if ZETAS_BASEMUL[2 * i] != ZETAS_STD[64 + i]:
            raise RuntimeError(f"ZETAS_BASEMUL even identity failed at i={i}")
        if ZETAS_BASEMUL[2 * i + 1] != (Q - ZETAS_STD[64 + i]) % Q:
            raise RuntimeError(f"ZETAS_BASEMUL odd identity failed at i={i}")

    for i in range(128):
        z_mont = ZETAS_MONT[i]
        if not (-1664 <= z_mont <= 1664):
            raise RuntimeError(f"ZETAS_MONT[{i}]={z_mont} out of centered range [-1664, 1664]")
        for sample_x in (-1664, -1, 0, 1, 1664, 3328):
            prod = ev.fqmul(z_mont, sample_x)
            if (prod - ZETAS_STD[i] * sample_x) % Q != 0:
                raise RuntimeError(f"fqmul(ZETAS_MONT[{i}], {sample_x}) congruence failed")

    return {
        "compress_mul": COMPRESS_MUL,
        "compress_shift": COMPRESS_SHIFT,
        "compress_half_q": COMPRESS_HALF_Q,
        "compress_decompress": compress_results,
        "barrett_v": BARRETT_V,
        "barrett_points_verified": 65536,
        "barrett_output_range": [barrett_min, barrett_max],
        "montgomery_qinv_int16": QINV_INT16,
        "montgomery_qinv_uint16": QINV_UINT16,
        "montgomery_r_mod_q": MONT_R_MOD_Q,
        "montgomery_r2_mod_q": MONT_R2_MOD_Q,
        "f_invntt_std": F_INVNTT_STD,
        "f_invntt_mont_std": F_INVNTT_MONT_STD,
        "f_invntt_mont_r2": F_INVNTT_MONT_R2,
        "zetas_count": len(ZETAS_STD),
        "zetas_mont_centered_verified": True,
    }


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


def extract_rocq_scalar(text: str, name: str) -> int:
    m = re.search(
        rf"Definition\s+{re.escape(name)}\b[^\n]*?:=\s*(?:(?:Int64|Int)\.repr\s+)?\(?\s*(-?(?:0x[0-9a-fA-F]+|\d+))",
        text,
    )
    if not m:
        raise RuntimeError(f"Could not locate Rocq scalar Definition {name}")
    return int(m.group(1), 0)


def extract_acsl_logic_fn_table(text: str, name: str, count: int) -> list[int]:
    m = re.search(
        rf"logic\s+\S+\s+{re.escape(name)}\s*\(\s*integer\s+([A-Za-z_][A-Za-z0-9_]*)\s*\)\s*=(.*?);",
        text,
        re.DOTALL,
    )
    if not m:
        raise RuntimeError(f"Could not locate ACSL logic function {name}")
    return _eval_acsl_ternary_table(m.group(2), m.group(1), count)


def audit_four_way_sync(case_dir: pathlib.Path) -> dict[str, Any]:
    """4-way constant sync across FIPS 203 reference, ACSL specs, C99 sources, and Rocq 9.2."""
    c_dir = case_dir / "c"
    rocq_dir = case_dir / "rocq"
    if not c_dir.is_dir() or not rocq_dir.is_dir():
        raise RuntimeError("Missing c/ or rocq/ directory (use --phase0 before C/Rocq files exist)")

    required_c = (
        "mlkem1024_types.h",
        "mlkem1024_ntt_spec.h",
        "mlkem1024_codec_spec.h",
        "mlkem1024_pke_spec.h",
        "mlkem1024_kem_spec.h",
        "mlkem1024_ntt.c",
        "mlkem1024_codec.c",
        "mlkem1024_pke.c",
        "mlkem1024_kem.c",
    )
    required_rocq = (
        "MlkemField.v",
        "MlkemNtt.v",
        "MlkemCodec.v",
        "MlkemSpec.v",
    )
    for fname in required_c:
        if not (c_dir / fname).is_file():
            raise RuntimeError(f"Missing required C file for 4-way sync: c/{fname}")
    for fname in required_rocq:
        if not (rocq_dir / fname).is_file():
            raise RuntimeError(f"Missing required Rocq file for 4-way sync: rocq/{fname}")

    types_h = (c_dir / "mlkem1024_types.h").read_text(encoding="utf-8")
    ntt_spec_h = (c_dir / "mlkem1024_ntt_spec.h").read_text(encoding="utf-8")
    codec_spec_h = (c_dir / "mlkem1024_codec_spec.h").read_text(encoding="utf-8")
    ntt_c = (c_dir / "mlkem1024_ntt.c").read_text(encoding="utf-8")
    codec_c = (c_dir / "mlkem1024_codec.c").read_text(encoding="utf-8")
    pke_c = (c_dir / "mlkem1024_pke.c").read_text(encoding="utf-8")
    kem_c = (c_dir / "mlkem1024_kem.c").read_text(encoding="utf-8")

    field_v = (rocq_dir / "MlkemField.v").read_text(encoding="utf-8")
    ntt_v = (rocq_dir / "MlkemNtt.v").read_text(encoding="utf-8")

    # 1. Closed ACSL extraction
    acsl_zetas_mont = extract_acsl_logic_fn_table(ntt_spec_h, "MlkemZetaMont", 128)
    for tok in ("3329", "65536", "-1664", "1664"):
        if tok not in ntt_spec_h:
            raise RuntimeError(f"c/mlkem1024_ntt_spec.h missing expected ACSL arithmetic constant {tok}")
    for tok in ("MlkemCompressSpec", "MlkemDecompressSpec", "1664", "3329", "2048"):
        if tok not in codec_spec_h:
            raise RuntimeError(f"c/mlkem1024_codec_spec.h missing expected ACSL spec token {tok}")

    # 2. C99 macros and implementation arrays
    c_q = extract_c_macro_int(types_h, "MLKEM_Q")
    c_q_u = extract_c_macro_int(types_h, "MLKEM_Q_U")
    c_n = extract_c_macro_int(types_h, "MLKEM_N")
    c_k = extract_c_macro_int(types_h, "MLKEM_K")
    c_eta1 = extract_c_macro_int(types_h, "MLKEM_ETA1")
    c_eta2 = extract_c_macro_int(types_h, "MLKEM_ETA2")
    c_du = extract_c_macro_int(types_h, "MLKEM_DU")
    c_dv = extract_c_macro_int(types_h, "MLKEM_DV")
    c_zeta = extract_c_macro_int(types_h, "MLKEM_ZETA")

    c_ek_bytes = extract_c_macro_int(types_h, "MLKEM_EK_BYTES")
    c_dk_pke_bytes = extract_c_macro_int(types_h, "MLKEM_DK_PKE_BYTES")
    c_dk_bytes = extract_c_macro_int(types_h, "MLKEM_DK_BYTES")
    c_ct_bytes = extract_c_macro_int(types_h, "MLKEM_CT_BYTES")
    c_ss_bytes = extract_c_macro_int(types_h, "MLKEM_SS_BYTES")
    c_seed_bytes = extract_c_macro_int(types_h, "MLKEM_SEED_BYTES")
    c_poly_bytes = extract_c_macro_int(types_h, "MLKEM_POLY_BYTES")
    c_poly_u_bytes = extract_c_macro_int(types_h, "MLKEM_POLY_U_BYTES")
    c_poly_v_bytes = extract_c_macro_int(types_h, "MLKEM_POLY_V_BYTES")

    c_qinv_u16 = extract_c_macro_int(types_h, "MLKEM_QINV_U16")
    c_qinv_i16 = extract_c_macro_int(types_h, "MLKEM_QINV_I16")
    c_barrett_v = extract_c_macro_int(types_h, "MLKEM_BARRETT_V")
    c_barrett_shift = extract_c_macro_int(types_h, "MLKEM_BARRETT_SHIFT")
    c_mont_r_mod_q = extract_c_macro_int(types_h, "MLKEM_MONT_R_MOD_Q")
    c_mont_r2_mod_q = extract_c_macro_int(types_h, "MLKEM_MONT_R2_MOD_Q")
    c_f_invntt_std = extract_c_macro_int(types_h, "MLKEM_F_INVNTT_STD")
    c_f_invntt_mont = extract_c_macro_int(types_h, "MLKEM_F_INVNTT_MONT")
    c_f_invntt_r2 = extract_c_macro_int(types_h, "MLKEM_F_INVNTT_R2")
    c_compress_half_q = extract_c_macro_int(types_h, "MLKEM_COMPRESS_HALF_Q")
    c_compress_mul = extract_c_macro_int(types_h, "MLKEM_COMPRESS_MUL")
    c_compress_shift = extract_c_macro_int(types_h, "MLKEM_COMPRESS_SHIFT")

    c_zetas_mont = extract_c_array(ntt_c, r"[A-Za-z0-9_]*ZETAS_MONT[A-Za-z0-9_]*", 128)
    for tok in ("MLKEM_QINV_U16", "MLKEM_BARRETT_V", "MLKEM_F_INVNTT_MONT", "MLKEM_MONT_R2_MOD_Q"):
        if tok not in ntt_c:
            raise RuntimeError(f"c/mlkem1024_ntt.c missing expected macro usage {tok}")
    for tok in ("MLKEM_COMPRESS_HALF_Q", "MLKEM_COMPRESS_MUL", "MLKEM_COMPRESS_SHIFT"):
        if tok not in codec_c:
            raise RuntimeError(f"c/mlkem1024_codec.c missing expected macro usage {tok}")
    for tok in ("MLKEM_K", "MLKEM_SEED_BYTES", "MLKEM_EK_BYTES"):
        if tok not in pke_c:
            raise RuntimeError(f"c/mlkem1024_pke.c missing expected macro usage {tok}")
    for tok in ("MLKEM_EK_BYTES", "MLKEM_DK_BYTES", "MLKEM_CT_BYTES", "MLKEM_SS_BYTES"):
        if tok not in kem_c:
            raise RuntimeError(f"c/mlkem1024_kem.c missing expected macro usage {tok}")

    # 3. Rocq extraction
    rocq_q = extract_rocq_scalar(field_v, "mlkem_q")
    rocq_n = extract_rocq_scalar(field_v, "mlkem_n")
    rocq_k = extract_rocq_scalar(field_v, "mlkem_k")
    rocq_eta1 = extract_rocq_scalar(field_v, "mlkem_eta1")
    rocq_eta2 = extract_rocq_scalar(field_v, "mlkem_eta2")
    rocq_du = extract_rocq_scalar(field_v, "mlkem_du")
    rocq_dv = extract_rocq_scalar(field_v, "mlkem_dv")
    rocq_zeta = extract_rocq_scalar(field_v, "mlkem_zeta")
    rocq_ek_bytes = extract_rocq_scalar(field_v, "mlkem_ek_bytes")
    rocq_dk_pke_bytes = extract_rocq_scalar(field_v, "mlkem_dk_pke_bytes")
    rocq_dk_bytes = extract_rocq_scalar(field_v, "mlkem_dk_bytes")
    rocq_ct_bytes = extract_rocq_scalar(field_v, "mlkem_ct_bytes")
    rocq_ss_bytes = extract_rocq_scalar(field_v, "mlkem_ss_bytes")
    rocq_seed_bytes = extract_rocq_scalar(field_v, "mlkem_seed_bytes")
    rocq_qinv_u16 = extract_rocq_scalar(field_v, "qinv_uint16")
    rocq_qinv_i16 = extract_rocq_scalar(field_v, "qinv_int16")
    rocq_barrett_v = extract_rocq_scalar(field_v, "barrett_v")
    rocq_barrett_shift = extract_rocq_scalar(field_v, "barrett_shift")
    rocq_mont_r_mod_q = extract_rocq_scalar(field_v, "mont_r_mod_q")
    rocq_mont_r2_mod_q = extract_rocq_scalar(field_v, "mont_r2_mod_q")
    rocq_f_invntt_std = extract_rocq_scalar(field_v, "f_invntt_std")
    rocq_f_invntt_mont = extract_rocq_scalar(field_v, "f_invntt_mont_std")
    rocq_f_invntt_r2 = extract_rocq_scalar(field_v, "f_invntt_mont_r2")
    rocq_compress_half_q = extract_rocq_scalar(field_v, "compress_half_q")
    rocq_compress_mul = extract_rocq_scalar(field_v, "compress_mul")
    rocq_compress_shift = extract_rocq_scalar(field_v, "compress_shift")
    rocq_zetas_std = extract_rocq_list(ntt_v, "zetas_std", 128)
    rocq_zetas_mont = extract_rocq_list(ntt_v, "zetas_mont", 128)

    # 4. Assert 4-way equality across FIPS 203 reference, ACSL, C99, and Rocq
    scalar_checks = [
        ("MLKEM_Q", Q, c_q, rocq_q),
        ("MLKEM_Q_U", Q, c_q_u, rocq_q),
        ("MLKEM_N", N, c_n, rocq_n),
        ("MLKEM_K", K, c_k, rocq_k),
        ("MLKEM_ETA1", ETA1, c_eta1, rocq_eta1),
        ("MLKEM_ETA2", ETA2, c_eta2, rocq_eta2),
        ("MLKEM_DU", DU, c_du, rocq_du),
        ("MLKEM_DV", DV, c_dv, rocq_dv),
        ("MLKEM_ZETA", ZETA, c_zeta, rocq_zeta),
        ("MLKEM_EK_BYTES", EK_BYTES, c_ek_bytes, rocq_ek_bytes),
        ("MLKEM_DK_PKE_BYTES", DK_PKE_BYTES, c_dk_pke_bytes, rocq_dk_pke_bytes),
        ("MLKEM_DK_BYTES", DK_BYTES, c_dk_bytes, rocq_dk_bytes),
        ("MLKEM_CT_BYTES", CT_BYTES, c_ct_bytes, rocq_ct_bytes),
        ("MLKEM_SS_BYTES", SS_BYTES, c_ss_bytes, rocq_ss_bytes),
        ("MLKEM_SEED_BYTES", SEED_BYTES, c_seed_bytes, rocq_seed_bytes),
        ("MLKEM_POLY_BYTES", POLY_BYTES, c_poly_bytes, POLY_BYTES),
        ("MLKEM_POLY_U_BYTES", POLY_U_BYTES, c_poly_u_bytes, POLY_U_BYTES),
        ("MLKEM_POLY_V_BYTES", POLY_V_BYTES, c_poly_v_bytes, POLY_V_BYTES),
        ("QINV_UINT16", QINV_UINT16, c_qinv_u16, rocq_qinv_u16),
        ("QINV_INT16", QINV_INT16, c_qinv_i16, rocq_qinv_i16),
        ("BARRETT_V", BARRETT_V, c_barrett_v, rocq_barrett_v),
        ("BARRETT_SHIFT", BARRETT_SHIFT, c_barrett_shift, rocq_barrett_shift),
        ("MONT_R_MOD_Q", MONT_R_MOD_Q, c_mont_r_mod_q, rocq_mont_r_mod_q),
        ("MONT_R2_MOD_Q", MONT_R2_MOD_Q, c_mont_r2_mod_q, rocq_mont_r2_mod_q),
        ("F_INVNTT_STD", F_INVNTT_STD, c_f_invntt_std, rocq_f_invntt_std),
        ("F_INVNTT_MONT_STD", F_INVNTT_MONT_STD, c_f_invntt_mont, rocq_f_invntt_mont),
        ("F_INVNTT_MONT_R2", F_INVNTT_MONT_R2, c_f_invntt_r2, rocq_f_invntt_r2),
        ("COMPRESS_HALF_Q", COMPRESS_HALF_Q, c_compress_half_q, rocq_compress_half_q),
        ("COMPRESS_MUL", COMPRESS_MUL, c_compress_mul, rocq_compress_mul),
        ("COMPRESS_SHIFT", COMPRESS_SHIFT, c_compress_shift, rocq_compress_shift),
    ]
    for name, exp, v_c, v_r in scalar_checks:
        if not (exp == v_c == v_r):
            raise RuntimeError(f"4-way constant sync mismatch for {name}: ref={exp}, c={v_c}, rocq={v_r}")
    if not (ZETAS_MONT == acsl_zetas_mont == c_zetas_mont == rocq_zetas_mont):
        raise RuntimeError("4-way ZETAS_MONT[128] mismatch across FIPS 203, ACSL, C99, and Rocq")
    if rocq_zetas_std != ZETAS_STD:
        raise RuntimeError("Rocq zetas_std[128] list does not match locked FIPS 203 ZETAS_STD")

    return {
        "status": "passed",
        "params_matched": {
            "Q": Q,
            "N": N,
            "K": K,
            "ETA1": ETA1,
            "ETA2": ETA2,
            "DU": DU,
            "DV": DV,
            "ZETA": ZETA,
        },
        "sizes_matched": {
            "EK_BYTES": EK_BYTES,
            "DK_PKE_BYTES": DK_PKE_BYTES,
            "DK_BYTES": DK_BYTES,
            "CT_BYTES": CT_BYTES,
            "SS_BYTES": SS_BYTES,
            "SEED_BYTES": SEED_BYTES,
        },
        "arith_constants_matched": {
            "QINV_UINT16": QINV_UINT16,
            "QINV_INT16": QINV_INT16,
            "BARRETT_V": BARRETT_V,
            "BARRETT_SHIFT": BARRETT_SHIFT,
            "MONT_R_MOD_Q": MONT_R_MOD_Q,
            "MONT_R2_MOD_Q": MONT_R2_MOD_Q,
            "F_INVNTT_STD": F_INVNTT_STD,
            "F_INVNTT_MONT_STD": F_INVNTT_MONT_STD,
            "F_INVNTT_MONT_R2": F_INVNTT_MONT_R2,
            "COMPRESS_HALF_Q": COMPRESS_HALF_Q,
            "COMPRESS_MUL": COMPRESS_MUL,
            "COMPRESS_SHIFT": COMPRESS_SHIFT,
        },
        "zetas_std_matched": 128,
        "zetas_mont_matched": 128,
        "acsl_zetas_mont_matched": 128,
        "sources_synced": [
            *(f"c/{f}" for f in required_c),
            *(f"rocq/{f}" for f in required_rocq),
        ],
    }


def collect_pin_files(case_dir: pathlib.Path) -> dict[str, dict[str, Any]]:
    entries: dict[str, dict[str, Any]] = {}
    patterns = [
        "reference/NIST_FIPS203_ACVP_MANIFEST.json",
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
    parser = argparse.ArgumentParser(description="4-way FIPS 203/ACSL/C99/Rocq sync & pure-Python ML-KEM-1024 audit.")
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--write-sums", action="store_true", help="Write reports/SHA256SUMS.json")
    parser.add_argument("--verify-sums", action="store_true", help="Verify reports/SHA256SUMS.json")
    parser.add_argument(
        "--phase0",
        action="store_true",
        help="Validate ACVP manifest, linked sha3-kdf hashes, Python FIPS 203 evaluator, and exhaustive bounds only.",
    )
    args = parser.parse_args(argv)

    case_dir = pathlib.Path(__file__).resolve().parent.parent
    acvp_info = verify_acvp_manifest(case_dir)
    manifest_data = acvp_info.pop("_manifest")
    eval_info = eval_fips203_against_manifest(manifest_data)
    arith_info = verify_exhaustive_arith_bounds()

    if args.phase0:
        sync_info: dict[str, Any] = {"status": "skipped_phase0"}
    else:
        sync_info = audit_four_way_sync(case_dir)

    sums_info: dict[str, Any] | None = None
    if args.verify_sums:
        sums_info = verify_sha256sums(case_dir)

    report = {
        "status": "passed",
        "phase0_only": args.phase0,
        "acvp_manifest": acvp_info,
        "python_fips203_evaluator": eval_info,
        "exhaustive_arith_bounds": arith_info,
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
        f"[spec-sync] PASSED ({mode}): ACVP {acvp_info['upstream_commit'][:8]} "
        f"({acvp_info['source_files_pinned']}/4 raw JSONs, "
        f"{acvp_info['linked_sha3_kdf_files_verified']}/4 linked sha3-kdf files), "
        f"FIPS 203 evaluator {eval_info['total_vectors_passed']}/{EXPECTED_MANIFEST_VECTORS} vectors, "
        f"exhaustive Compress/Decompress (3x3329) + Barrett (65536) + Montgomery NTT OK."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
