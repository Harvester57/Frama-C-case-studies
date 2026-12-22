#!/usr/bin/env python3
"""Independent 4-way specification-sync auditor and pure-Python FIPS 204 ML-DSA-87 evaluator.

Audits:
  1. Pinned NIST ACVP FIPS 204 ML-DSA-87 manifest (reference/NIST_FIPS204_ACVP_MANIFEST.json)
     from usnistgov/ACVP-Server commit 3adf0837732eab0f801b387692b2db2166687208,
     including SHA-256 + byte-size verification of the 4 linked Case Study #3 SHA-3/Keccak files
     and the 5 BSD-3-Clause Galois Cryptol ML-DSA reference files.
  2. Zero-dependency pure-Python FIPS 204 ML-DSA-87 evaluator (Algorithms 1-42) verifying
     all 24 pinned ACVP vectors (4 keyGen, 4 sigGen_det including kappa > 0 multi-rejection,
     2 sigGen_hedged, 2 sigGen_external_mu, 4 sigVer_valid, 8 sigVer_invalid) plus round-trip,
     strict hint/eta2 decoding rejection, z-norm rejection, and Montgomery-domain NTT parity.
  3. Exhaustive 8,380,417-point arithmetic parity for constant-time Power2Round and division-free
     Decompose (gamma2 = (q - 1) / 32), boundary/stress verification of reduce32, mont_reduce,
     make_hint/use_hint, and 256-entry Montgomery twiddle congruence checks.
  4. 4-way constant synchronization across FIPS 204 reference, closed ACSL headers,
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
# Locked FIPS 204 ML-DSA-87 Parameters and Arithmetic Constants
# ---------------------------------------------------------------------------

EXPECTED_ACVP_REPO = "usnistgov/ACVP-Server"
EXPECTED_ACVP_COMMIT = "3adf0837732eab0f801b387692b2db2166687208"
EXPECTED_PARAMETER_SET = "ML-DSA-87"
EXPECTED_MANIFEST_VECTORS = 24
EXPECTED_SOURCE_FILES = 6
EXPECTED_LINKED_FILES = 4
EXPECTED_GALOIS_COMMIT = "8b74f5fc2b77fc7bbb587ba2217990b1963e9d6c"
EXPECTED_GALOIS_FILES = 5

Q = 8380417
HALF_Q = (Q - 1) // 2  # 4190208
N = 256
K = 8
L = 7
D = 13
TAU = 60
GAMMA1 = 1 << 19  # 524288
GAMMA2 = (Q - 1) // 32  # 261888
ETA = 2
BETA = TAU * ETA  # 120
OMEGA = 75
ZETA = 1753

PK_BYTES = 32 + 320 * K  # 2592
SK_BYTES = 32 + 32 + 64 + 96 * (L + K) + 416 * K  # 4896
SIG_BYTES = 64 + 640 * L + OMEGA + K  # 4627
SEED_BYTES = 32
CRH_BYTES = 64
TR_BYTES = 64
RNDBYTES = 32
CTILDE_BYTES = 64
POLYT1_PACKEDBYTES = 320
POLYT0_PACKEDBYTES = 416
POLYETA_PACKEDBYTES = 96
POLYW1_PACKEDBYTES = 128
POLYZ_PACKEDBYTES = 640
HINT_BYTES = OMEGA + K  # 83
W1_PACKEDBYTES = K * POLYW1_PACKEDBYTES  # 1024
MAX_CTX_LEN = 255
MAX_MSG_LEN = 65536
SIGN_MAX_ATTEMPTS = 1024
XOF_MAX_BLOCKS = 128

MONT_R = 1 << 32  # 4294967296
QINV_U32 = 58728449  # (8380417 * 58728449) % 2^32 == 1
QINV_I32 = 58728449  # Fits as positive signed int32_t
MONT_R_MOD_Q = MONT_R % Q  # 4193792
MONT_R_CENTERED = MONT_R_MOD_Q - Q  # -4186625
MONT_R2_MOD_Q = (MONT_R * MONT_R) % Q  # 2365951 (positive & centered)
MONT_RINV_MOD_Q = pow(MONT_R, -1, Q)  # 8265825

F_INVNTT_STD = pow(N, -1, Q)  # 8347681
F_INVNTT_MONT = (F_INVNTT_STD * MONT_R) % Q  # 16382 (positive & centered)
F_INVNTT_R2 = (F_INVNTT_STD * MONT_R * MONT_R) % Q  # 41978 (positive & centered)

DECOMPOSE_ALPHA = 2 * GAMMA2  # 523776
DECOMPOSE_M = (Q - 1) // DECOMPOSE_ALPHA  # 16
DECOMPOSE_MUL = 1025
REDUCE32_BIAS = 1 << 22  # 4194304
POWER2ROUND_HALF = 1 << (D - 1)  # 4096


def bit_rev_8(x: int) -> int:
    r = 0
    for _ in range(8):
        r = (r << 1) | (x & 1)
        x >>= 1
    return r


def to_centered(x: int) -> int:
    v = x % Q
    return v - Q if v > HALF_Q else v


# Uniform 256-entry twiddle convention:
#   ZETAS_STD[i]  = 1753^{BitRev_8(i)} mod q  (index 0 is 1, unused by NTT loops 1..255)
#   ZETAS_MONT[i] = to_centered((ZETAS_STD[i] * 2^32) mod q) in [-4190208, 4190208]
ZETAS_STD: list[int] = [pow(ZETA, bit_rev_8(i), Q) for i in range(N)]
ZETAS_MONT: list[int] = [to_centered((z * MONT_R) % Q) for z in ZETAS_STD]


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Pure-Python FIPS 204 ML-DSA-87 Reference Evaluator
# ---------------------------------------------------------------------------


class Fips204MlDsa87:
    """Zero-dependency pure-Python implementation of NIST FIPS 204 ML-DSA-87."""

    @staticmethod
    def shake128(data: bytes, nbytes: int) -> bytes:
        return hashlib.shake_128(data).digest(nbytes)

    @staticmethod
    def shake256(data: bytes, nbytes: int) -> bytes:
        return hashlib.shake_256(data).digest(nbytes)

    @staticmethod
    def mod_pm(r: int, alpha: int) -> int:
        v = r % alpha
        if v > alpha // 2:
            v -= alpha
        return v

    @classmethod
    def power2round_exact(cls, r: int) -> tuple[int, int]:
        """FIPS 204 Algorithm 35: Power2Round."""
        rp = r % Q
        r0 = cls.mod_pm(rp, 1 << D)
        return (rp - r0) >> D, r0

    @staticmethod
    def power2round_ct(r: int) -> tuple[int, int]:
        """Constant-time bit-shift Power2Round for 0 <= r < q."""
        r1 = (r + POWER2ROUND_HALF - 1) >> D
        r0 = r - (r1 << D)
        return r1, r0

    @classmethod
    def decompose_exact(cls, r: int) -> tuple[int, int]:
        """FIPS 204 Algorithm 36: Decompose."""
        rp = r % Q
        r0 = cls.mod_pm(rp, DECOMPOSE_ALPHA)
        if rp - r0 == Q - 1:
            return 0, r0 - 1
        return (rp - r0) // DECOMPOSE_ALPHA, r0

    @staticmethod
    def decompose_ct(r: int) -> tuple[int, int]:
        """Constant-time division-free Decompose for 0 <= r < q (gamma2 = (q-1)/32)."""
        a1 = (r + 127) >> 7
        a1 = (a1 * DECOMPOSE_MUL + (1 << 21)) >> 22
        a1 &= 15
        a0 = r - a1 * DECOMPOSE_ALPHA
        if a0 > HALF_Q:
            a0 -= Q
        return a1, a0

    @classmethod
    def highbits(cls, r: int) -> int:
        return cls.decompose_exact(r)[0]

    @classmethod
    def lowbits(cls, r: int) -> int:
        return cls.decompose_exact(r)[1]

    @classmethod
    def make_hint(cls, z: int, r: int) -> int:
        """FIPS 204 Algorithm 39: MakeHint."""
        r1 = cls.highbits(r)
        v1 = cls.highbits((r + z) % Q)
        return 1 if r1 != v1 else 0

    @classmethod
    def use_hint(cls, h: int, r: int) -> int:
        """FIPS 204 Algorithm 40: UseHint."""
        r1, r0 = cls.decompose_exact(r)
        if h == 1:
            if r0 > 0:
                return (r1 + 1) % DECOMPOSE_M
            return (r1 - 1) % DECOMPOSE_M
        return r1

    @staticmethod
    def mont_reduce(a: int) -> int:
        """Exact signed Montgomery reduction modulo q=8380417 with R=2^32."""
        u = (a * QINV_U32) & 0xFFFFFFFF
        t = u - MONT_R if u >= 0x80000000 else u
        diff = a - t * Q
        if diff % MONT_R != 0:
            raise RuntimeError(f"Montgomery reduction divisibility failure for a={a}")
        return diff // MONT_R

    @classmethod
    def fqmul(cls, a: int, b: int) -> int:
        return cls.mont_reduce(a * b)

    @staticmethod
    def reduce32(a: int) -> int:
        """Signed shift-based reduction modulo q=8380417 mapping into [-6291200, 6291199]."""
        t = (a + REDUCE32_BIAS) >> 23
        return a - t * Q

    @staticmethod
    def caddq(a: int) -> int:
        """Conditional add q for a in [-q, q-1]."""
        return a + Q if a < 0 else a

    @staticmethod
    def ntt(w: list[int]) -> list[int]:
        """FIPS 204 Algorithm 41: forward NTT modulo q."""
        a = [x % Q for x in w]
        m = 0
        length = 128
        while length >= 1:
            start = 0
            while start < N:
                m += 1
                zeta = ZETAS_STD[m]
                for j in range(start, start + length):
                    t = (zeta * a[j + length]) % Q
                    a[j + length] = (a[j] - t) % Q
                    a[j] = (a[j] + t) % Q
                start += 2 * length
            length //= 2
        return a

    @staticmethod
    def inv_ntt(w_hat: list[int]) -> list[int]:
        """FIPS 204 Algorithm 42: inverse NTT modulo q."""
        a = [x % Q for x in w_hat]
        m = 256
        length = 1
        while length < N:
            start = 0
            while start < N:
                m -= 1
                zeta = (-ZETAS_STD[m]) % Q
                for j in range(start, start + length):
                    t = a[j]
                    a[j] = (t + a[j + length]) % Q
                    a[j + length] = (zeta * (t - a[j + length])) % Q
                start += 2 * length
            length *= 2
        return [(x * F_INVNTT_STD) % Q for x in a]

    @classmethod
    def ntt_mont(cls, f: list[int]) -> list[int]:
        """Signed Montgomery-twiddle forward NTT matching verified C99 standard-domain NTT."""
        a = list(f)
        m = 0
        length = 128
        while length >= 1:
            start = 0
            while start < N:
                m += 1
                zeta = ZETAS_MONT[m]
                for j in range(start, start + length):
                    t = cls.fqmul(zeta, a[j + length])
                    a[j + length] = a[j] - t
                    a[j] = a[j] + t
                start += 2 * length
            length //= 2
        return [cls.reduce32(x) for x in a]

    @classmethod
    def inv_ntt_mont(cls, f_hat: list[int]) -> list[int]:
        """Signed Montgomery-twiddle InvNTT (standard domain via F_INVNTT_MONT=16382)."""
        a = list(f_hat)
        m = 256
        length = 1
        while length < N:
            start = 0
            while start < N:
                m -= 1
                zeta = -ZETAS_MONT[m]
                for j in range(start, start + length):
                    t = a[j]
                    a[j] = cls.reduce32(t + a[j + length])
                    a[j + length] = cls.fqmul(zeta, t - a[j + length])
                start += 2 * length
            length *= 2
        return [cls.fqmul(x, F_INVNTT_MONT) for x in a]

    @staticmethod
    def multiply_ntts(a: list[int], b: list[int]) -> list[int]:
        """FIPS 204 Algorithm 45: MultiplyNTT."""
        return [(x * y) % Q for x, y in zip(a, b, strict=True)]

    @classmethod
    def multiply_ntts_mont(cls, a: list[int], b: list[int]) -> list[int]:
        """Montgomery pointwise multiplication normalized back to standard domain via MONT_R2_MOD_Q."""
        return [cls.fqmul(cls.fqmul(x, y), MONT_R2_MOD_Q) for x, y in zip(a, b, strict=True)]

    @staticmethod
    def poly_add(a: list[int], b: list[int]) -> list[int]:
        return [(x + y) % Q for x, y in zip(a, b, strict=True)]

    @staticmethod
    def poly_sub(a: list[int], b: list[int]) -> list[int]:
        return [(x - y) % Q for x, y in zip(a, b, strict=True)]

    @staticmethod
    def inf_norm_poly(p: list[int]) -> int:
        return max(abs(to_centered(x)) for x in p)

    @classmethod
    def inf_norm_vec(cls, v: list[list[int]]) -> int:
        return max(cls.inf_norm_poly(p) for p in v)

    @staticmethod
    def bytes_to_bits(b: bytes) -> list[int]:
        return [(byte >> j) & 1 for byte in b for j in range(8)]

    @staticmethod
    def bits_to_bytes(bits: list[int]) -> bytes:
        out = bytearray(len(bits) // 8)
        for i, bit in enumerate(bits):
            out[i // 8] |= bit << (i % 8)
        return bytes(out)

    @classmethod
    def simple_bit_pack(cls, w: list[int], b: int) -> bytes:
        """FIPS 204 Algorithm 16: SimpleBitPack."""
        bitlen = b.bit_length()
        bits: list[int] = []
        for c in w:
            v = c
            for _ in range(bitlen):
                bits.append(v & 1)
                v >>= 1
        return cls.bits_to_bytes(bits)

    @classmethod
    def bit_pack(cls, w: list[int], a: int, b: int) -> bytes:
        """FIPS 204 Algorithm 17: BitPack."""
        bitlen = (a + b).bit_length()
        bits: list[int] = []
        for c in w:
            v = b - c
            for _ in range(bitlen):
                bits.append(v & 1)
                v >>= 1
        return cls.bits_to_bytes(bits)

    @classmethod
    def simple_bit_unpack(cls, v: bytes, b: int) -> list[int]:
        """FIPS 204 Algorithm 18: SimpleBitUnpack."""
        bitlen = b.bit_length()
        bits = cls.bytes_to_bits(v)
        out: list[int] = []
        for i in range(N):
            val = 0
            for j in range(bitlen):
                val |= bits[i * bitlen + j] << j
            out.append(val)
        return out

    @classmethod
    def bit_unpack(cls, v: bytes, a: int, b: int) -> list[int]:
        """FIPS 204 Algorithm 19: BitUnpack."""
        bitlen = (a + b).bit_length()
        bits = cls.bytes_to_bits(v)
        out: list[int] = []
        for i in range(N):
            val = 0
            for j in range(bitlen):
                val |= bits[i * bitlen + j] << j
            out.append(b - val)
        return out

    @classmethod
    def polyeta_unpack_strict(cls, v: bytes) -> list[int] | None:
        """Strict eta=2 unpacking rejecting any 3-bit code > 2*eta = 4."""
        if len(v) != POLYETA_PACKEDBYTES:
            return None
        bits = cls.bytes_to_bits(v)
        out: list[int] = []
        for i in range(N):
            val = bits[3 * i] | (bits[3 * i + 1] << 1) | (bits[3 * i + 2] << 2)
            if val > 2 * ETA:
                return None
            out.append((ETA - val) % Q)
        return out

    @staticmethod
    def hint_bit_pack(h: list[list[int]]) -> bytes:
        """FIPS 204 Algorithm 20: HintBitPack."""
        y = bytearray(HINT_BYTES)
        idx = 0
        for i in range(K):
            for j in range(N):
                if h[i][j] != 0:
                    y[idx] = j
                    idx += 1
            y[OMEGA + i] = idx
        return bytes(y)

    @staticmethod
    def hint_bit_unpack(y: bytes) -> list[list[int]] | None:
        """FIPS 204 Algorithm 21: HintBitUnpack (strict canonical check)."""
        if len(y) != HINT_BYTES:
            return None
        h = [[0] * N for _ in range(K)]
        idx = 0
        for i in range(K):
            if y[OMEGA + i] < idx or y[OMEGA + i] > OMEGA:
                return None
            first = idx
            while idx < y[OMEGA + i]:
                if idx > first and y[idx - 1] >= y[idx]:
                    return None
                h[i][y[idx]] = 1
                idx += 1
        for i in range(idx, OMEGA):
            if y[i] != 0:
                return None
        return h

    @classmethod
    def rej_ntt_poly(cls, rho: bytes, s: int, r: int) -> list[int]:
        """FIPS 204 Algorithm 30: RejNTTPoly."""
        stream = cls.shake128(rho + bytes([s, r]), 168 * 8)
        a: list[int] = []
        pos = 0
        while len(a) < N:
            b0, b1, b2 = stream[pos], stream[pos + 1], stream[pos + 2]
            pos += 3
            val = b0 | (b1 << 8) | ((b2 & 0x7F) << 16)
            if val < Q:
                a.append(val)
        return a

    @classmethod
    def rej_bounded_poly(cls, rho_prime: bytes, nonce: int) -> list[int]:
        """FIPS 204 Algorithm 31: RejBoundedPoly (eta = 2)."""
        stream = cls.shake256(rho_prime + nonce.to_bytes(2, "little"), 136 * 4)
        a: list[int] = []
        pos = 0
        while len(a) < N:
            byte = stream[pos]
            pos += 1
            z0 = byte & 0x0F
            z1 = byte >> 4
            if z0 < 15:
                a.append((ETA - (z0 % 5)) % Q)
            if z1 < 15 and len(a) < N:
                a.append((ETA - (z1 % 5)) % Q)
        return a

    @classmethod
    def expand_a(cls, rho: bytes) -> list[list[list[int]]]:
        """FIPS 204 Algorithm 32: ExpandA."""
        return [[cls.rej_ntt_poly(rho, j, i) for j in range(L)] for i in range(K)]

    @classmethod
    def expand_s(cls, rho_prime: bytes) -> tuple[list[list[int]], list[list[int]]]:
        """FIPS 204 Algorithm 33: ExpandS."""
        s1 = [cls.rej_bounded_poly(rho_prime, r) for r in range(L)]
        s2 = [cls.rej_bounded_poly(rho_prime, L + r) for r in range(K)]
        return s1, s2

    @classmethod
    def expand_mask(cls, rho_prime: bytes, mu: int) -> list[list[int]]:
        """FIPS 204 Algorithm 34: ExpandMask."""
        y: list[list[int]] = []
        for r in range(L):
            v = cls.shake256(rho_prime + (mu + r).to_bytes(2, "little"), POLYZ_PACKEDBYTES)
            y.append([x % Q for x in cls.bit_unpack(v, GAMMA1 - 1, GAMMA1)])
        return y

    @classmethod
    def sample_in_ball(cls, rho: bytes) -> list[int]:
        """FIPS 204 Algorithm 29: SampleInBall."""
        stream = cls.shake256(rho, 136 * 4)
        c = [0] * N
        h_bits = cls.bytes_to_bits(stream[:8])
        pos = 8
        for i in range(N - TAU, N):
            while True:
                j = stream[pos]
                pos += 1
                if j <= i:
                    break
            c[i] = c[j]
            c[j] = (1 - 2 * h_bits[i + TAU - N]) % Q
        return c

    @classmethod
    def pk_encode(cls, rho: bytes, t1: list[list[int]]) -> bytes:
        """FIPS 204 Algorithm 22: pkEncode."""
        return rho + b"".join(cls.simple_bit_pack(p, (1 << 10) - 1) for p in t1)

    @classmethod
    def pk_decode(cls, pk: bytes) -> tuple[bytes, list[list[int]]]:
        """FIPS 204 Algorithm 23: pkDecode."""
        if len(pk) != PK_BYTES:
            raise ValueError(f"Invalid pk length: {len(pk)}")
        rho = pk[:SEED_BYTES]
        t1 = [
            cls.simple_bit_unpack(
                pk[SEED_BYTES + POLYT1_PACKEDBYTES * i : SEED_BYTES + POLYT1_PACKEDBYTES * (i + 1)],
                (1 << 10) - 1,
            )
            for i in range(K)
        ]
        return rho, t1

    @classmethod
    def sk_encode(
        cls,
        rho: bytes,
        k_key: bytes,
        tr: bytes,
        s1: list[list[int]],
        s2: list[list[int]],
        t0: list[list[int]],
    ) -> bytes:
        """FIPS 204 Algorithm 24: skEncode."""
        s1_c = [[to_centered(x) for x in p] for p in s1]
        s2_c = [[to_centered(x) for x in p] for p in s2]
        return (
            rho
            + k_key
            + tr
            + b"".join(cls.bit_pack(p, ETA, ETA) for p in s1_c)
            + b"".join(cls.bit_pack(p, ETA, ETA) for p in s2_c)
            + b"".join(cls.bit_pack(p, (1 << (D - 1)) - 1, 1 << (D - 1)) for p in t0)
        )

    @classmethod
    def sk_decode(
        cls, sk: bytes
    ) -> tuple[bytes, bytes, bytes, list[list[int]], list[list[int]], list[list[int]]] | None:
        """FIPS 204 Algorithm 25: skDecode (with strict eta=2 range check)."""
        if len(sk) != SK_BYTES:
            return None
        rho = sk[0:32]
        k_key = sk[32:64]
        tr = sk[64:128]
        off = 128
        s1: list[list[int]] = []
        for _ in range(L):
            poly = cls.polyeta_unpack_strict(sk[off : off + POLYETA_PACKEDBYTES])
            if poly is None:
                return None
            s1.append(poly)
            off += POLYETA_PACKEDBYTES
        s2: list[list[int]] = []
        for _ in range(K):
            poly = cls.polyeta_unpack_strict(sk[off : off + POLYETA_PACKEDBYTES])
            if poly is None:
                return None
            s2.append(poly)
            off += POLYETA_PACKEDBYTES
        t0: list[list[int]] = []
        for _ in range(K):
            t0.append(
                [x % Q for x in cls.bit_unpack(sk[off : off + POLYT0_PACKEDBYTES], (1 << (D - 1)) - 1, 1 << (D - 1))]
            )
            off += POLYT0_PACKEDBYTES
        return rho, k_key, tr, s1, s2, t0

    @classmethod
    def sig_encode(cls, c_tilde: bytes, z: list[list[int]], h: list[list[int]]) -> bytes:
        """FIPS 204 Algorithm 26: sigEncode."""
        z_c = [[to_centered(x) for x in p] for p in z]
        return c_tilde + b"".join(cls.bit_pack(p, GAMMA1 - 1, GAMMA1) for p in z_c) + cls.hint_bit_pack(h)

    @classmethod
    def sig_decode(cls, sig: bytes) -> tuple[bytes, list[list[int]], list[list[int]]] | None:
        """FIPS 204 Algorithm 27: sigDecode."""
        if len(sig) != SIG_BYTES:
            return None
        c_tilde = sig[:CTILDE_BYTES]
        off = CTILDE_BYTES
        z: list[list[int]] = []
        for _ in range(L):
            z.append(cls.bit_unpack(sig[off : off + POLYZ_PACKEDBYTES], GAMMA1 - 1, GAMMA1))
            off += POLYZ_PACKEDBYTES
        h = cls.hint_bit_unpack(sig[off:])
        if h is None:
            return None
        return c_tilde, z, h

    @classmethod
    def w1_encode(cls, w1: list[list[int]]) -> bytes:
        """FIPS 204 Algorithm 28: w1Encode."""
        return b"".join(cls.simple_bit_pack(p, DECOMPOSE_M - 1) for p in w1)

    @classmethod
    def compute_mu(cls, tr: bytes, msg: bytes, ctx: bytes = b"", *, internal: bool = False) -> bytes:
        """Compute mu = H(tr || M', 64) for internal or pure external ML-DSA."""
        if internal:
            m_prime = msg
        else:
            if len(ctx) > MAX_CTX_LEN:
                raise ValueError(f"Context length {len(ctx)} > {MAX_CTX_LEN}")
            m_prime = bytes([0, len(ctx)]) + ctx + msg
        return cls.shake256(tr + m_prime, CRH_BYTES)

    @classmethod
    def keygen_internal(cls, xi: bytes) -> tuple[bytes, bytes]:
        """FIPS 204 Algorithm 6: ML-DSA.KeyGen_internal."""
        if len(xi) != SEED_BYTES:
            raise ValueError(f"Invalid seed length: {len(xi)}")
        expanded = cls.shake256(xi + bytes([K, L]), 128)
        rho, rho_prime, k_key = expanded[:32], expanded[32:96], expanded[96:128]
        a_hat = cls.expand_a(rho)
        s1, s2 = cls.expand_s(rho_prime)
        s1_hat = [cls.ntt(p) for p in s1]
        t: list[list[int]] = []
        for i in range(K):
            acc = [0] * N
            for j in range(L):
                acc = cls.poly_add(acc, cls.multiply_ntts(a_hat[i][j], s1_hat[j]))
            t.append(cls.poly_add(cls.inv_ntt(acc), s2[i]))
        t1 = [[cls.power2round_exact(c)[0] for c in p] for p in t]
        t0 = [[cls.power2round_exact(c)[1] for c in p] for p in t]
        pk = cls.pk_encode(rho, t1)
        tr = cls.shake256(pk, TR_BYTES)
        sk = cls.sk_encode(rho, k_key, tr, s1, s2, t0)
        return pk, sk

    @classmethod
    def sign_internal_mu(cls, sk: bytes, mu: bytes, rnd: bytes) -> tuple[bytes, int, int]:
        """FIPS 204 Algorithm 7 core (precomputed 64-byte mu): returns (sig, rejections, kappa)."""
        if len(mu) != CRH_BYTES or len(rnd) != RNDBYTES:
            raise ValueError("Invalid mu or rnd length")
        decoded = cls.sk_decode(sk)
        if decoded is None:
            raise ValueError("Malformed secret key")
        rho, k_key, _tr, s1, s2, t0 = decoded
        s1_hat = [cls.ntt(p) for p in s1]
        s2_hat = [cls.ntt(p) for p in s2]
        t0_hat = [cls.ntt(p) for p in t0]
        a_hat = cls.expand_a(rho)
        rho_pp = cls.shake256(k_key + rnd + mu, CRH_BYTES)
        kappa = 0
        for attempt in range(SIGN_MAX_ATTEMPTS):
            y = cls.expand_mask(rho_pp, kappa)
            y_hat = [cls.ntt(p) for p in y]
            w: list[list[int]] = []
            for i in range(K):
                acc = [0] * N
                for j in range(L):
                    acc = cls.poly_add(acc, cls.multiply_ntts(a_hat[i][j], y_hat[j]))
                w.append(cls.inv_ntt(acc))
            w1 = [[cls.highbits(c) for c in p] for p in w]
            c_tilde = cls.shake256(mu + cls.w1_encode(w1), CTILDE_BYTES)
            c = cls.sample_in_ball(c_tilde)
            c_hat = cls.ntt(c)
            cs1 = [cls.inv_ntt(cls.multiply_ntts(c_hat, s1_hat[j])) for j in range(L)]
            cs2 = [cls.inv_ntt(cls.multiply_ntts(c_hat, s2_hat[i])) for i in range(K)]
            z = [cls.poly_add(y[j], cs1[j]) for j in range(L)]
            r0 = [[cls.lowbits((w[i][idx] - cs2[i][idx]) % Q) for idx in range(N)] for i in range(K)]
            if cls.inf_norm_vec(z) >= GAMMA1 - BETA or cls.inf_norm_vec(r0) >= GAMMA2 - BETA:
                kappa += L
                continue
            ct0 = [cls.inv_ntt(cls.multiply_ntts(c_hat, t0_hat[i])) for i in range(K)]
            h = [
                [cls.make_hint((-ct0[i][idx]) % Q, (w[i][idx] - cs2[i][idx] + ct0[i][idx]) % Q) for idx in range(N)]
                for i in range(K)
            ]
            ones = sum(sum(p) for p in h)
            if cls.inf_norm_vec(ct0) >= GAMMA2 or ones > OMEGA:
                kappa += L
                continue
            return cls.sig_encode(c_tilde, z, h), attempt, kappa
        raise RuntimeError(f"ML-DSA-87 signing exceeded {SIGN_MAX_ATTEMPTS} attempts")

    @classmethod
    def sign_internal(cls, sk: bytes, msg: bytes, rnd: bytes) -> tuple[bytes, int, int]:
        """FIPS 204 Algorithm 7: ML-DSA.Sign_internal (raw message M')."""
        tr = sk[64:128]
        mu = cls.compute_mu(tr, msg, internal=True)
        return cls.sign_internal_mu(sk, mu, rnd)

    @classmethod
    def sign_pure(cls, sk: bytes, msg: bytes, ctx: bytes, rnd: bytes) -> tuple[bytes, int, int]:
        """FIPS 204 Algorithm 2: pure ML-DSA.Sign with explicit rnd and context."""
        tr = sk[64:128]
        mu = cls.compute_mu(tr, msg, ctx=ctx, internal=False)
        return cls.sign_internal_mu(sk, mu, rnd)

    @classmethod
    def verify_internal_mu(cls, pk: bytes, mu: bytes, sig: bytes) -> tuple[bool, str]:
        """FIPS 204 Algorithm 8 core (precomputed 64-byte mu)."""
        if len(pk) != PK_BYTES or len(mu) != CRH_BYTES:
            return False, "invalid_len"
        decoded = cls.sig_decode(sig)
        if decoded is None:
            return False, "sig_decode_or_hint_fail"
        c_tilde, z, h = decoded
        if max(max(abs(c) for c in p) for p in z) >= GAMMA1 - BETA:
            return False, "z_norm_fail"
        rho, t1 = cls.pk_decode(pk)
        a_hat = cls.expand_a(rho)
        c = cls.sample_in_ball(c_tilde)
        c_hat = cls.ntt(c)
        z_hat = [cls.ntt([x % Q for x in p]) for p in z]
        t1_2d_hat = [cls.ntt([(x << D) % Q for x in p]) for p in t1]
        w_approx: list[list[int]] = []
        for i in range(K):
            acc = [0] * N
            for j in range(L):
                acc = cls.poly_add(acc, cls.multiply_ntts(a_hat[i][j], z_hat[j]))
            ct1 = cls.multiply_ntts(c_hat, t1_2d_hat[i])
            w_approx.append(cls.inv_ntt(cls.poly_sub(acc, ct1)))
        w1_prime = [[cls.use_hint(h[i][idx], w_approx[i][idx]) for idx in range(N)] for i in range(K)]
        c_tilde_prime = cls.shake256(mu + cls.w1_encode(w1_prime), CTILDE_BYTES)
        if c_tilde_prime != c_tilde:
            return False, "c_tilde_mismatch"
        return True, "ok"

    @classmethod
    def verify_internal(cls, pk: bytes, msg: bytes, sig: bytes) -> tuple[bool, str]:
        """FIPS 204 Algorithm 8: ML-DSA.Verify_internal (raw message M')."""
        if len(pk) != PK_BYTES:
            return False, "invalid_pk_len"
        tr = cls.shake256(pk, TR_BYTES)
        mu = cls.compute_mu(tr, msg, internal=True)
        return cls.verify_internal_mu(pk, mu, sig)

    @classmethod
    def verify_pure(cls, pk: bytes, msg: bytes, ctx: bytes, sig: bytes) -> tuple[bool, str]:
        """FIPS 204 Algorithm 3: pure ML-DSA.Verify."""
        if len(pk) != PK_BYTES or len(ctx) > MAX_CTX_LEN:
            return False, "invalid_pk_or_ctx_len"
        tr = cls.shake256(pk, TR_BYTES)
        mu = cls.compute_mu(tr, msg, ctx=ctx, internal=False)
        return cls.verify_internal_mu(pk, mu, sig)


# ---------------------------------------------------------------------------
# Manifest, Exhaustive Arithmetic, and 4-Way Constant Sync Audits
# ---------------------------------------------------------------------------


def verify_acvp_manifest(case_dir: pathlib.Path) -> dict[str, Any]:
    manifest_path = case_dir / "reference" / "NIST_FIPS204_ACVP_MANIFEST.json"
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

    galois_ref = manifest.get("galois_cryptol_reference")
    if not isinstance(galois_ref, dict) or not galois_ref:
        raise RuntimeError("Missing or empty galois_cryptol_reference section in ACVP manifest")
    if galois_ref.get("upstream_commit") != EXPECTED_GALOIS_COMMIT:
        raise RuntimeError(f"Unexpected Galois commit: {galois_ref.get('upstream_commit')}")
    if galois_ref.get("license") != "BSD-3-Clause":
        raise RuntimeError(f"Unexpected Galois license: {galois_ref.get('license')}")
    g_files: dict[str, Any] = galois_ref.get("files", {})
    if len(g_files) != EXPECTED_GALOIS_FILES:
        raise RuntimeError(f"Expected {EXPECTED_GALOIS_FILES} Galois files, found {len(g_files)}")
    galois_verified = 0
    for rel, meta in g_files.items():
        target = case_dir / rel
        if not target.is_file():
            raise RuntimeError(f"Missing Galois Cryptol reference file: {target}")
        actual_sha = sha256_file(target)
        actual_bytes = target.stat().st_size
        if actual_sha != meta["sha256"] or actual_bytes != meta["bytes"]:
            raise RuntimeError(f"Galois file mismatch for {rel}")
        galois_verified += 1

    cry_path = case_dir / "reference" / "galois_mldsa_cryptol" / "ML_DSA_87.cry"
    if not cry_path.is_file():
        raise RuntimeError(f"Missing Galois Cryptol parameter file: {cry_path}")
    cry_text = re.sub(r"/\*.*?\*/", "", cry_path.read_text(encoding="utf-8"), flags=re.DOTALL)
    cry_text = re.sub(r"//[^\n]*", "", cry_text)
    expected_cry_params = {
        "q": str(Q),
        "τ": str(TAU),
        "λ": "256",
        "γ1": "2 ^^ 19",
        "γ2": "(q - 1) / 32",
        "k": str(K),
        "ell": str(L),
        "η": str(ETA),
        "ω": str(OMEGA),
    }
    for pname, pval in expected_cry_params.items():
        pat = rf"\btype\s+{re.escape(pname)}\s*=\s*{re.escape(pval)}\b"
        if not re.search(pat, cry_text):
            raise RuntimeError(f"Galois ML_DSA_87.cry missing expected parameter binding: type {pname} = {pval}")

    kg = manifest.get("keyGen", [])
    sg_det = manifest.get("sigGen_det", [])
    sg_hedged = manifest.get("sigGen_hedged", [])
    sg_extmu = manifest.get("sigGen_external_mu", [])
    sv_valid = manifest.get("sigVer_valid", [])
    sv_invalid = manifest.get("sigVer_invalid", [])

    total = len(kg) + len(sg_det) + len(sg_hedged) + len(sg_extmu) + len(sv_valid) + len(sv_invalid)
    if total != EXPECTED_MANIFEST_VECTORS or manifest.get("vectors_count") != total:
        raise RuntimeError(f"Expected {EXPECTED_MANIFEST_VECTORS} ACVP vectors, found {total}")

    return {
        "upstream_repo": manifest["upstream_repo"],
        "upstream_commit": manifest["upstream_commit"],
        "parameter_set": manifest["parameter_set"],
        "source_files_pinned": len(source_files),
        "linked_sha3_kdf_files_verified": linked_verified,
        "galois_cryptol_files_verified": galois_verified,
        "vectors_total": total,
        "breakdown": {
            "keyGen": len(kg),
            "sigGen_det": len(sg_det),
            "sigGen_hedged": len(sg_hedged),
            "sigGen_external_mu": len(sg_extmu),
            "sigVer_valid": len(sv_valid),
            "sigVer_invalid": len(sv_invalid),
        },
        "_manifest": manifest,
    }


def eval_fips204_against_manifest(manifest: dict[str, Any]) -> dict[str, Any]:
    ev = Fips204MlDsa87

    # 1. keyGen (4 vectors)
    kg_passed = 0
    for vec in manifest["keyGen"]:
        xi = bytes.fromhex(vec["xi"])
        pk, sk = ev.keygen_internal(xi)
        if pk.hex() != vec["pk"] or sk.hex() != vec["sk"]:
            raise RuntimeError(f"FIPS 204 evaluator keyGen mismatch on {vec['id']}")
        if len(pk) != PK_BYTES or len(sk) != SK_BYTES:
            raise RuntimeError(f"FIPS 204 evaluator keyGen size mismatch on {vec['id']}")
        kg_passed += 1

    # Helper for sigGen groups
    def check_siggen_group(vecs: list[dict[str, Any]], label: str) -> tuple[int, int]:
        passed = 0
        max_kappa = 0
        for vec in vecs:
            sk = bytes.fromhex(vec["sk"])
            rnd = bytes(RNDBYTES) if vec["deterministic"] else bytes.fromhex(vec["rnd"])
            if vec["externalMu"]:
                mu = bytes.fromhex(vec["mu"])
                sig, rej, kappa = ev.sign_internal_mu(sk, mu, rnd)
            elif vec["signatureInterface"] == "internal":
                msg = bytes.fromhex(vec["message"])
                sig, rej, kappa = ev.sign_internal(sk, msg, rnd)
            else:
                msg = bytes.fromhex(vec["message"])
                ctx = bytes.fromhex(vec["context"])
                sig, rej, kappa = ev.sign_pure(sk, msg, ctx, rnd)
            if sig.hex() != vec["signature"]:
                raise RuntimeError(f"FIPS 204 evaluator {label} mismatch on {vec['id']}")
            if "rejections" in vec and rej != vec["rejections"]:
                raise RuntimeError(f"Rejection count mismatch on {vec['id']}: got {rej}, expected {vec['rejections']}")
            if "kappa" in vec and kappa != vec["kappa"]:
                raise RuntimeError(f"Kappa mismatch on {vec['id']}: got {kappa}, expected {vec['kappa']}")
            max_kappa = max(max_kappa, kappa)
            passed += 1
        return passed, max_kappa

    sg_det_passed, max_kappa_det = check_siggen_group(manifest["sigGen_det"], "sigGen_det")
    if max_kappa_det <= 0:
        raise RuntimeError("sigGen_det must include at least one multi-rejection vector with kappa > 0")
    sg_hedged_passed, max_kappa_hedged = check_siggen_group(manifest["sigGen_hedged"], "sigGen_hedged")
    sg_extmu_passed, max_kappa_extmu = check_siggen_group(manifest["sigGen_external_mu"], "sigGen_external_mu")

    # Helper for sigVer groups
    def check_sigver_group(vecs: list[dict[str, Any]], expected_ok: bool, label: str) -> tuple[int, dict[str, int]]:
        passed = 0
        reasons: dict[str, int] = {}
        for vec in vecs:
            pk = bytes.fromhex(vec["pk"])
            sig = bytes.fromhex(vec["signature"])
            if vec["externalMu"]:
                mu = bytes.fromhex(vec["mu"])
                ok, reason = ev.verify_internal_mu(pk, mu, sig)
            elif vec["signatureInterface"] == "internal":
                msg = bytes.fromhex(vec["message"])
                ok, reason = ev.verify_internal(pk, msg, sig)
            else:
                msg = bytes.fromhex(vec["message"])
                ctx = bytes.fromhex(vec["context"])
                ok, reason = ev.verify_pure(pk, msg, ctx, sig)
            if ok is not expected_ok or vec["testPassed"] is not expected_ok:
                raise RuntimeError(f"FIPS 204 evaluator {label} mismatch on {vec['id']}: got {ok} ({reason})")
            reasons[reason] = reasons.get(reason, 0) + 1
            passed += 1
        return passed, reasons

    sv_valid_passed, _ = check_sigver_group(manifest["sigVer_valid"], True, "sigVer_valid")
    sv_invalid_passed, sv_invalid_reasons = check_sigver_group(manifest["sigVer_invalid"], False, "sigVer_invalid")

    # Round-trip sign/verify + strict rejection checks (tampered msg, ctx, z-norm, hint, eta2)
    kg0 = manifest["keyGen"][0]
    pk0 = bytes.fromhex(kg0["pk"])
    sk0 = bytes.fromhex(kg0["sk"])
    msg0 = b"FIPS 204 ML-DSA-87 round-trip test message"
    ctx0 = b"cnsa2-context"
    sig_det, _rej0, _kap0 = ev.sign_pure(sk0, msg0, ctx0, bytes(RNDBYTES))
    ok_rt, _ = ev.verify_pure(pk0, msg0, ctx0, sig_det)
    if not ok_rt:
        raise RuntimeError("ML-DSA-87 pure round-trip verification failed")

    # Wrong context must reject
    ok_ctx, _ = ev.verify_pure(pk0, msg0, b"wrong-context", sig_det)
    if ok_ctx:
        raise RuntimeError("ML-DSA-87 accepted wrong context")

    # Oversized z coefficient (|z_i| == GAMMA1 - BETA) must reject with z_norm_fail
    z_bad_sig = bytearray(sig_det)
    # Write 20-bit encoded value = BETA (which decodes to GAMMA1 - BETA) into z[0][0]
    z_bad_sig[CTILDE_BYTES] = BETA & 0xFF
    z_bad_sig[CTILDE_BYTES + 1] = (BETA >> 8) & 0xFF
    z_bad_sig[CTILDE_BYTES + 2] = (z_bad_sig[CTILDE_BYTES + 2] & 0xF0) | ((BETA >> 16) & 0x0F)
    ok_znorm, reason_znorm = ev.verify_pure(pk0, msg0, ctx0, bytes(z_bad_sig))
    if ok_znorm or reason_znorm != "z_norm_fail":
        raise RuntimeError(f"ML-DSA-87 failed to reject |z| == GAMMA1 - BETA: ok={ok_znorm}, reason={reason_znorm}")

    # Strict hint_bit_unpack negative checks: overflow (> OMEGA), decreasing offset, non-strict index, nonzero padding
    h_overflow = bytes([0] * OMEGA + [OMEGA + 1] * K)
    h_decr = bytes([0] * OMEGA + [2, 1, 2, 2, 2, 2, 2, 2])
    h_nonstrict = bytes([5, 5] + [0] * (OMEGA - 2) + [2] * K)
    h_pad = bytes([0] * (OMEGA - 1) + [1] + [0] * K)
    for name, bad_h in (
        ("overflow", h_overflow),
        ("decreasing_offset", h_decr),
        ("non_strict_index", h_nonstrict),
        ("nonzero_padding", h_pad),
    ):
        if ev.hint_bit_unpack(bad_h) is not None:
            raise RuntimeError(f"hint_bit_unpack accepted malformed hint: {name}")

    # Strict eta=2 decode negative check (3-bit code 5 > 2*eta = 4)
    bad_eta_bytes = bytes([0x05]) + bytes(POLYETA_PACKEDBYTES - 1)
    if ev.polyeta_unpack_strict(bad_eta_bytes) is not None:
        raise RuntimeError("polyeta_unpack_strict accepted invalid 3-bit code 5 (> 4)")

    # Montgomery NTT / InvNTT / MultiplyNTT parity against exact FIPS 204 Algorithms 41-42
    f = [(1234567 * i + 890123) % Q for i in range(N)]
    g = [(7654321 * i + 456789) % Q for i in range(N)]
    f_hat_std = ev.ntt(f)
    f_hat_mont_raw = ev.ntt_mont(f)
    if [x % Q for x in f_hat_mont_raw] != f_hat_std:
        raise RuntimeError("Montgomery NTT diverged from exact FIPS 204 Algorithm 41")
    f_back_mont = [x % Q for x in ev.inv_ntt_mont(f_hat_mont_raw)]
    if f_back_mont != f:
        raise RuntimeError("Montgomery InvNTT(NTT(f)) != f (mod q)")
    g_hat_mont_raw = ev.ntt_mont(g)
    prod_std = ev.multiply_ntts(f_hat_std, ev.ntt(g))
    prod_mont = [x % Q for x in ev.multiply_ntts_mont(f_hat_mont_raw, g_hat_mont_raw)]
    if prod_std != prod_mont:
        raise RuntimeError("Montgomery MultiplyNTT diverged from exact FIPS 204 Algorithm 45")

    return {
        "keyGen_passed": kg_passed,
        "sigGen_det_passed": sg_det_passed,
        "sigGen_hedged_passed": sg_hedged_passed,
        "sigGen_external_mu_passed": sg_extmu_passed,
        "sigVer_valid_passed": sv_valid_passed,
        "sigVer_invalid_passed": sv_invalid_passed,
        "total_vectors_passed": (
            kg_passed + sg_det_passed + sg_hedged_passed + sg_extmu_passed + sv_valid_passed + sv_invalid_passed
        ),
        "max_kappa_sigGen_det": max_kappa_det,
        "max_kappa_sigGen_hedged": max_kappa_hedged,
        "max_kappa_sigGen_external_mu": max_kappa_extmu,
        "sigVer_invalid_reasons": sv_invalid_reasons,
        "roundtrip_and_strict_reject_verified": True,
        "montgomery_ntt_parity_verified": True,
    }


def verify_arith_bounds() -> dict[str, Any]:
    ev = Fips204MlDsa87

    # 1. Exhaustive 8,380,417-point parity for CT Power2Round and division-free CT Decompose
    two_d = 1 << D
    for a in range(Q):
        # Exact Power2Round
        r0 = a & (two_d - 1)
        if r0 > POWER2ROUND_HALF:
            r0 -= two_d
        r1 = (a - r0) >> D
        # CT Power2Round
        a1 = (a + POWER2ROUND_HALF - 1) >> D
        a0 = a - (a1 << D)
        if a1 != r1 or a0 != r0:
            raise RuntimeError(f"Power2Round CT mismatch at a={a}: exact=({r1},{r0}), ct=({a1},{a0})")

        # Exact Decompose
        d0 = a % DECOMPOSE_ALPHA
        if d0 > GAMMA2:
            d0 -= DECOMPOSE_ALPHA
        if a - d0 == Q - 1:
            d1 = 0
            d0 -= 1
        else:
            d1 = (a - d0) // DECOMPOSE_ALPHA
        # Division-free CT Decompose
        b1 = (a + 127) >> 7
        b1 = (b1 * DECOMPOSE_MUL + (1 << 21)) >> 22
        b1 &= 15
        b0 = a - b1 * DECOMPOSE_ALPHA
        if b0 > HALF_Q:
            b0 -= Q
        if b1 != d1 or b0 != d0:
            raise RuntimeError(f"Decompose CT mismatch at a={a}: exact=({d1},{d0}), ct=({b1},{b0})")

    # 2. Boundary & dense-sampled verification of reduce32 across int32_t range
    r32_samples = list(range(-2 * Q, 2 * Q + 1, 997)) + [
        -(1 << 31),
        -(1 << 31) + 1,
        -(1 << 30),
        -10 * Q,
        -Q - 1,
        -Q,
        -Q + 1,
        -HALF_Q - 1,
        -HALF_Q,
        -1,
        0,
        1,
        HALF_Q,
        HALF_Q + 1,
        Q - 1,
        Q,
        Q + 1,
        10 * Q,
        (1 << 30),
        (1 << 31) - REDUCE32_BIAS - 1,
    ]
    r32_min, r32_max = Q, -Q
    for a in r32_samples:
        r = ev.reduce32(a)
        if (r - a) % Q != 0 or not (-6291200 <= r <= 6291199):
            raise RuntimeError(f"reduce32 failed at a={a}: r={r}")
        r32_min = min(r32_min, r)
        r32_max = max(r32_max, r)

    # 3. Montgomery constants, mont_reduce boundary checks, and 256-entry ZETAS_MONT parity
    if (Q * QINV_U32) % MONT_R != 1 or QINV_I32 != QINV_U32:
        raise RuntimeError("QINV constant identity failed")
    if (F_INVNTT_STD * N) % Q != 1:
        raise RuntimeError("F_INVNTT_STD != 256^-1 mod q")
    if (F_INVNTT_MONT * MONT_RINV_MOD_Q) % Q != F_INVNTT_STD:
        raise RuntimeError("F_INVNTT_MONT identity failed")
    if (F_INVNTT_R2 * MONT_RINV_MOD_Q) % Q != (F_INVNTT_STD * MONT_R) % Q:
        raise RuntimeError("F_INVNTT_R2 identity failed")
    if pow(ZETA, N, Q) != Q - 1 or pow(ZETA, 2 * N, Q) != 1:
        raise RuntimeError("ZETA=1753 is not a primitive 512th root of unity mod q")

    mont_limit = (1 << 31) * Q - 1
    for a in (
        -mont_limit,
        -mont_limit + 1,
        -Q * Q,
        -HALF_Q * HALF_Q,
        -1,
        0,
        1,
        HALF_Q * HALF_Q,
        Q * Q,
        mont_limit - 1,
        mont_limit,
    ):
        r = ev.mont_reduce(a)
        if (r * MONT_R - a) % Q != 0 or not (-Q < r < Q):
            raise RuntimeError(f"mont_reduce failed at a={a}: r={r}")

    for i in range(N):
        z_mont = ZETAS_MONT[i]
        if not (-HALF_Q <= z_mont <= HALF_Q):
            raise RuntimeError(f"ZETAS_MONT[{i}]={z_mont} out of centered range [{-HALF_Q}, {HALF_Q}]")
        for sample_x in (-HALF_Q, -1, 0, 1, HALF_Q, Q - 1):
            prod = ev.fqmul(z_mont, sample_x)
            if (prod - ZETAS_STD[i] * sample_x) % Q != 0:
                raise RuntimeError(f"fqmul(ZETAS_MONT[{i}], {sample_x}) congruence failed")

    # 4. MakeHint / UseHint identity checks on boundary points
    for r in (
        0,
        1,
        GAMMA2 - 1,
        GAMMA2,
        GAMMA2 + 1,
        DECOMPOSE_ALPHA - 1,
        DECOMPOSE_ALPHA,
        Q - GAMMA2 - 1,
        Q - GAMMA2,
        Q - 1,
    ):
        for z in (-GAMMA2 + 1, -100, -1, 0, 1, 100, GAMMA2 - 1):
            h = ev.make_hint(z % Q, r)
            recovered = ev.use_hint(h, r)
            expected = ev.highbits((r + z) % Q)
            if recovered != expected:
                raise RuntimeError(f"UseHint(MakeHint({z}, {r}), {r})={recovered} != HighBits(r+z)={expected}")

    return {
        "power2round_exhaustive_points": Q,
        "decompose_exhaustive_points": Q,
        "reduce32_samples_verified": len(r32_samples),
        "reduce32_observed_range": [r32_min, r32_max],
        "montgomery_qinv_u32": QINV_U32,
        "montgomery_r_mod_q": MONT_R_MOD_Q,
        "montgomery_r_centered": MONT_R_CENTERED,
        "montgomery_r2_mod_q": MONT_R2_MOD_Q,
        "f_invntt_std": F_INVNTT_STD,
        "f_invntt_mont": F_INVNTT_MONT,
        "f_invntt_r2": F_INVNTT_R2,
        "zetas_count": len(ZETAS_STD),
        "zetas_mont_centered_verified": True,
        "make_use_hint_identities_verified": True,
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


def extract_rocq_scalar(text: str, name: str, env: dict[str, int] | None = None) -> int:
    m = re.search(
        rf"Definition\s+{re.escape(name)}\b[^\n]*?:=\s*(.+?)\.",
        text,
        re.DOTALL,
    )
    if not m:
        raise RuntimeError(f"Could not locate Rocq scalar Definition {name}")
    expr = m.group(1).strip()
    expr = re.sub(r"\b(?:Int64|Int)\.repr\b", "", expr)
    expr = re.sub(r"%(?:nat|Z)\b", "", expr)
    if env:
        for k, v in sorted(env.items(), key=lambda kv: -len(kv[0])):
            expr = re.sub(rf"\b{re.escape(k)}\b", str(v), expr)
    if not re.fullmatch(r"[0-9a-fA-FxX\s+\-*()]+", expr):
        raise RuntimeError(f"Unsupported Rocq scalar expression for {name}: {m.group(1).strip()!r}")
    return int(eval(expr, {"__builtins__": {}}, {}))


def extract_acsl_logic_fn_table(text: str, name: str, count: int) -> list[int]:
    m = re.search(
        rf"logic\s+\S+\s+{re.escape(name)}\s*\(\s*integer\s+([A-Za-z_][A-Za-z0-9_]*)\s*\)\s*=(.*?);",
        text,
        re.DOTALL,
    )
    if not m:
        raise RuntimeError(f"Could not locate ACSL logic function {name}")
    return _eval_acsl_ternary_table(m.group(2), m.group(1), count)


def strip_c_comments(text: str) -> str:
    """Strip C /* ... */ and // comments (excluding ACSL /*@ ... */ if desired via strip_c_code_only)."""
    no_block = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", "", no_block)


def strip_c_non_acsl_comments(text: str) -> str:
    """Strip regular C comments while preserving ACSL /*@ ... */ blocks (and stripping // inside them)."""

    def _repl(match: re.Match[str]) -> str:
        blk = match.group(0)
        if blk.startswith("/*@"):
            return re.sub(r"//[^\n]*", "", blk)
        return ""

    no_non_acsl = re.sub(r"/\*.*?\*/", _repl, text, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", "", no_non_acsl)


def strip_rocq_comments(text: str) -> str:
    """Strip nested Rocq (* ... *) comments while respecting string literals."""
    out: list[str] = []
    i, depth, in_str, n = 0, 0, False, len(text)
    while i < n:
        ch = text[i]
        if depth == 0 and ch == '"':
            if in_str and i + 1 < n and text[i + 1] == '"':
                out.append('""')
                i += 2
                continue
            in_str = not in_str
            out.append(ch)
            i += 1
        elif not in_str and i + 1 < n and ch == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif not in_str and i + 1 < n and ch == "*" and text[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(ch)
            i += 1
    return "".join(out)


def verify_kat_harness_vectors(kat_c_text: str, manifest: dict[str, Any]) -> int:
    """Verify every embedded vector hex blob, byte count, and flag in c/mldsa87_kat_harness.c matches manifest."""
    code = strip_c_comments(kat_c_text)
    chunk_arrays: dict[str, list[str]] = {}
    arr_re = re.compile(
        r"static\s+const\s+char\s*\*\s*const\s+([A-Z0-9_]+)\s*\[\s*\d+\s*\]\s*=\s*\{(.*?)\}\s*;",
        re.DOTALL,
    )
    for m in arr_re.finditer(code):
        name = m.group(1)
        chunks = re.findall(r'"([0-9a-fA-F]*)"', m.group(2))
        chunk_arrays[name] = chunks

    def resolve_blob(arr_name: str, nchunks_s: str, nbytes_s: str) -> str:
        nchunks = int(nchunks_s)
        nbytes = int(nbytes_s)
        if nchunks == 0:
            if nbytes != 0:
                raise RuntimeError(f"KAT blob {arr_name} has nchunks=0 but nbytes={nbytes}")
            return ""
        if arr_name not in chunk_arrays:
            raise RuntimeError(f"KAT blob array {arr_name} not found in mldsa87_kat_harness.c")
        chunks = chunk_arrays[arr_name]
        if len(chunks) != nchunks:
            raise RuntimeError(f"KAT blob {arr_name} chunk count mismatch: declared {nchunks}, parsed {len(chunks)}")
        joined = "".join(chunks).lower()
        if len(joined) != 2 * nbytes:
            raise RuntimeError(f"KAT blob {arr_name} hex length mismatch: {len(joined)} != 2 * {nbytes}")
        return joined

    blob_pat = r"\{\s*([A-Z0-9_]+)\s*,\s*(\d+)U\s*,\s*(\d+)U\s*\}"

    # 1. KEYGEN_VECTORS[4]
    kg_m = re.search(r"KEYGEN_VECTORS\s*\[\s*4\s*\]\s*=\s*\{(.*?)\}\s*;", code, re.DOTALL)
    if not kg_m:
        raise RuntimeError("Could not locate KEYGEN_VECTORS[4] in c/mldsa87_kat_harness.c")
    kg_entries = re.findall(rf"\{{\s*{blob_pat}\s*,\s*{blob_pat}\s*,\s*{blob_pat}\s*\}}", kg_m.group(1))
    if len(kg_entries) != len(manifest["keyGen"]):
        raise RuntimeError(f"KEYGEN_VECTORS count mismatch: C={len(kg_entries)}, manifest={len(manifest['keyGen'])}")
    for idx, (entry, vec) in enumerate(zip(kg_entries, manifest["keyGen"], strict=True)):
        xi_hex = resolve_blob(entry[0], entry[1], entry[2])
        pk_hex = resolve_blob(entry[3], entry[4], entry[5])
        sk_hex = resolve_blob(entry[6], entry[7], entry[8])
        if xi_hex != vec["xi"] or pk_hex != vec["pk"] or sk_hex != vec["sk"]:
            raise RuntimeError(f"KEYGEN_VECTORS[{idx}] ({vec['id']}) mismatch against ACVP manifest")

    # 2. SIGGEN_VECTORS[8]
    expected_sg = manifest["sigGen_det"] + manifest["sigGen_hedged"] + manifest["sigGen_external_mu"]
    sg_m = re.search(r"SIGGEN_VECTORS\s*\[\s*8\s*\]\s*=\s*\{(.*?)\}\s*;", code, re.DOTALL)
    if not sg_m:
        raise RuntimeError("Could not locate SIGGEN_VECTORS[8] in c/mldsa87_kat_harness.c")
    sg_entries = re.findall(
        rf"\{{\s*(\d+)U\s*,\s*(\d+)U\s*,\s*(\d+)U\s*,\s*{blob_pat}\s*,\s*{blob_pat}\s*,\s*{blob_pat}\s*,\s*{blob_pat}\s*,\s*{blob_pat}\s*,\s*{blob_pat}\s*\}}",
        sg_m.group(1),
    )
    if len(sg_entries) != len(expected_sg):
        raise RuntimeError(f"SIGGEN_VECTORS count mismatch: C={len(sg_entries)}, manifest={len(expected_sg)}")
    for idx, (entry, vec) in enumerate(zip(sg_entries, expected_sg, strict=True)):
        is_int = int(entry[0])
        is_extmu = int(entry[1])
        is_det = int(entry[2])
        exp_int = 1 if vec["signatureInterface"] == "internal" else 0
        exp_extmu = 1 if vec["externalMu"] else 0
        exp_det = 1 if vec["deterministic"] else 0
        if (is_int, is_extmu, is_det) != (exp_int, exp_extmu, exp_det):
            raise RuntimeError(f"SIGGEN_VECTORS[{idx}] ({vec['id']}) flag mismatch")
        sk_hex = resolve_blob(entry[3], entry[4], entry[5])
        msg_hex = resolve_blob(entry[6], entry[7], entry[8])
        ctx_hex = resolve_blob(entry[9], entry[10], entry[11])
        mu_hex = resolve_blob(entry[12], entry[13], entry[14])
        rnd_hex = resolve_blob(entry[15], entry[16], entry[17])
        sig_hex = resolve_blob(entry[18], entry[19], entry[20])
        if (
            sk_hex != vec["sk"]
            or msg_hex != vec.get("message", "")
            or ctx_hex != vec.get("context", "")
            or mu_hex != vec.get("mu", "")
            or rnd_hex != ("" if vec["deterministic"] else vec["rnd"])
            or sig_hex != vec["signature"]
        ):
            raise RuntimeError(f"SIGGEN_VECTORS[{idx}] ({vec['id']}) payload mismatch against ACVP manifest")

    # 3. SIGVER_VECTORS[12]
    expected_sv = manifest["sigVer_valid"] + manifest["sigVer_invalid"]
    sv_m = re.search(r"SIGVER_VECTORS\s*\[\s*12\s*\]\s*=\s*\{(.*?)\}\s*;", code, re.DOTALL)
    if not sv_m:
        raise RuntimeError("Could not locate SIGVER_VECTORS[12] in c/mldsa87_kat_harness.c")
    sv_entries = re.findall(
        rf"\{{\s*(\d+)U\s*,\s*(\d+)U\s*,\s*(\d+)U\s*,\s*{blob_pat}\s*,\s*{blob_pat}\s*,\s*{blob_pat}\s*,\s*{blob_pat}\s*,\s*{blob_pat}\s*\}}",
        sv_m.group(1),
    )
    if len(sv_entries) != len(expected_sv):
        raise RuntimeError(f"SIGVER_VECTORS count mismatch: C={len(sv_entries)}, manifest={len(expected_sv)}")
    for idx, (entry, vec) in enumerate(zip(sv_entries, expected_sv, strict=True)):
        is_int = int(entry[0])
        is_extmu = int(entry[1])
        exp_pass = int(entry[2])
        want_int = 1 if vec["signatureInterface"] == "internal" else 0
        want_extmu = 1 if vec["externalMu"] else 0
        want_pass = 1 if vec["testPassed"] else 0
        if (is_int, is_extmu, exp_pass) != (want_int, want_extmu, want_pass):
            raise RuntimeError(f"SIGVER_VECTORS[{idx}] ({vec['id']}) flag mismatch")
        pk_hex = resolve_blob(entry[3], entry[4], entry[5])
        msg_hex = resolve_blob(entry[6], entry[7], entry[8])
        ctx_hex = resolve_blob(entry[9], entry[10], entry[11])
        mu_hex = resolve_blob(entry[12], entry[13], entry[14])
        sig_hex = resolve_blob(entry[15], entry[16], entry[17])
        if (
            pk_hex != vec["pk"]
            or msg_hex != vec.get("message", "")
            or ctx_hex != vec.get("context", "")
            or mu_hex != vec.get("mu", "")
            or sig_hex != vec["signature"]
        ):
            raise RuntimeError(f"SIGVER_VECTORS[{idx}] ({vec['id']}) payload mismatch against ACVP manifest")

    return len(kg_entries) + len(sg_entries) + len(sv_entries)


def audit_four_way_sync(case_dir: pathlib.Path, manifest: dict[str, Any] | None = None) -> dict[str, Any]:
    """4-way constant sync across FIPS 204 reference, ACSL specs, C99 sources, and Rocq 9.2."""
    c_dir = case_dir / "c"
    rocq_dir = case_dir / "rocq"
    if not c_dir.is_dir() or not rocq_dir.is_dir():
        raise RuntimeError("Missing c/ or rocq/ directory (use --phase0 before C/Rocq files exist)")

    if manifest is None:
        manifest = verify_acvp_manifest(case_dir)["_manifest"]

    required_c = (
        "mldsa87_types.h",
        "mldsa87_ntt_spec.h",
        "mldsa87_codec_spec.h",
        "mldsa87_keygen_spec.h",
        "mldsa87_sign_spec.h",
        "mldsa87_ntt.c",
        "mldsa87_codec.c",
        "mldsa87_keygen.c",
        "mldsa87_sign.c",
        "mldsa87_kat_harness.c",
        "mldsa87_certc_harness.c",
    )
    required_rocq = (
        "MldsaField.v",
        "MldsaNtt.v",
        "MldsaCodec.v",
        "MldsaSpec.v",
    )
    for fname in required_c:
        if not (c_dir / fname).is_file():
            raise RuntimeError(f"Missing required C file for 4-way sync: c/{fname}")
    for fname in required_rocq:
        if not (rocq_dir / fname).is_file():
            raise RuntimeError(f"Missing required Rocq file for 4-way sync: rocq/{fname}")

    types_h = strip_c_comments((c_dir / "mldsa87_types.h").read_text(encoding="utf-8"))
    ntt_spec_h = strip_c_non_acsl_comments((c_dir / "mldsa87_ntt_spec.h").read_text(encoding="utf-8"))
    codec_spec_h = strip_c_non_acsl_comments((c_dir / "mldsa87_codec_spec.h").read_text(encoding="utf-8"))
    keygen_spec_h = strip_c_non_acsl_comments((c_dir / "mldsa87_keygen_spec.h").read_text(encoding="utf-8"))
    sign_spec_h = strip_c_non_acsl_comments((c_dir / "mldsa87_sign_spec.h").read_text(encoding="utf-8"))
    ntt_c = strip_c_comments((c_dir / "mldsa87_ntt.c").read_text(encoding="utf-8"))
    codec_c = strip_c_comments((c_dir / "mldsa87_codec.c").read_text(encoding="utf-8"))
    keygen_c = strip_c_comments((c_dir / "mldsa87_keygen.c").read_text(encoding="utf-8"))
    sign_c = strip_c_comments((c_dir / "mldsa87_sign.c").read_text(encoding="utf-8"))
    kat_c_raw = (c_dir / "mldsa87_kat_harness.c").read_text(encoding="utf-8")
    certc_c = strip_c_comments((c_dir / "mldsa87_certc_harness.c").read_text(encoding="utf-8"))

    field_v = strip_rocq_comments((rocq_dir / "MldsaField.v").read_text(encoding="utf-8"))
    ntt_v = strip_rocq_comments((rocq_dir / "MldsaNtt.v").read_text(encoding="utf-8"))
    codec_v = strip_rocq_comments((rocq_dir / "MldsaCodec.v").read_text(encoding="utf-8"))
    spec_v = strip_rocq_comments((rocq_dir / "MldsaSpec.v").read_text(encoding="utf-8"))

    # 1. Closed ACSL extraction across all 4 spec headers
    acsl_zetas_mont = extract_acsl_logic_fn_table(ntt_spec_h, "MldsaZetaMont", N)
    for tok in ("8380417", "4294967296", "-4190208", "4190208", "MldsaDecomposeR1", "MldsaDecomposeR0"):
        if tok not in ntt_spec_h:
            raise RuntimeError(f"c/mldsa87_ntt_spec.h missing expected ACSL symbol/constant {tok}")
    for tok in (
        "MldsaDecodeEta2Raw",
        "MldsaDecodeZ20Coeff",
        "MldsaHintStart",
        "MldsaHintEnd",
        "MldsaValidHintEncoding",
    ):
        if tok not in codec_spec_h:
            raise RuntimeError(f"c/mldsa87_codec_spec.h missing expected ACSL symbol/constant {tok}")
    for tok in (
        "MLDSA_SEED_BYTES",
        "MLDSA_PK_BYTES",
        "MLDSA_SK_BYTES",
        "mldsa87_mat_vec_mul",
        "mldsa87_unpack_sk",
        "mldsa87_keygen_internal",
    ):
        if tok not in keygen_spec_h:
            raise RuntimeError(f"c/mldsa87_keygen_spec.h missing expected ACSL symbol/constant {tok}")
    for tok in (
        "MLDSA_SIG_BYTES",
        "MLDSA_MAX_CTX_LEN",
        "MLDSA_MAX_MSG_LEN",
        "mldsa87_compute_mu",
        "mldsa87_verify_internal_mu",
    ):
        if tok not in sign_spec_h:
            raise RuntimeError(f"c/mldsa87_sign_spec.h missing expected ACSL symbol/constant {tok}")

    # 2. C99 macros and implementation arrays
    c_macros = {
        "MLDSA_Q": Q,
        "MLDSA_Q_U": Q,
        "MLDSA_N": N,
        "MLDSA_K": K,
        "MLDSA_L": L,
        "MLDSA_D": D,
        "MLDSA_TAU": TAU,
        "MLDSA_GAMMA1": GAMMA1,
        "MLDSA_GAMMA1_U": GAMMA1,
        "MLDSA_GAMMA2": GAMMA2,
        "MLDSA_GAMMA2_U": GAMMA2,
        "MLDSA_ETA": ETA,
        "MLDSA_BETA": BETA,
        "MLDSA_BETA_U": BETA,
        "MLDSA_OMEGA": OMEGA,
        "MLDSA_ZETA": ZETA,
        "MLDSA_PK_BYTES": PK_BYTES,
        "MLDSA_SK_BYTES": SK_BYTES,
        "MLDSA_SIG_BYTES": SIG_BYTES,
        "MLDSA_SEED_BYTES": SEED_BYTES,
        "MLDSA_CRH_BYTES": CRH_BYTES,
        "MLDSA_TR_BYTES": TR_BYTES,
        "MLDSA_RNDBYTES": RNDBYTES,
        "MLDSA_CTILDE_BYTES": CTILDE_BYTES,
        "MLDSA_POLYT1_PACKEDBYTES": POLYT1_PACKEDBYTES,
        "MLDSA_POLYT0_PACKEDBYTES": POLYT0_PACKEDBYTES,
        "MLDSA_POLYETA_PACKEDBYTES": POLYETA_PACKEDBYTES,
        "MLDSA_POLYW1_PACKEDBYTES": POLYW1_PACKEDBYTES,
        "MLDSA_POLYZ_PACKEDBYTES": POLYZ_PACKEDBYTES,
        "MLDSA_HINT_BYTES": HINT_BYTES,
        "MLDSA_W1_PACKEDBYTES": W1_PACKEDBYTES,
        "MLDSA_MAX_CTX_LEN": MAX_CTX_LEN,
        "MLDSA_MAX_MSG_LEN": MAX_MSG_LEN,
        "MLDSA_SIGN_MAX_ATTEMPTS": SIGN_MAX_ATTEMPTS,
        "MLDSA_XOF_MAX_BLOCKS": XOF_MAX_BLOCKS,
        "MLDSA_QINV_U32": QINV_U32,
        "MLDSA_QINV_I32": QINV_I32,
        "MLDSA_MONT_R_MOD_Q": MONT_R_MOD_Q,
        "MLDSA_MONT_R_CENTERED": MONT_R_CENTERED,
        "MLDSA_MONT_R2_MOD_Q": MONT_R2_MOD_Q,
        "MLDSA_F_INVNTT_STD": F_INVNTT_STD,
        "MLDSA_F_INVNTT_MONT": F_INVNTT_MONT,
        "MLDSA_F_INVNTT_R2": F_INVNTT_R2,
        "MLDSA_DECOMPOSE_ALPHA": DECOMPOSE_ALPHA,
        "MLDSA_DECOMPOSE_M": DECOMPOSE_M,
        "MLDSA_DECOMPOSE_MUL": DECOMPOSE_MUL,
        "MLDSA_REDUCE32_BIAS": REDUCE32_BIAS,
        "MLDSA_POWER2ROUND_HALF": POWER2ROUND_HALF,
    }
    for macro, expected_val in c_macros.items():
        got = extract_c_macro_int(types_h, macro)
        if got != expected_val:
            raise RuntimeError(f"c/mldsa87_types.h macro {macro} mismatch: expected {expected_val}, got {got}")

    c_zetas_mont = extract_c_array(ntt_c, r"[A-Za-z0-9_]*ZETAS_MONT[A-Za-z0-9_]*", N)
    certc_zetas_mont = extract_c_array(certc_c, r"CERTC_ZETAS_MONT", N)
    for tok in ("MLDSA_QINV_U32", "MLDSA_F_INVNTT_MONT", "MLDSA_MONT_R2_MOD_Q", "MLDSA_REDUCE32_BIAS"):
        if tok not in ntt_c:
            raise RuntimeError(f"c/mldsa87_ntt.c missing expected macro usage {tok}")
    for tok in ("MLDSA_GAMMA1", "MLDSA_OMEGA", "MLDSA_POWER2ROUND_HALF", "MLDSA_XOF_MAX_BLOCKS"):
        if tok not in codec_c:
            raise RuntimeError(f"c/mldsa87_codec.c missing expected macro usage {tok}")
    for tok in ("MLDSA_K", "MLDSA_L", "MLDSA_PK_BYTES", "MLDSA_SK_BYTES"):
        if tok not in keygen_c:
            raise RuntimeError(f"c/mldsa87_keygen.c missing expected macro usage {tok}")
    for tok in ("MLDSA_SIG_BYTES", "MLDSA_BETA", "MLDSA_GAMMA1", "MLDSA_SIGN_MAX_ATTEMPTS"):
        if tok not in sign_c:
            raise RuntimeError(f"c/mldsa87_sign.c missing expected macro usage {tok}")

    kat_vectors_matched = verify_kat_harness_vectors(kat_c_raw, manifest)

    # 3. Rocq extraction across all 4 core Rocq modules
    rocq_scalars = {
        "mldsa_q": Q,
        "mldsa_n": N,
        "mldsa_k": K,
        "mldsa_l": L,
        "mldsa_d": D,
        "mldsa_tau": TAU,
        "mldsa_gamma1": GAMMA1,
        "mldsa_gamma2": GAMMA2,
        "mldsa_eta": ETA,
        "mldsa_beta": BETA,
        "mldsa_omega": OMEGA,
        "mldsa_zeta": ZETA,
        "mldsa_pk_bytes": PK_BYTES,
        "mldsa_sk_bytes": SK_BYTES,
        "mldsa_sig_bytes": SIG_BYTES,
        "mldsa_xof_max_blocks": XOF_MAX_BLOCKS,
        "mldsa_sign_max_attempts": SIGN_MAX_ATTEMPTS,
        "qinv_u32": QINV_U32,
        "mont_r_mod_q": MONT_R_MOD_Q,
        "mont_r2_mod_q": MONT_R2_MOD_Q,
        "f_invntt_std": F_INVNTT_STD,
        "f_invntt_mont": F_INVNTT_MONT,
        "decompose_alpha": DECOMPOSE_ALPHA,
        "decompose_m": DECOMPOSE_M,
        "reduce32_bias": REDUCE32_BIAS,
        "power2round_half": POWER2ROUND_HALF,
    }
    extracted_rocq: dict[str, int] = {}
    for rname, expected_val in rocq_scalars.items():
        got = extract_rocq_scalar(field_v, rname, env=extracted_rocq)
        if got != expected_val:
            raise RuntimeError(f"rocq/MldsaField.v scalar {rname} mismatch: expected {expected_val}, got {got}")
        extracted_rocq[rname] = got

    rocq_zetas_std = extract_rocq_list(ntt_v, "zetas_std", N)
    rocq_zetas_mont = extract_rocq_list(ntt_v, "zetas_mont", N)
    for tok in ("multiply_ntts_mont", "multiply_ntts_mont_equiv", "ntt_mont_equiv", "invntt_mont_equiv"):
        if tok not in ntt_v:
            raise RuntimeError(f"rocq/MldsaNtt.v missing expected symbol {tok}")
    for tok in (
        "pack_t1",
        "pack_t0",
        "pack_eta2",
        "unpack_eta2_strict",
        "pack_w1",
        "pack_z20",
        "pack_hint",
        "unpack_hint",
        "rej_ntt_poly_loop",
        "rej_bounded_poly_loop",
        "sample_in_ball_signed",
    ):
        if tok not in codec_v:
            raise RuntimeError(f"rocq/MldsaCodec.v missing expected symbol {tok}")
    for tok in (
        "keygen_internal",
        "sign_internal_mu",
        "sign_pure",
        "verify_internal_mu",
        "verify_pure",
        "sk_decode_encode_id",
        "mldsa87_keygen_sign_verify_sound",
        "mldsa87_keygen_sign_pure_verify_pure_sound",
    ):
        if tok not in spec_v:
            raise RuntimeError(f"rocq/MldsaSpec.v missing expected symbol {tok}")

    # 4. Assert 5-way equality on ZETAS_MONT[256] (FIPS 204, ACSL, C99, CertC harness, Rocq) and ZETAS_STD[256]
    if not (ZETAS_MONT == acsl_zetas_mont == c_zetas_mont == certc_zetas_mont == rocq_zetas_mont):
        raise RuntimeError("ZETAS_MONT[256] mismatch across FIPS 204, ACSL, C99, CertC harness, and Rocq")
    if rocq_zetas_std != ZETAS_STD:
        raise RuntimeError("Rocq zetas_std[256] list does not match locked FIPS 204 ZETAS_STD")

    return {
        "status": "passed",
        "c_macros_matched": len(c_macros),
        "rocq_scalars_matched": len(rocq_scalars),
        "zetas_std_matched": N,
        "zetas_mont_matched": N,
        "acsl_zetas_mont_matched": N,
        "certc_zetas_mont_matched": N,
        "kat_harness_vectors_matched": kat_vectors_matched,
        "sources_synced": [
            *(f"c/{f}" for f in required_c),
            *(f"rocq/{f}" for f in required_rocq),
        ],
    }


def collect_pin_files(case_dir: pathlib.Path) -> dict[str, dict[str, Any]]:
    entries: dict[str, dict[str, Any]] = {}
    patterns = [
        "README.md",
        "reference/NIST_FIPS204_ACVP_MANIFEST.json",
        "reference/galois_mldsa_cryptol/*",
        "c/*.h",
        "c/*.c",
        "rocq/dune-project",
        "rocq/dune",
        "rocq/*.v",
        "rocq/verify.sh",
        "wp_scripts/**/*",
        "scripts/*.sh",
        "scripts/*.py",
        "tests/test_mldsa87_case_study.py",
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
    files = data.get("files")
    if not isinstance(files, dict):
        raise RuntimeError("SHA256SUMS.json missing 'files' dict")
    if data.get("file_count") != len(files):
        raise RuntimeError(f"SHA256SUMS.json file_count={data.get('file_count')} != len(files)={len(files)}")

    expected_files = collect_pin_files(case_dir)
    missing_keys = sorted(set(expected_files.keys()) - set(files.keys()))
    extra_keys = sorted(set(files.keys()) - set(expected_files.keys()))
    if missing_keys or extra_keys:
        raise RuntimeError(
            f"SHA256SUMS.json key-set mismatch: missing_from_sums={missing_keys[:10]}, extra_in_sums={extra_keys[:10]}"
        )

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
    parser = argparse.ArgumentParser(description="4-way FIPS 204/ACSL/C99/Rocq sync & pure-Python ML-DSA-87 audit.")
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--write-sums", action="store_true", help="Write reports/SHA256SUMS.json")
    parser.add_argument("--verify-sums", action="store_true", help="Verify reports/SHA256SUMS.json")
    parser.add_argument(
        "--phase0",
        action="store_true",
        help="Validate ACVP manifest, linked sha3-kdf hashes, Python FIPS 204 evaluator, and exhaustive bounds only.",
    )
    args = parser.parse_args(argv)

    case_dir = pathlib.Path(__file__).resolve().parent.parent
    acvp_info = verify_acvp_manifest(case_dir)
    manifest_data = acvp_info.pop("_manifest")
    eval_info = eval_fips204_against_manifest(manifest_data)
    arith_info = verify_arith_bounds()

    if args.phase0:
        sync_info: dict[str, Any] = {"status": "skipped_phase0"}
    else:
        sync_info = audit_four_way_sync(case_dir, manifest=manifest_data)

    report = {
        "status": "passed",
        "phase0_only": args.phase0,
        "acvp_manifest": acvp_info,
        "python_fips204_evaluator": eval_info,
        "exhaustive_arith_bounds": arith_info,
        "four_way_sync": sync_info,
    }
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

    if args.write_sums:
        sums_path = write_sha256sums(case_dir)
        print(f"[spec-sync] Wrote {sums_path.name}.")

    if args.verify_sums:
        sums_info = verify_sha256sums(case_dir)
        print(f"[spec-sync] Verified SHA256SUMS.json ({sums_info['verified_files']} files).")

    mode = "PHASE0" if args.phase0 else "FULL"
    print(
        f"[spec-sync] PASSED ({mode}): ACVP {acvp_info['upstream_commit'][:8]} "
        f"({acvp_info['source_files_pinned']}/{EXPECTED_SOURCE_FILES} raw JSONs, "
        f"{acvp_info['linked_sha3_kdf_files_verified']}/{EXPECTED_LINKED_FILES} linked sha3-kdf files, "
        f"{acvp_info['galois_cryptol_files_verified']}/{EXPECTED_GALOIS_FILES} Galois Cryptol files), "
        f"FIPS 204 evaluator {eval_info['total_vectors_passed']}/{EXPECTED_MANIFEST_VECTORS} vectors "
        f"(max kappa det={eval_info['max_kappa_sigGen_det']}), "
        f"exhaustive Power2Round/Decompose ({Q} pts) + reduce32/mont_reduce/NTT(256) OK."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
