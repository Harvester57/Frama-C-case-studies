#!/usr/bin/env python3
"""Independent 4-way specification-sync auditor and pure-Python evaluator for
FIPS 197 AES-256, NIST SP 800-38D AES-256-GCM, and RFC 8446 Section 5.2/5.3
TLS 1.3 record protection (TLS_AES_256_GCM_SHA384, 0x1302).

Audits:
  1. Offline provenance manifest (reference/NIST_SP800_38D_ACVP_MANIFEST.json)
     pinning usnistgov/ACVP-Server@c719d09b raw files, sibling manifests
     (aes128-case-study/reference/FOUNDATION_MANIFEST.json and
     secp384r1-mlkem1024-case-study/reference/PROVENANCE_MANIFEST.json), and
     Case Study #6 derived TLS 1.3 0x1302 keys/IVs.
  2. Zero-dependency pure-Python cryptographic verification:
     - 256/256 AES S-Box and InvSBox algebraic GF(2^8) inverse + affine check
     - GF(2^128) polynomial multiplication (mod x^128 + x^7 + x^2 + x + 1 in
       SP 800-38D bit-reflected order) vs branchless (hi, lo) 64-bit split
       bit-by-bit algorithm across deterministic edge cases & PRNG pairs
     - All curated AES-256 block, AES-256-GCM seal (96-bit, non-96-bit IVs,
       and inc32 0xFFFFFFFE->0xFFFFFFFF->0x00000000 wraparound), AES-256-GCM
       open (valid + invalid tag/CT/AAD/IV rejections), and RFC 8446 TLS 1.3
       0x1302 record protect/unprotect (padding, seq increments, all-zero inner
       plaintext rejection, UINT64_MAX exhaustion guard) vectors.
  3. 4-way synchronization across Python, C (c/aes256_gcm_types.h, c/*_spec.h,
     c/*.c), and Rocq (rocq/*.v): constants, S-Box/InvSBox/GFInv/Rcon tables,
     GF(2^128) constant 0xE100000000000000, zero __uint128_t, zero ACSL
     axiom/axiomatic blocks, zero Rocq Admitted/Axiom/Parameter/Conjecture,
     and zero solver cache files.
  4. Computation and verification of reports/SHA256SUMS.json.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import struct
from typing import Any

# ---------------------------------------------------------------------------
# Locked Protocol, AES-256, GCM, and TLS 1.3 Constants
# ---------------------------------------------------------------------------

EXPECTED_ACVP_COMMIT = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
EXPECTED_MIN_TOTAL_VECTORS = 20

AES256_KEY_BYTES = 32
AES256_BLOCK_BYTES = 16
AES256_ROUNDS = 14
AES256_RK_WORDS = 60

GCM_IV96_BYTES = 12
GCM_TAG_BYTES = 16
GCM_MAX_AAD_BYTES = 16385
GCM_MAX_PT_BYTES = 16385
GCM_MAX_IV_BYTES = 1024
GCM_GF128_R_HI = 0xE100000000000000

TLS13_RECORD_AAD_BYTES = 5
TLS13_CONTENT_TYPE_APPDATA = 0x17
TLS13_LEGACY_VER_HI = 0x03
TLS13_LEGACY_VER_LO = 0x03
TLS13_CIPHER_AES_256_GCM_SHA384 = 0x1302
TLS13_MAX_PLAINTEXT_BYTES = 16384
TLS13_MAX_INNER_PLAINTEXT_BYTES = 16385
TLS13_MAX_CIPHERTEXT_BYTES = 16640
TLS13_MAX_GCM_ENCRYPTED_RECORD_BYTES = TLS13_MAX_INNER_PLAINTEXT_BYTES + GCM_TAG_BYTES
UINT64_MAX = 0xFFFFFFFFFFFFFFFF

LOCKED_C_MACROS: dict[str, int] = {
    "AES256_KEY_BYTES": AES256_KEY_BYTES,
    "AES256_BLOCK_BYTES": AES256_BLOCK_BYTES,
    "AES256_ROUNDS": AES256_ROUNDS,
    "AES256_RK_WORDS": AES256_RK_WORDS,
    "GCM_IV96_BYTES": GCM_IV96_BYTES,
    "GCM_TAG_BYTES": GCM_TAG_BYTES,
    "GCM_MAX_AAD_BYTES": GCM_MAX_AAD_BYTES,
    "GCM_MAX_PT_BYTES": GCM_MAX_PT_BYTES,
    "GCM_MAX_IV_BYTES": GCM_MAX_IV_BYTES,
    "GCM_GF128_R_HI": GCM_GF128_R_HI,
    "TLS13_RECORD_AAD_BYTES": TLS13_RECORD_AAD_BYTES,
    "TLS13_CONTENT_TYPE_APPDATA": TLS13_CONTENT_TYPE_APPDATA,
    "TLS13_LEGACY_VER_HI": TLS13_LEGACY_VER_HI,
    "TLS13_LEGACY_VER_LO": TLS13_LEGACY_VER_LO,
    "TLS13_CIPHER_AES_256_GCM_SHA384": TLS13_CIPHER_AES_256_GCM_SHA384,
    "TLS13_MAX_PLAINTEXT_BYTES": TLS13_MAX_PLAINTEXT_BYTES,
    "TLS13_MAX_INNER_PLAINTEXT_BYTES": TLS13_MAX_INNER_PLAINTEXT_BYTES,
    "TLS13_MAX_CIPHERTEXT_BYTES": TLS13_MAX_CIPHERTEXT_BYTES,
}

REQUIRED_C_TYPEDEFS: tuple[str, ...] = (
    "aes256_word_t",
    "aes256_block_t",
    "aes256_key_t",
    "aes256_rk_t",
    "gf128_t",
    "tls13_aead_ctx_t",
)

EXPECTED_RCON_AES256: list[int] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40]

# fmt: off
# FIPS 197 Figure 7 S-Box lookup table
AES_SBOX_TABLE: list[int] = [
    0x63, 0x7C, 0x77, 0x7B, 0xF2, 0x6B, 0x6F, 0xC5, 0x30, 0x01, 0x67, 0x2B, 0xFE, 0xD7, 0xAB, 0x76,
    0xCA, 0x82, 0xC9, 0x7D, 0xFA, 0x59, 0x47, 0xF0, 0xAD, 0xD4, 0xA2, 0xAF, 0x9C, 0xA4, 0x72, 0xC0,
    0xB7, 0xFD, 0x93, 0x26, 0x36, 0x3F, 0xF7, 0xCC, 0x34, 0xA5, 0xE5, 0xF1, 0x71, 0xD8, 0x31, 0x15,
    0x04, 0xC7, 0x23, 0xC3, 0x18, 0x96, 0x05, 0x9A, 0x07, 0x12, 0x80, 0xE2, 0xEB, 0x27, 0xB2, 0x75,
    0x09, 0x83, 0x2C, 0x1A, 0x1B, 0x6E, 0x5A, 0xA0, 0x52, 0x3B, 0xD6, 0xB3, 0x29, 0xE3, 0x2F, 0x84,
    0x53, 0xD1, 0x00, 0xED, 0x20, 0xFC, 0xB1, 0x5B, 0x6A, 0xCB, 0xBE, 0x39, 0x4A, 0x4C, 0x58, 0xCF,
    0xD0, 0xEF, 0xAA, 0xFB, 0x43, 0x4D, 0x33, 0x85, 0x45, 0xF9, 0x02, 0x7F, 0x50, 0x3C, 0x9F, 0xA8,
    0x51, 0xA3, 0x40, 0x8F, 0x92, 0x9D, 0x38, 0xF5, 0xBC, 0xB6, 0xDA, 0x21, 0x10, 0xFF, 0xF3, 0xD2,
    0xCD, 0x0C, 0x13, 0xEC, 0x5F, 0x97, 0x44, 0x17, 0xC4, 0xA7, 0x7E, 0x3D, 0x64, 0x5D, 0x19, 0x73,
    0x60, 0x81, 0x4F, 0xDC, 0x22, 0x2A, 0x90, 0x88, 0x46, 0xEE, 0xB8, 0x14, 0xDE, 0x5E, 0x0B, 0xDB,
    0xE0, 0x32, 0x3A, 0x0A, 0x49, 0x06, 0x24, 0x5C, 0xC2, 0xD3, 0xAC, 0x62, 0x91, 0x95, 0xE4, 0x79,
    0xE7, 0xC8, 0x37, 0x6D, 0x8D, 0xD5, 0x4E, 0xA9, 0x6C, 0x56, 0xF4, 0xEA, 0x65, 0x7A, 0xAE, 0x08,
    0xBA, 0x78, 0x25, 0x2E, 0x1C, 0xA6, 0xB4, 0xC6, 0xE8, 0xDD, 0x74, 0x1F, 0x4B, 0xBD, 0x8B, 0x8A,
    0x70, 0x3E, 0xB5, 0x66, 0x48, 0x03, 0xF6, 0x0E, 0x61, 0x35, 0x57, 0xB9, 0x86, 0xC1, 0x1D, 0x9E,
    0xE1, 0xF8, 0x98, 0x11, 0x69, 0xD9, 0x8E, 0x94, 0x9B, 0x1E, 0x87, 0xE9, 0xCE, 0x55, 0x28, 0xDF,
    0x8C, 0xA1, 0x89, 0x0D, 0xBF, 0xE6, 0x42, 0x68, 0x41, 0x99, 0x2D, 0x0F, 0xB0, 0x54, 0xBB, 0x16,
]

# FIPS 197 Figure 14 InvSBox lookup table
AES_INV_SBOX_TABLE: list[int] = [
    0x52, 0x09, 0x6A, 0xD5, 0x30, 0x36, 0xA5, 0x38, 0xBF, 0x40, 0xA3, 0x9E, 0x81, 0xF3, 0xD7, 0xFB,
    0x7C, 0xE3, 0x39, 0x82, 0x9B, 0x2F, 0xFF, 0x87, 0x34, 0x8E, 0x43, 0x44, 0xC4, 0xDE, 0xE9, 0xCB,
    0x54, 0x7B, 0x94, 0x32, 0xA6, 0xC2, 0x23, 0x3D, 0xEE, 0x4C, 0x95, 0x0B, 0x42, 0xFA, 0xC3, 0x4E,
    0x08, 0x2E, 0xA1, 0x66, 0x28, 0xD9, 0x24, 0xB2, 0x76, 0x5B, 0xA2, 0x49, 0x6D, 0x8B, 0xD1, 0x25,
    0x72, 0xF8, 0xF6, 0x64, 0x86, 0x68, 0x98, 0x16, 0xD4, 0xA4, 0x5C, 0xCC, 0x5D, 0x65, 0xB6, 0x92,
    0x6C, 0x70, 0x48, 0x50, 0xFD, 0xED, 0xB9, 0xDA, 0x5E, 0x15, 0x46, 0x57, 0xA7, 0x8D, 0x9D, 0x84,
    0x90, 0xD8, 0xAB, 0x00, 0x8C, 0xBC, 0xD3, 0x0A, 0xF7, 0xE4, 0x58, 0x05, 0xB8, 0xB3, 0x45, 0x06,
    0xD0, 0x2C, 0x1E, 0x8F, 0xCA, 0x3F, 0x0F, 0x02, 0xC1, 0xAF, 0xBD, 0x03, 0x01, 0x13, 0x8A, 0x6B,
    0x3A, 0x91, 0x11, 0x41, 0x4F, 0x67, 0xDC, 0xEA, 0x97, 0xF2, 0xCF, 0xCE, 0xF0, 0xB4, 0xE6, 0x73,
    0x96, 0xAC, 0x74, 0x22, 0xE7, 0xAD, 0x35, 0x85, 0xE2, 0xF9, 0x37, 0xE8, 0x1C, 0x75, 0xDF, 0x6E,
    0x47, 0xF1, 0x1A, 0x71, 0x1D, 0x29, 0xC5, 0x89, 0x6F, 0xB7, 0x62, 0x0E, 0xAA, 0x18, 0xBE, 0x1B,
    0xFC, 0x56, 0x3E, 0x4B, 0xC6, 0xD2, 0x79, 0x20, 0x9A, 0xDB, 0xC0, 0xFE, 0x78, 0xCD, 0x5A, 0xF4,
    0x1F, 0xDD, 0xA8, 0x33, 0x88, 0x07, 0xC7, 0x31, 0xB1, 0x12, 0x10, 0x59, 0x27, 0x80, 0xEC, 0x5F,
    0x60, 0x51, 0x7F, 0xA9, 0x19, 0xB5, 0x4A, 0x0D, 0x2D, 0xE5, 0x7A, 0x9F, 0x93, 0xC9, 0x9C, 0xEF,
    0xA0, 0xE0, 0x3B, 0x4D, 0xAE, 0x2A, 0xF5, 0xB0, 0xC8, 0xEB, 0xBB, 0x3C, 0x83, 0x53, 0x99, 0x61,
    0x17, 0x2B, 0x04, 0x7E, 0xBA, 0x77, 0xD6, 0x26, 0xE1, 0x69, 0x14, 0x63, 0x55, 0x21, 0x0C, 0x7D,
]
# fmt: on


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Pure-Python FIPS 197 AES-256 Evaluator
# ---------------------------------------------------------------------------


def gf28_xtime(x: int) -> int:
    return ((x << 1) & 0xFF) ^ (0x1B if (x & 0x80) != 0 else 0)


def gf28_mul(a: int, b: int) -> int:
    m = a if ((b >> 7) & 1) != 0 else 0
    for bit in range(6, -1, -1):
        m = gf28_xtime(m) ^ (a if ((b >> bit) & 1) != 0 else 0)
    return m


def gf28_inv_chain(x: int) -> int:
    x2 = gf28_mul(x, x)
    x3 = gf28_mul(x2, x)
    x6 = gf28_mul(x3, x3)
    x12 = gf28_mul(x6, x6)
    x14 = gf28_mul(x12, x2)
    x15 = gf28_mul(x14, x)
    x30 = gf28_mul(x15, x15)
    x60 = gf28_mul(x30, x30)
    x120 = gf28_mul(x60, x60)
    x240 = gf28_mul(x120, x120)
    return gf28_mul(x240, x14)


def rotl8(y: int, k: int) -> int:
    return ((y << k) | (y >> (8 - k))) & 0xFF


def aes_affine(y: int) -> int:
    return y ^ rotl8(y, 1) ^ rotl8(y, 2) ^ rotl8(y, 3) ^ rotl8(y, 4) ^ 0x63


def aes_inv_affine(y: int) -> int:
    return rotl8(y, 1) ^ rotl8(y, 3) ^ rotl8(y, 6) ^ 0x05


AES_GFINV_TABLE: list[int] = [gf28_inv_chain(x) for x in range(256)]


def verify_sbox_algebraic() -> dict[str, Any]:
    for x in range(256):
        inv_x = AES_GFINV_TABLE[x]
        if x == 0:
            if inv_x != 0:
                raise RuntimeError("GF(2^8) inverse of 0 must be 0")
        elif gf28_mul(x, inv_x) != 1:
            raise RuntimeError(f"GF(2^8) inverse failed at {x:#x}")
        sb = aes_affine(inv_x)
        if sb != AES_SBOX_TABLE[x]:
            raise RuntimeError(f"Algebraic S-Box mismatch at {x:#x}: {sb:#x} != {AES_SBOX_TABLE[x]:#x}")
        isb = gf28_inv_chain(aes_inv_affine(x))
        if isb != AES_INV_SBOX_TABLE[x]:
            raise RuntimeError(f"Algebraic InvSBox mismatch at {x:#x}: {isb:#x} != {AES_INV_SBOX_TABLE[x]:#x}")
        if AES_INV_SBOX_TABLE[sb] != x or AES_SBOX_TABLE[isb] != x:
            raise RuntimeError(f"S-Box / InvSBox bijection failed at {x:#x}")
    return {
        "sbox_algebraic_matched": 256,
        "inv_sbox_algebraic_matched": 256,
        "gfinv_checked": 256,
        "bijection_verified": True,
    }


def aes256_expand_key(key: bytes) -> list[list[int]]:
    if len(key) != AES256_KEY_BYTES:
        raise ValueError(f"Expected 32-byte AES-256 key, got {len(key)}")
    w: list[list[int]] = [list(key[4 * i : 4 * i + 4]) for i in range(8)]
    for i in range(8, AES256_RK_WORDS):
        temp = list(w[i - 1])
        if i % 8 == 0:
            temp = [
                AES_SBOX_TABLE[temp[1]] ^ EXPECTED_RCON_AES256[(i // 8) - 1],
                AES_SBOX_TABLE[temp[2]],
                AES_SBOX_TABLE[temp[3]],
                AES_SBOX_TABLE[temp[0]],
            ]
        elif i % 8 == 4:
            temp = [AES_SBOX_TABLE[b] for b in temp]
        w.append([w[i - 8][j] ^ temp[j] for j in range(4)])
    return [w[4 * r] + w[4 * r + 1] + w[4 * r + 2] + w[4 * r + 3] for r in range(AES256_ROUNDS + 1)]


def _shift_rows(s: list[int]) -> list[int]:
    return [s[i] for i in (0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11)]


def _inv_shift_rows(s: list[int]) -> list[int]:
    return [s[i] for i in (0, 13, 10, 7, 4, 1, 14, 11, 8, 5, 2, 15, 12, 9, 6, 3)]


def _mix_columns(s: list[int]) -> list[int]:
    out: list[int] = []
    for c in range(0, 16, 4):
        b0, b1, b2, b3 = s[c], s[c + 1], s[c + 2], s[c + 3]
        out.extend(
            [
                gf28_xtime(b0) ^ gf28_xtime(b1) ^ b1 ^ b2 ^ b3,
                b0 ^ gf28_xtime(b1) ^ gf28_xtime(b2) ^ b2 ^ b3,
                b0 ^ b1 ^ gf28_xtime(b2) ^ gf28_xtime(b3) ^ b3,
                gf28_xtime(b0) ^ b0 ^ b1 ^ b2 ^ gf28_xtime(b3),
            ]
        )
    return out


def _inv_mix_columns(s: list[int]) -> list[int]:
    def m9(x: int) -> int:
        return gf28_xtime(gf28_xtime(gf28_xtime(x))) ^ x

    def m11(x: int) -> int:
        return gf28_xtime(gf28_xtime(gf28_xtime(x))) ^ gf28_xtime(x) ^ x

    def m13(x: int) -> int:
        return gf28_xtime(gf28_xtime(gf28_xtime(x))) ^ gf28_xtime(gf28_xtime(x)) ^ x

    def m14(x: int) -> int:
        return gf28_xtime(gf28_xtime(gf28_xtime(x))) ^ gf28_xtime(gf28_xtime(x)) ^ gf28_xtime(x)

    out: list[int] = []
    for c in range(0, 16, 4):
        b0, b1, b2, b3 = s[c], s[c + 1], s[c + 2], s[c + 3]
        out.extend(
            [
                m14(b0) ^ m11(b1) ^ m13(b2) ^ m9(b3),
                m9(b0) ^ m14(b1) ^ m11(b2) ^ m13(b3),
                m13(b0) ^ m9(b1) ^ m14(b2) ^ m11(b3),
                m11(b0) ^ m13(b1) ^ m9(b2) ^ m14(b3),
            ]
        )
    return out


def aes256_encrypt_block(key: bytes, pt: bytes) -> bytes:
    if len(pt) != AES256_BLOCK_BYTES:
        raise ValueError(f"Expected 16-byte block, got {len(pt)}")
    rks = aes256_expand_key(key)
    s = [a ^ b for a, b in zip(pt, rks[0], strict=True)]
    for r in range(1, AES256_ROUNDS):
        s = [AES_SBOX_TABLE[b] for b in s]
        s = _shift_rows(s)
        s = _mix_columns(s)
        s = [a ^ b for a, b in zip(s, rks[r], strict=True)]
    s = [AES_SBOX_TABLE[b] for b in s]
    s = _shift_rows(s)
    return bytes(a ^ b for a, b in zip(s, rks[AES256_ROUNDS], strict=True))


def aes256_decrypt_block(key: bytes, ct: bytes) -> bytes:
    if len(ct) != AES256_BLOCK_BYTES:
        raise ValueError(f"Expected 16-byte block, got {len(ct)}")
    rks = aes256_expand_key(key)
    s = [a ^ b for a, b in zip(ct, rks[AES256_ROUNDS], strict=True)]
    for r in range(AES256_ROUNDS - 1, 0, -1):
        s = _inv_shift_rows(s)
        s = [AES_INV_SBOX_TABLE[b] for b in s]
        s = [a ^ b for a, b in zip(s, rks[r], strict=True)]
        s = _inv_mix_columns(s)
    s = _inv_shift_rows(s)
    s = [AES_INV_SBOX_TABLE[b] for b in s]
    return bytes(a ^ b for a, b in zip(s, rks[0], strict=True))


# ---------------------------------------------------------------------------
# Pure-Python SP 800-38D GF(2^128) & AES-256-GCM Evaluator
# ---------------------------------------------------------------------------


def gf128_mul_poly(x: int, y: int) -> int:
    """Direct polynomial multiplication in GF(2)[t] / (t^128 + t^7 + t^2 + t + 1)
    using SP 800-38D bit-reflected encoding (bit 127-k = coeff of t^k)."""
    # Convert reflected 128-bit integers to standard polynomial bitmasks (bit k = coeff of t^k)
    px = 0
    py = 0
    for k in range(128):
        if (x >> (127 - k)) & 1:
            px |= 1 << k
        if (y >> (127 - k)) & 1:
            py |= 1 << k
    # Carryless polynomial product of degree <= 254
    prod = 0
    for k in range(128):
        if (px >> k) & 1:
            prod ^= py << k
    # Explicit polynomial reduction modulo t^128 + t^7 + t^2 + t + 1
    poly_mod = (1 << 128) | (1 << 7) | (1 << 2) | (1 << 1) | 1
    for deg in range(254, 127, -1):
        if (prod >> deg) & 1:
            prod ^= poly_mod << (deg - 128)
    # Reflect back to SP 800-38D 128-bit encoding
    out = 0
    for k in range(128):
        if (prod >> k) & 1:
            out |= 1 << (127 - k)
    return out


def gf128_mul_hilo(x_hi: int, x_lo: int, y_hi: int, y_lo: int) -> tuple[int, int]:
    """Branchless 64-bit split (hi, lo) SP 800-38D Algorithm 1 multiplication."""
    mask64 = 0xFFFFFFFFFFFFFFFF
    z_hi = 0
    z_lo = 0
    v_hi = y_hi & mask64
    v_lo = y_lo & mask64

    # Upper 64 bits of x: bit 63 down to bit 0
    for i in range(64):
        bit = (x_hi >> (63 - i)) & 1
        m = (-bit) & mask64
        z_hi ^= v_hi & m
        z_lo ^= v_lo & m
        lsb = v_lo & 1
        rm = (-lsb) & mask64
        carry = v_hi & 1
        v_lo = ((v_lo >> 1) | (carry << 63)) & mask64
        v_hi = ((v_hi >> 1) ^ (GCM_GF128_R_HI & rm)) & mask64

    # Lower 64 bits of x: bit 63 down to bit 0
    for i in range(64):
        bit = (x_lo >> (63 - i)) & 1
        m = (-bit) & mask64
        z_hi ^= v_hi & m
        z_lo ^= v_lo & m
        lsb = v_lo & 1
        rm = (-lsb) & mask64
        carry = v_hi & 1
        v_lo = ((v_lo >> 1) | (carry << 63)) & mask64
        v_hi = ((v_hi >> 1) ^ (GCM_GF128_R_HI & rm)) & mask64

    return z_hi, z_lo


def _u128_to_hilo(val: int) -> tuple[int, int]:
    return (val >> 64) & 0xFFFFFFFFFFFFFFFF, val & 0xFFFFFFFFFFFFFFFF


def _hilo_to_u128(hi: int, lo: int) -> int:
    return ((hi & 0xFFFFFFFFFFFFFFFF) << 64) | (lo & 0xFFFFFFFFFFFFFFFF)


def verify_gf128_equivalence() -> dict[str, Any]:
    one = 1 << 127  # polynomial 1 = 0x8000...0000
    r_elem = GCM_GF128_R_HI << 64
    special_vals = [
        0,
        one,
        1 << 126,  # x
        1 << 125,  # x^2
        1 << 64,  # x^63
        1 << 63,  # x^64
        1,  # x^127
        r_elem,
        (1 << 128) - 1,
        0x66E94BD4EF8A2C3B884CFA59CA342B2E,
        0xB83B533708BF535D0AA6E52980D53B78,
    ]
    checked = 0
    # Exhaustive cross-product on special elements + algebraic axioms
    for a in special_vals:
        if gf128_mul_poly(a, one) != a or gf128_mul_poly(a, 0) != 0:
            raise RuntimeError(f"GF(2^128) identity/zero law failed for {a:#034x}")
        for b in special_vals:
            ref = gf128_mul_poly(a, b)
            hi, lo = gf128_mul_hilo(*_u128_to_hilo(a), *_u128_to_hilo(b))
            got = _hilo_to_u128(hi, lo)
            if got != ref:
                raise RuntimeError(f"GF(2^128) poly vs hilo mismatch on ({a:#034x}, {b:#034x})")
            if gf128_mul_poly(b, a) != ref:
                raise RuntimeError("GF(2^128) commutativity failed")
            checked += 1

    # 64 deterministic PRNG triples testing poly==hilo, associativity, and distributivity
    seed = 0x9E3779B97F4A7C15
    mask64 = 0xFFFFFFFFFFFFFFFF

    def next_u128() -> int:
        nonlocal seed
        seed = (seed * 6364136223846793005 + 1442695040888963407) & mask64
        hi = seed
        seed = (seed * 6364136223846793005 + 1442695040888963407) & mask64
        lo = seed
        return _hilo_to_u128(hi, lo)

    for _ in range(64):
        a, b, c = next_u128(), next_u128(), next_u128()
        ab_poly = gf128_mul_poly(a, b)
        ab_hilo = _hilo_to_u128(*gf128_mul_hilo(*_u128_to_hilo(a), *_u128_to_hilo(b)))
        if ab_poly != ab_hilo:
            raise RuntimeError("GF(2^128) PRNG poly vs hilo mismatch")
        if gf128_mul_poly(ab_poly, c) != gf128_mul_poly(a, gf128_mul_poly(b, c)):
            raise RuntimeError("GF(2^128) associativity failed")
        if gf128_mul_poly(a, b ^ c) != (gf128_mul_poly(a, b) ^ gf128_mul_poly(a, c)):
            raise RuntimeError("GF(2^128) distributivity failed")
        checked += 1

    return {
        "special_pairs_checked": len(special_vals) * len(special_vals),
        "prng_triples_checked": 64,
        "total_gf128_mul_checks": checked,
        "algebraic_laws_verified": ["identity", "zero", "commutativity", "associativity", "distributivity"],
    }


def ghash(h_bytes: bytes, data: bytes) -> bytes:
    h_hi, h_lo = _u128_to_hilo(int.from_bytes(h_bytes, "big"))
    y_hi, y_lo = 0, 0
    for off in range(0, len(data), 16):
        blk = data[off : off + 16]
        if len(blk) < 16:
            blk = blk + b"\x00" * (16 - len(blk))
        b_hi, b_lo = _u128_to_hilo(int.from_bytes(blk, "big"))
        y_hi, y_lo = gf128_mul_hilo(y_hi ^ b_hi, y_lo ^ b_lo, h_hi, h_lo)
    return _hilo_to_u128(y_hi, y_lo).to_bytes(16, "big")


def inc32(cb: bytes) -> bytes:
    ctr = (int.from_bytes(cb[12:16], "big") + 1) & 0xFFFFFFFF
    return cb[:12] + ctr.to_bytes(4, "big")


def gctr(key: bytes, icb: bytes, x: bytes) -> bytes:
    if not x:
        return b""
    cb = icb
    out = bytearray()
    for off in range(0, len(x), 16):
        chunk = x[off : off + 16]
        ks = aes256_encrypt_block(key, cb)
        out.extend(a ^ b for a, b in zip(chunk, ks[: len(chunk)], strict=True))
        cb = inc32(cb)
    return bytes(out)


def gcm_j0(h: bytes, iv: bytes) -> bytes:
    if len(iv) == GCM_IV96_BYTES:
        return iv + b"\x00\x00\x00\x01"
    s = (-len(iv)) % 16
    buf = iv + b"\x00" * (s + 8) + (len(iv) * 8).to_bytes(8, "big")
    return ghash(h, buf)


def gcm_seal(key: bytes, iv: bytes, aad: bytes, pt: bytes) -> tuple[bytes, bytes, bytes]:
    if len(iv) == 0:
        raise ValueError("SP 800-38D forbids empty IV")
    h = aes256_encrypt_block(key, b"\x00" * 16)
    j0 = gcm_j0(h, iv)
    ct = gctr(key, inc32(j0), pt)
    u = (-len(ct)) % 16
    v = (-len(aad)) % 16
    s_in = aad + b"\x00" * v + ct + b"\x00" * u + (len(aad) * 8).to_bytes(8, "big") + (len(ct) * 8).to_bytes(8, "big")
    tag = gctr(key, j0, ghash(h, s_in))
    return ct, tag, j0


def gcm_open(key: bytes, iv: bytes, aad: bytes, ct: bytes, tag: bytes) -> bytes | None:
    if len(iv) == 0 or len(tag) != GCM_TAG_BYTES:
        return None
    h = aes256_encrypt_block(key, b"\x00" * 16)
    j0 = gcm_j0(h, iv)
    u = (-len(ct)) % 16
    v = (-len(aad)) % 16
    s_in = aad + b"\x00" * v + ct + b"\x00" * u + (len(aad) * 8).to_bytes(8, "big") + (len(ct) * 8).to_bytes(8, "big")
    expected_tag = gctr(key, j0, ghash(h, s_in))
    diff = 0
    for a, b in zip(expected_tag, tag, strict=True):
        diff |= a ^ b
    if diff != 0:
        return None
    return gctr(key, inc32(j0), ct)


# ---------------------------------------------------------------------------
# Pure-Python RFC 8446 Section 5.2 / 5.3 / 5.4 TLS 1.3 Record Evaluator
# ---------------------------------------------------------------------------


def tls13_make_nonce(iv: bytes, seq: int) -> bytes:
    if len(iv) != GCM_IV96_BYTES or not (0 <= seq <= UINT64_MAX):
        raise ValueError("Invalid TLS 1.3 IV or sequence number")
    padded = b"\x00\x00\x00\x00" + struct.pack(">Q", seq)
    return bytes(a ^ b for a, b in zip(iv, padded, strict=True))


def tls13_record_protect(
    key: bytes,
    iv: bytes,
    seq: int,
    content: bytes,
    content_type: int,
    pad_len: int,
) -> tuple[bytes, bytes, bytes, int] | None:
    if (
        seq >= UINT64_MAX
        or content_type == 0
        or not (0 < content_type <= 0xFF)
        or pad_len < 0
        or len(content) > TLS13_MAX_PLAINTEXT_BYTES
    ):
        return None
    inner = content + bytes([content_type]) + (b"\x00" * pad_len)
    if len(inner) > TLS13_MAX_INNER_PLAINTEXT_BYTES:
        return None
    enc_len = len(inner) + GCM_TAG_BYTES
    if enc_len > TLS13_MAX_GCM_ENCRYPTED_RECORD_BYTES or enc_len > TLS13_MAX_CIPHERTEXT_BYTES:
        return None
    aad = bytes([TLS13_CONTENT_TYPE_APPDATA, TLS13_LEGACY_VER_HI, TLS13_LEGACY_VER_LO]) + struct.pack(">H", enc_len)
    nonce = tls13_make_nonce(iv, seq)
    ct, tag, _ = gcm_seal(key, nonce, aad, inner)
    return aad, nonce, ct + tag, seq + 1


def tls13_record_unprotect(
    key: bytes,
    iv: bytes,
    seq: int,
    aad: bytes,
    encrypted_record: bytes,
) -> tuple[bytes, int, int, int] | None:
    if seq >= UINT64_MAX:
        return None
    if (
        len(aad) != TLS13_RECORD_AAD_BYTES
        or len(encrypted_record) < GCM_TAG_BYTES + 1
        or len(encrypted_record) > TLS13_MAX_GCM_ENCRYPTED_RECORD_BYTES
        or len(encrypted_record) > TLS13_MAX_CIPHERTEXT_BYTES
    ):
        return None
    if aad[0] != TLS13_CONTENT_TYPE_APPDATA or aad[1] != TLS13_LEGACY_VER_HI or aad[2] != TLS13_LEGACY_VER_LO:
        return None
    declared_len = (aad[3] << 8) | aad[4]
    if declared_len != len(encrypted_record):
        return None
    nonce = tls13_make_nonce(iv, seq)
    ct = encrypted_record[:-GCM_TAG_BYTES]
    tag = encrypted_record[-GCM_TAG_BYTES:]
    inner = gcm_open(key, nonce, aad, ct, tag)
    if inner is None:
        return None
    # RFC 8446 Section 5.4: strip trailing zero padding; reject all-zero inner plaintext
    idx = len(inner) - 1
    while idx >= 0 and inner[idx] == 0:
        idx -= 1
    if idx < 0:
        return None
    content = inner[:idx]
    content_type = inner[idx]
    pad_len = len(inner) - 1 - idx
    return content, content_type, pad_len, seq + 1


# ---------------------------------------------------------------------------
# Manifest Provenance & Curated Vector Verification
# ---------------------------------------------------------------------------


def verify_manifest(case_dir: pathlib.Path) -> tuple[dict[str, Any], dict[str, Any]]:
    repo_root = case_dir.parent
    manifest_path = case_dir / "reference" / "NIST_SP800_38D_ACVP_MANIFEST.json"
    if not manifest_path.is_file():
        raise RuntimeError(f"Missing {manifest_path}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    acvp = manifest["upstream_sources"]["nist_acvp_server"]
    if acvp.get("commit_sha") != EXPECTED_ACVP_COMMIT:
        raise RuntimeError(f"Unexpected ACVP-Server commit: {acvp.get('commit_sha')}")
    raw_files: dict[str, Any] = acvp.get("raw_source_files", {})
    if len(raw_files) < 4:
        raise RuntimeError(f"Expected >= 4 pinned raw ACVP source files, got {len(raw_files)}")
    for name, meta in raw_files.items():
        if not isinstance(meta.get("sha256"), str) or len(meta["sha256"]) != 64:
            raise RuntimeError(f"Invalid SHA-256 for raw ACVP source {name}")
        if EXPECTED_ACVP_COMMIT not in str(meta.get("url", "")):
            raise RuntimeError(f"Raw ACVP URL for {name} does not pin commit {EXPECTED_ACVP_COMMIT}")
        if not isinstance(meta.get("bytes"), int) or meta["bytes"] <= 0:
            raise RuntimeError(f"Invalid byte count for raw ACVP source {name}")

    # Verify pinned sibling manifest SHA-256 and byte counts
    sibling_pins: dict[str, Any] = manifest.get("linked_sibling_manifests", {})
    required_siblings = (
        "aes128-case-study/reference/FOUNDATION_MANIFEST.json",
        "secp384r1-mlkem1024-case-study/reference/PROVENANCE_MANIFEST.json",
    )
    for rel in required_siblings:
        if rel not in sibling_pins:
            raise RuntimeError(f"Missing required sibling manifest pin: {rel}")
        target = repo_root / rel
        if not target.is_file():
            raise RuntimeError(f"Missing sibling manifest file on disk: {target}")
        actual_sha = sha256_file(target)
        actual_bytes = target.stat().st_size
        if actual_sha != sibling_pins[rel]["sha256"]:
            raise RuntimeError(
                f"Sibling manifest SHA-256 mismatch for {rel}: expected {sibling_pins[rel]['sha256']}, got {actual_sha}"
            )
        if actual_bytes != sibling_pins[rel]["bytes"]:
            raise RuntimeError(
                f"Sibling manifest size mismatch for {rel}: expected {sibling_pins[rel]['bytes']}, got {actual_bytes}"
            )

    # Cross-check TLS 1.3 0x1302 keys/IVs verbatim against Case Study #6 PROVENANCE_MANIFEST.json
    cs6_manifest = json.loads(
        (repo_root / "secp384r1-mlkem1024-case-study" / "reference" / "PROVENANCE_MANIFEST.json").read_text(
            encoding="utf-8"
        )
    )
    cs6_tv = cs6_manifest["golden_vectors"]["tls13_rfc8446_sha384_vec0"]
    pinned_keys = manifest["tls13_0x1302_derived_keys_from_case_study_6"]
    for field in (
        "client_hs_key",
        "client_hs_iv",
        "server_hs_key",
        "server_hs_iv",
        "client_app_key",
        "client_app_iv",
        "server_app_key",
        "server_app_iv",
    ):
        if pinned_keys.get(field) != cs6_tv.get(field):
            raise RuntimeError(f"TLS 1.3 0x1302 derived key/IV mismatch on {field} vs Case Study #6 manifest")

    counts = {
        "aes256_block_vectors": len(manifest["aes256_block_vectors"]),
        "gcm_seal_vectors": len(manifest["gcm_seal_vectors"]),
        "gcm_open_vectors": len(manifest["gcm_open_vectors"]),
        "tls13_record_vectors": len(manifest["tls13_record_vectors"]),
    }
    total = sum(counts.values())
    if total < EXPECTED_MIN_TOTAL_VECTORS:
        raise RuntimeError(f"Expected >= {EXPECTED_MIN_TOTAL_VECTORS} curated vectors, got {total}")
    if manifest.get("vector_counts", {}).get("total") != total:
        raise RuntimeError("Manifest vector_counts.total does not match actual curated vector count")

    info = {
        "manifest_sha256": sha256_file(manifest_path),
        "manifest_bytes": manifest_path.stat().st_size,
        "acvp_commit": EXPECTED_ACVP_COMMIT,
        "acvp_raw_source_files_pinned": len(raw_files),
        "sibling_manifests_verified": len(required_siblings),
        "tls13_cs6_keys_verified": True,
        "vector_counts": {**counts, "total": total},
    }
    return manifest, info


def eval_manifest_vectors(manifest: dict[str, Any]) -> dict[str, Any]:
    # (a) AES-256 block vectors
    block_passed = 0
    for vec in manifest["aes256_block_vectors"]:
        key = bytes.fromhex(vec["key"])
        pt = bytes.fromhex(vec["pt"])
        exp_ct = bytes.fromhex(vec["ct"])
        got_ct = aes256_encrypt_block(key, pt)
        if got_ct != exp_ct:
            raise RuntimeError(f"AES-256 encrypt mismatch on {vec['id']}: {got_ct.hex()} != {exp_ct.hex()}")
        got_pt = aes256_decrypt_block(key, got_ct)
        if got_pt != pt:
            raise RuntimeError(f"AES-256 decrypt round-trip mismatch on {vec['id']}")
        block_passed += 1

    # (b) AES-256-GCM seal vectors
    seal_passed = 0
    non96_count = 0
    inc32_wrap_verified = False
    for vec in manifest["gcm_seal_vectors"]:
        key = bytes.fromhex(vec["key"])
        iv = bytes.fromhex(vec["iv"])
        aad = bytes.fromhex(vec["aad"])
        pt = bytes.fromhex(vec["pt"])
        ct, tag, j0 = gcm_seal(key, iv, aad, pt)
        if ct.hex() != vec["ct"]:
            raise RuntimeError(f"GCM seal CT mismatch on {vec['id']}")
        if tag.hex() != vec["tag"]:
            raise RuntimeError(f"GCM seal tag mismatch on {vec['id']}")
        if "j0" in vec and j0.hex() != vec["j0"]:
            raise RuntimeError(f"GCM seal J0 mismatch on {vec['id']}")
        if len(iv) != GCM_IV96_BYTES:
            non96_count += 1
        if vec.get("tests_inc32_wraparound"):
            # Verify J0 ends in 0xFFFFFFFE and inc32 wraps preserving upper 96 bits
            if j0[12:16] != b"\xff\xff\xff\xfe":
                raise RuntimeError(f"Expected inc32 wraparound J0 counter 0xFFFFFFFE on {vec['id']}")
            cb1 = inc32(j0)
            cb2 = inc32(cb1)
            cb3 = inc32(cb2)
            if not (
                cb1[:12] == j0[:12]
                and cb1[12:16] == b"\xff\xff\xff\xff"
                and cb2[:12] == j0[:12]
                and cb2[12:16] == b"\x00\x00\x00\x00"
                and cb3[:12] == j0[:12]
                and cb3[12:16] == b"\x00\x00\x00\x01"
            ):
                raise RuntimeError(f"inc32 wraparound transition check failed on {vec['id']}")
            inc32_wrap_verified = True
        seal_passed += 1

    if non96_count < 2:
        raise RuntimeError(f"Expected >= 2 non-96-bit IV GCM vectors, found {non96_count}")
    if not inc32_wrap_verified:
        raise RuntimeError("Missing verified inc32 wraparound vector in gcm_seal_vectors")

    # (c) AES-256-GCM open vectors
    open_valid_passed = 0
    open_reject_passed = 0
    for vec in manifest["gcm_open_vectors"]:
        key = bytes.fromhex(vec["key"])
        iv = bytes.fromhex(vec["iv"])
        aad = bytes.fromhex(vec["aad"])
        ct = bytes.fromhex(vec["ct"])
        tag = bytes.fromhex(vec["tag"])
        got = gcm_open(key, iv, aad, ct, tag)
        if vec["expected_pass"]:
            if got is None or got.hex() != vec["expected_pt"]:
                raise RuntimeError(f"GCM open valid vector failed: {vec['id']}")
            open_valid_passed += 1
        else:
            if got is not None:
                raise RuntimeError(f"GCM open invalid vector unexpectedly accepted: {vec['id']}")
            open_reject_passed += 1

    if open_valid_passed < 1 or open_reject_passed < 4:
        raise RuntimeError("Insufficient valid/negative GCM open test coverage")

    # (d) RFC 8446 TLS 1.3 0x1302 record vectors
    tls_valid_passed = 0
    tls_reject_passed = 0
    all_zero_checked = False
    seq_exhaust_checked = False
    pinned_keys = manifest["tls13_0x1302_derived_keys_from_case_study_6"]
    for vec in manifest["tls13_record_vectors"]:
        key = bytes.fromhex(vec["key"])
        iv = bytes.fromhex(vec["iv"])
        if key.hex() != pinned_keys[vec["key_ref"]] or iv.hex() != pinned_keys[vec["iv_ref"]]:
            raise RuntimeError(f"TLS 1.3 vector {vec['id']} key/IV does not match pinned Case Study #6 key/IV")
        seq = int(vec["seq"])
        if vec["expected_pass"]:
            content = bytes.fromhex(vec["content"])
            ctype = int(vec["content_type"])
            pad_len = int(vec["pad_len"])
            prot = tls13_record_protect(key, iv, seq, content, ctype, pad_len)
            if prot is None:
                raise RuntimeError(f"TLS 1.3 protect failed on valid vector {vec['id']}")
            aad, nonce, enc_rec, next_seq = prot
            if (
                aad.hex() != vec["aad"]
                or nonce.hex() != vec["nonce"]
                or enc_rec.hex() != vec["encrypted_record"]
                or next_seq != vec["next_seq"]
            ):
                raise RuntimeError(f"TLS 1.3 protect output mismatch on {vec['id']}")
            unprot = tls13_record_unprotect(key, iv, seq, aad, enc_rec)
            if unprot is None:
                raise RuntimeError(f"TLS 1.3 unprotect failed on valid vector {vec['id']}")
            u_content, u_ctype, u_pad, u_next_seq = unprot
            if u_content != content or u_ctype != ctype or u_pad != pad_len or u_next_seq != vec["next_seq"]:
                raise RuntimeError(f"TLS 1.3 unprotect round-trip mismatch on {vec['id']}")
            tls_valid_passed += 1
        else:
            reason = vec.get("failure_reason")
            if reason == "all_zero_inner_plaintext":
                aad = bytes.fromhex(vec["aad"])
                enc_rec = bytes.fromhex(vec["encrypted_record"])
                # Confirm underlying GCM tag IS valid, then confirm TLS 1.3 unprotect rejects it
                nonce = tls13_make_nonce(iv, seq)
                raw_inner = gcm_open(key, nonce, aad, enc_rec[:-16], enc_rec[-16:])
                if raw_inner is None or any(b != 0 for b in raw_inner):
                    raise RuntimeError(f"All-zero inner plaintext witness invalid on {vec['id']}")
                if tls13_record_unprotect(key, iv, seq, aad, enc_rec) is not None:
                    raise RuntimeError(f"TLS 1.3 unprotect failed to reject all-zero inner plaintext on {vec['id']}")
                all_zero_checked = True
                tls_reject_passed += 1
            elif reason == "seq_exhausted":
                if seq != UINT64_MAX:
                    raise RuntimeError(f"Expected UINT64_MAX sequence number on {vec['id']}")
                if (
                    tls13_record_protect(
                        key,
                        iv,
                        seq,
                        bytes.fromhex(vec["content"]),
                        int(vec["content_type"]),
                        int(vec["pad_len"]),
                    )
                    is not None
                ):
                    raise RuntimeError(f"TLS 1.3 protect failed to reject UINT64_MAX on {vec['id']}")
                dummy_rec = b"\x00" * 21
                if tls13_record_unprotect(key, iv, seq, bytes.fromhex(vec["aad"]), dummy_rec) is not None:
                    raise RuntimeError(f"TLS 1.3 unprotect failed to reject UINT64_MAX on {vec['id']}")
                seq_exhaust_checked = True
                tls_reject_passed += 1
            else:
                raise RuntimeError(f"Unknown negative TLS 1.3 failure_reason: {reason}")

    if not (all_zero_checked and seq_exhaust_checked):
        raise RuntimeError("Missing required TLS 1.3 all-zero inner plaintext or seq exhaustion rejection check")

    return {
        "aes256_block_vectors_passed": block_passed,
        "gcm_seal_vectors_passed": seal_passed,
        "gcm_non96_iv_vectors_passed": non96_count,
        "gcm_inc32_wraparound_verified": inc32_wrap_verified,
        "gcm_open_valid_passed": open_valid_passed,
        "gcm_open_rejections_passed": open_reject_passed,
        "tls13_valid_records_passed": tls_valid_passed,
        "tls13_rejections_passed": tls_reject_passed,
    }


# ---------------------------------------------------------------------------
# 4-Way Synchronization & Hygiene Audit (Python / C99 / Closed ACSL / Rocq)
# ---------------------------------------------------------------------------


def extract_c_macro_int(text: str, name: str) -> int:
    m = re.search(rf"#define\s+{re.escape(name)}\s+\(?\s*(-?(?:0x[0-9a-fA-F]+|\d+))[uUlL]*\s*\)?", text)
    if not m:
        raise RuntimeError(f"Could not locate C macro {name}")
    return int(m.group(1), 0)


def _strip_c_comments(text: str) -> str:
    no_block = re.sub(r"/\*.*?\*/", " ", text, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", " ", no_block)


def _strip_rocq_comments(text: str) -> str:
    out: list[str] = []
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        if i + 1 < n and text[i : i + 2] == "(*":
            depth += 1
            i += 2
        elif depth > 0 and i + 1 < n and text[i : i + 2] == "*)":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def _extract_c_hex_array(text: str, name_pattern: str, expected_len: int) -> list[int] | None:
    m = re.search(
        rf"(?:static\s+)?const\s+uint8_t\s+(?:{name_pattern})\s*\[\s*(?:{expected_len}|[A-Za-z_][A-Za-z0-9_]*)\s*\]\s*=\s*\{{(.*?)\}}\s*;",
        text,
        re.DOTALL,
    )
    if not m:
        return None
    body = _strip_c_comments(m.group(1))
    vals = [int(tok, 0) for tok in re.findall(r"(0x[0-9a-fA-F]+|\d+)[uUlL]*", body)]
    if len(vals) != expected_len:
        raise RuntimeError(f"C array matching {name_pattern}: expected {expected_len} entries, got {len(vals)}")
    return vals


def _extract_acsl_tree(text: str, fn_pattern: str) -> tuple[str, list[int]] | None:
    m = re.search(
        rf"logic\s+integer\s+({fn_pattern})\s*\(\s*integer\s+([A-Za-z_][A-Za-z0-9_]*)\s*\)\s*=(.*?);",
        text,
        re.DOTALL,
    )
    if not m:
        return None
    fn_name, var, raw_expr = m.group(1), m.group(2), m.group(3)
    expr = re.sub(r"//[^\n]*", "", raw_expr)
    expr = re.sub(
        rf"^\s*\(\s*{re.escape(var)}\s*<\s*0\s*\|\|\s*{re.escape(var)}\s*>\s*255\s*\)\s*\?\s*0\s*:", "", expr
    ).strip()
    tokens = re.findall(r"0x[0-9a-fA-F]+|\d+|[A-Za-z_][A-Za-z0-9_]*|[()?:<]", expr)
    pos = 0

    def parse_node() -> Any:
        nonlocal pos
        if pos >= len(tokens):
            raise RuntimeError(f"Unexpected end of ACSL tree in {fn_name}")
        if tokens[pos] == "(":
            pos += 1
            if tokens[pos] != var or tokens[pos + 1] != "<":
                raise RuntimeError(f"Unexpected ACSL tree syntax in {fn_name} near {tokens[pos : pos + 4]}")
            mid = int(tokens[pos + 2], 0)
            pos += 3
            if tokens[pos] != "?":
                raise RuntimeError(f"Expected '?' in {fn_name}")
            pos += 1
            left = parse_node()
            if tokens[pos] != ":":
                raise RuntimeError(f"Expected ':' in {fn_name}")
            pos += 1
            right = parse_node()
            if tokens[pos] != ")":
                raise RuntimeError(f"Expected ')' in {fn_name}")
            pos += 1
            return (mid, left, right)
        val = int(tokens[pos], 0)
        pos += 1
        return val

    tree = parse_node()
    if pos != len(tokens):
        raise RuntimeError(f"Trailing tokens in ACSL tree {fn_name}: {tokens[pos : pos + 5]}")

    def eval_tree(node: Any, x: int) -> int:
        if isinstance(node, int):
            return node
        mid, left, right = node
        return eval_tree(left, x) if x < mid else eval_tree(right, x)

    return fn_name, [eval_tree(tree, x) for x in range(256)]


def _extract_rocq_byte_list(text: str, name_pattern: str, expected_len: int) -> tuple[str, list[int]] | None:
    m = re.search(
        rf"Definition\s+({name_pattern})\b[^\n]*?:=\s*\[(.*?)\]\s*\.",
        text,
        re.DOTALL,
    )
    if not m:
        return None
    name, body = m.group(1), _strip_rocq_comments(m.group(2))
    vals = [int(tok, 0) for tok in re.findall(r"0x[0-9a-fA-F]+|\b\d+\b", body)]
    if len(vals) != expected_len:
        raise RuntimeError(f"Rocq list {name}: expected {expected_len} entries, got {len(vals)}")
    return name, vals


def _extract_c_byte_array_exact(text: str, name: str) -> bytes:
    m = re.search(
        rf"(?:static\s+)?const\s+uint8_t\s+{re.escape(name)}\s*\[\s*\d+\s*\]\s*=\s*\{{(.*?)\}}\s*;",
        text,
        re.DOTALL,
    )
    if not m:
        raise RuntimeError(f"Could not locate C byte array {name}")
    body = _strip_c_comments(m.group(1))
    vals = [int(tok, 0) for tok in re.findall(r"(0x[0-9a-fA-F]+|\d+)[uUlL]*", body)]
    return bytes(vals)


def _audit_harness_vectors(case_dir: pathlib.Path, manifest: dict[str, Any]) -> dict[str, int]:
    """Cross-check all embedded byte arrays in KAT and fc-certc harnesses against the manifest."""
    kat_path = case_dir / "c" / "aes256_gcm_kat_harness.c"
    certc_path = case_dir / "c" / "aes256_gcm_certc_harness.c"
    kat_src = kat_path.read_text(encoding="utf-8")
    certc_src = certc_path.read_text(encoding="utf-8")

    # 1. KAT harness AES256_BLK_VECS[8]
    m_blk = re.search(
        r"static\s+const\s+aes256_blk_vec_t\s+AES256_BLK_VECS\s*\[\s*8\s*\]\s*=\s*\{(.*?)\n\};",
        kat_src,
        re.DOTALL,
    )
    if not m_blk:
        raise RuntimeError("Could not locate AES256_BLK_VECS[8] in c/aes256_gcm_kat_harness.c")
    blk_body = _strip_c_comments(m_blk.group(1))
    blk_vals = [int(tok, 0) for tok in re.findall(r"(0x[0-9a-fA-F]+|\d+)[uUlL]*", blk_body)]
    exp_blk_vecs = manifest["aes256_block_vectors"]
    if len(blk_vals) != len(exp_blk_vecs) * 64:
        raise RuntimeError(
            f"AES256_BLK_VECS byte count mismatch: got {len(blk_vals)}, expected {len(exp_blk_vecs) * 64}"
        )
    kat_arrays_checked = 0
    for idx, vec in enumerate(exp_blk_vecs):
        off = idx * 64
        got_k = bytes(blk_vals[off : off + 32]).hex()
        got_pt = bytes(blk_vals[off + 32 : off + 48]).hex()
        got_ct = bytes(blk_vals[off + 48 : off + 64]).hex()
        if got_k != vec["key"] or got_pt != vec["pt"] or got_ct != vec["ct"]:
            raise RuntimeError(f"KAT harness AES256_BLK_VECS[{idx}] mismatch vs manifest ({vec['id']})")
        kat_arrays_checked += 3

    # 2. KAT harness SEAL_0..12_*
    for idx, vec in enumerate(manifest["gcm_seal_vectors"]):
        for suffix, field in (
            ("KEY", "key"),
            ("IV", "iv"),
            ("J0", "j0"),
            ("AAD", "aad"),
            ("PT", "pt"),
            ("CT", "ct"),
            ("TAG", "tag"),
        ):
            arr_name = f"SEAL_{idx}_{suffix}"
            got = _extract_c_byte_array_exact(kat_src, arr_name)
            exp = bytes.fromhex(vec[field])
            if len(exp) == 0:
                if got != b"\x00":
                    raise RuntimeError(f"KAT harness {arr_name}: expected 1-byte zero placeholder for empty {field}")
            elif got != exp:
                raise RuntimeError(f"KAT harness {arr_name} mismatch vs manifest ({vec['id']}.{field})")
            kat_arrays_checked += 1

    # 3. KAT harness OPEN_0..6_*
    for idx, vec in enumerate(manifest["gcm_open_vectors"]):
        for suffix, field in (
            ("KEY", "key"),
            ("IV", "iv"),
            ("AAD", "aad"),
            ("CT", "ct"),
            ("TAG", "tag"),
            ("EXPECTED_PT", "expected_pt"),
        ):
            arr_name = f"OPEN_{idx}_{suffix}"
            got = _extract_c_byte_array_exact(kat_src, arr_name)
            exp = bytes.fromhex(vec[field])
            if len(exp) == 0:
                if got != b"\x00":
                    raise RuntimeError(f"KAT harness {arr_name}: expected 1-byte zero placeholder for empty {field}")
            elif got != exp:
                raise RuntimeError(f"KAT harness {arr_name} mismatch vs manifest ({vec['id']}.{field})")
            kat_arrays_checked += 1

    # 4. KAT harness TLS_0..5_*
    for idx, vec in enumerate(manifest["tls13_record_vectors"]):
        for suffix, field in (
            ("KEY", "key"),
            ("IV", "iv"),
            ("NONCE", "nonce"),
            ("AAD", "aad"),
            ("CONTENT", "content"),
            ("ENCRYPTED_RECORD", "encrypted_record"),
        ):
            arr_name = f"TLS_{idx}_{suffix}"
            got = _extract_c_byte_array_exact(kat_src, arr_name)
            exp = bytes.fromhex(vec[field])
            if len(exp) == 0:
                if got != b"\x00":
                    raise RuntimeError(f"KAT harness {arr_name}: expected 1-byte zero placeholder for empty {field}")
            elif got != exp:
                raise RuntimeError(f"KAT harness {arr_name} mismatch vs manifest ({vec['id']}.{field})")
            kat_arrays_checked += 1

    # 5. fc-certc harness VEC_* arrays
    blk_by_id = {v["id"]: v for v in manifest["aes256_block_vectors"]}
    seal_by_id = {v["id"]: v for v in manifest["gcm_seal_vectors"]}
    tls_by_id = {v["id"]: v for v in manifest["tls13_record_vectors"]}
    certc_checks: list[tuple[str, str]] = [
        ("VEC_FIPS197_C3_KEY", blk_by_id["fips197_app_c3"]["key"]),
        ("VEC_FIPS197_C3_PT", blk_by_id["fips197_app_c3"]["pt"]),
        ("VEC_FIPS197_C3_CT", blk_by_id["fips197_app_c3"]["ct"]),
        ("VEC_TC13_TAG", seal_by_id["mcgrew_viega_tc13_zero_empty"]["tag"]),
        ("VEC_XPN_KEY", seal_by_id["acvp_cavs256_xpn_aad16_pt16"]["key"]),
        ("VEC_XPN_IV", seal_by_id["acvp_cavs256_xpn_aad16_pt16"]["iv"]),
        ("VEC_XPN_AAD", seal_by_id["acvp_cavs256_xpn_aad16_pt16"]["aad"]),
        ("VEC_XPN_PT", seal_by_id["acvp_cavs256_xpn_aad16_pt16"]["pt"]),
        ("VEC_XPN_CT", seal_by_id["acvp_cavs256_xpn_aad16_pt16"]["ct"]),
        ("VEC_XPN_TAG", seal_by_id["acvp_cavs256_xpn_aad16_pt16"]["tag"]),
        ("VEC_TLS13_KEY", tls_by_id["tls13_client_app_seq0_unpadded"]["key"]),
        ("VEC_TLS13_IV", tls_by_id["tls13_client_app_seq0_unpadded"]["iv"]),
        ("VEC_TLS13_CONTENT", tls_by_id["tls13_client_app_seq0_unpadded"]["content"]),
        ("VEC_TLS13_AAD", tls_by_id["tls13_client_app_seq0_unpadded"]["aad"]),
        ("VEC_TLS13_ENC", tls_by_id["tls13_client_app_seq0_unpadded"]["encrypted_record"]),
        ("VEC_TLS13_ZERO_AAD", tls_by_id["tls13_reject_all_zero_inner_plaintext"]["aad"]),
        ("VEC_TLS13_ZERO_ENC", tls_by_id["tls13_reject_all_zero_inner_plaintext"]["encrypted_record"]),
    ]
    for arr_name, exp_hex in certc_checks:
        got = _extract_c_byte_array_exact(certc_src, arr_name)
        if got != bytes.fromhex(exp_hex):
            raise RuntimeError(f"fc-certc harness {arr_name} mismatch vs manifest")

    return {
        "kat_harness_arrays_verified": kat_arrays_checked,
        "certc_harness_arrays_verified": len(certc_checks),
    }


def audit_four_way_sync(case_dir: pathlib.Path, allow_partial: bool) -> dict[str, Any]:
    # 0. Zero solver cache files anywhere in case_dir
    bad_caches = [
        p.relative_to(case_dir).as_posix()
        for ext in ("*.lia.cache", "*.nia.cache", "*.nra.cache")
        for p in case_dir.rglob(ext)
    ]
    if bad_caches:
        raise RuntimeError(f"Forbidden Rocq cache files present: {bad_caches}")

    # 1. Always audit c/aes256_gcm_types.h
    types_path = case_dir / "c" / "aes256_gcm_types.h"
    if not types_path.is_file():
        raise RuntimeError(f"Missing {types_path}")
    types_src = types_path.read_text(encoding="utf-8")
    if "__uint128_t" in _strip_c_comments(types_src):
        raise RuntimeError("Forbidden __uint128_t usage in c/aes256_gcm_types.h")

    matched_macros: dict[str, int] = {}
    for macro, exp in LOCKED_C_MACROS.items():
        got = extract_c_macro_int(types_src, macro)
        if got != exp:
            raise RuntimeError(f"c/aes256_gcm_types.h macro mismatch for {macro}: expected {exp:#x}, got {got:#x}")
        matched_macros[macro] = got

    for td in REQUIRED_C_TYPEDEFS:
        if not re.search(rf"\}}\s*{re.escape(td)}\s*;", types_src):
            raise RuntimeError(f"c/aes256_gcm_types.h missing required typedef {td}")

    # 2. Discover Phase 2 C/ACSL and Rocq files
    c_dir = case_dir / "c"
    rocq_dir = case_dir / "rocq"
    spec_headers = sorted(c_dir.glob("*_spec.h")) if c_dir.is_dir() else []
    c_sources = sorted(c_dir.glob("*.c")) if c_dir.is_dir() else []
    rocq_files = sorted(rocq_dir.glob("*.v")) if rocq_dir.is_dir() else []

    if not allow_partial:
        if not spec_headers:
            raise RuntimeError("No Phase 2 ACSL spec headers (c/*_spec.h) found (pass --allow-partial in Phase 1)")
        if not c_sources:
            raise RuntimeError("No Phase 2 C implementation files (c/*.c) found (pass --allow-partial in Phase 1)")
        if not rocq_files:
            raise RuntimeError("No Phase 2 Rocq files (rocq/*.v) found (pass --allow-partial in Phase 1)")

    c_sbox_files: list[str] = []
    c_invsbox_files: list[str] = []
    c_rcon_files: list[str] = []
    c_gf128_r_files: list[str] = []
    acsl_sbox_files: list[str] = []
    acsl_invsbox_files: list[str] = []
    acsl_gfinv_files: list[str] = []
    acsl_gf128_r_files: list[str] = []
    rocq_sbox_files: list[str] = []
    rocq_invsbox_files: list[str] = []
    rocq_rcon_files: list[str] = []
    rocq_gf128_r_files: list[str] = []

    gf128_r_re = re.compile(r"0x[eE]100000000000000(?:[uUlL]*)?\b|\b16212958658533785600\b|\bGCM_GF128_R_HI\b")

    # Audit all C headers & sources
    acsl_forbidden_re = re.compile(r"\b(?:axiom|axiomatic|admit)\b")
    for path in [*spec_headers, *c_sources]:
        rel = path.relative_to(case_dir).as_posix()
        txt = path.read_text(encoding="utf-8")
        if "__uint128_t" in _strip_c_comments(txt):
            raise RuntimeError(f"Forbidden __uint128_t usage in {rel}")
        # Zero ACSL axiom/axiomatic/admit in both /*@ ... */ blocks and //@ line annotations
        for acsl_block in re.findall(r"/\*@(.*?)\*/", txt, flags=re.DOTALL):
            cleaned_acsl = re.sub(r"//[^\n]*", "", acsl_block)
            if acsl_forbidden_re.search(cleaned_acsl):
                raise RuntimeError(f"Forbidden ACSL axiom/axiomatic/admit in {rel}")
            if gf128_r_re.search(cleaned_acsl):
                if rel not in acsl_gf128_r_files:
                    acsl_gf128_r_files.append(rel)
        for line_acsl in re.findall(r"//@([^\n]*)", txt):
            if acsl_forbidden_re.search(line_acsl):
                raise RuntimeError(f"Forbidden single-line ACSL axiom/axiomatic/admit in {rel}")

        # ACSL lookup trees (if present)
        for pat, expected_tbl, acc in (
            (r"AES(?:256)?_SBox", AES_SBOX_TABLE, acsl_sbox_files),
            (r"AES(?:256)?_InvSBox", AES_INV_SBOX_TABLE, acsl_invsbox_files),
            (r"AES(?:256)?_GFInv", AES_GFINV_TABLE, acsl_gfinv_files),
        ):
            parsed = _extract_acsl_tree(txt, pat)
            if parsed is not None:
                fn_name, tbl = parsed
                if tbl != expected_tbl:
                    raise RuntimeError(f"ACSL table mismatch for {fn_name} in {rel}")
                acc.append(f"{rel}:{fn_name}")

        # C byte arrays (if present)
        sb = _extract_c_hex_array(txt, r"(?:CERTC_)?AES(?:256)?_SBOX", 256)
        if sb is not None:
            if sb != AES_SBOX_TABLE:
                raise RuntimeError(f"C S-Box mismatch in {rel}")
            c_sbox_files.append(rel)
        isb = _extract_c_hex_array(txt, r"(?:CERTC_)?AES(?:256)?_INV_SBOX", 256)
        if isb is not None:
            if isb != AES_INV_SBOX_TABLE:
                raise RuntimeError(f"C InvSBox mismatch in {rel}")
            c_invsbox_files.append(rel)
        rc7 = _extract_c_hex_array(txt, r"(?:CERTC_)?AES(?:256)?_RCON(?:7)?", 7)
        if rc7 is not None:
            if rc7 != EXPECTED_RCON_AES256:
                raise RuntimeError(f"C AES-256 Rcon mismatch in {rel}")
            c_rcon_files.append(rel)
        if path.suffix == ".c" and gf128_r_re.search(_strip_c_comments(txt)):
            c_gf128_r_files.append(rel)

    # Audit all Rocq files (no line-start anchor; catch anywhere outside comments)
    forbidden_rocq_re = re.compile(r"\b(?:Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures)\b")
    rocq_tls13_limits_verified = False
    for path in rocq_files:
        rel = path.relative_to(case_dir).as_posix()
        txt = path.read_text(encoding="utf-8")
        stripped = _strip_rocq_comments(txt)
        m_bad = forbidden_rocq_re.search(stripped)
        if m_bad:
            raise RuntimeError(f"Forbidden Rocq declaration ({m_bad.group(0).strip()}) in {rel}")
        if path.name == "Aes256GcmSpec.v":
            for def_name, exp_val in (
                ("tls13_max_plaintext_bytes", TLS13_MAX_PLAINTEXT_BYTES),
                ("tls13_max_inner_plaintext_bytes", TLS13_MAX_INNER_PLAINTEXT_BYTES),
                ("tls13_max_ciphertext_bytes", TLS13_MAX_CIPHERTEXT_BYTES),
            ):
                m_lim = re.search(rf"Definition\s+{def_name}\s*:\s*nat\s*:=\s*(\d+)%nat\s*\.", stripped)
                if not m_lim or int(m_lim.group(1)) != exp_val:
                    raise RuntimeError(
                        f"Rocq RFC 8446 record limit mismatch for {def_name} in {rel}: expected {exp_val}"
                    )
            rocq_tls13_limits_verified = True

        sb_r = _extract_rocq_byte_list(stripped, r"(?:aes(?:256)?_)?sbox_bytes", 256)
        if sb_r is not None:
            if sb_r[1] != AES_SBOX_TABLE:
                raise RuntimeError(f"Rocq S-Box mismatch ({sb_r[0]}) in {rel}")
            rocq_sbox_files.append(f"{rel}:{sb_r[0]}")
        isb_r = _extract_rocq_byte_list(stripped, r"(?:aes(?:256)?_)?inv_sbox_bytes", 256)
        if isb_r is not None:
            if isb_r[1] != AES_INV_SBOX_TABLE:
                raise RuntimeError(f"Rocq InvSBox mismatch ({isb_r[0]}) in {rel}")
            rocq_invsbox_files.append(f"{rel}:{isb_r[0]}")
        rc_r = _extract_rocq_byte_list(stripped, r"(?:aes256_)?rcon(?:_7|7)?", 7)
        if rc_r is not None:
            if rc_r[1] != EXPECTED_RCON_AES256:
                raise RuntimeError(f"Rocq AES-256 Rcon mismatch ({rc_r[0]}) in {rel}")
            rocq_rcon_files.append(f"{rel}:{rc_r[0]}")
        if gf128_r_re.search(stripped):
            rocq_gf128_r_files.append(rel)

    harness_vectors_info: dict[str, int] = {"kat_harness_arrays_verified": 0, "certc_harness_arrays_verified": 0}
    if not allow_partial:
        if not c_sbox_files:
            raise RuntimeError("Strict 4-way sync: no C S-Box array verified in c/*.c")
        if not acsl_sbox_files:
            raise RuntimeError("Strict 4-way sync: no ACSL S-Box logic function verified in c/*_spec.h")
        if not rocq_sbox_files:
            raise RuntimeError("Strict 4-way sync: no Rocq S-Box list verified in rocq/*.v")
        if not c_gf128_r_files:
            raise RuntimeError("Strict 4-way sync: GF(2^128) constant 0xE100000000000000 not found in c/*.c")
        if not acsl_gf128_r_files:
            raise RuntimeError("Strict 4-way sync: GF(2^128) constant 0xE100000000000000 not found in ACSL blocks")
        if not rocq_gf128_r_files:
            raise RuntimeError("Strict 4-way sync: GF(2^128) constant 0xE100000000000000 not found in rocq/*.v")
        if not rocq_tls13_limits_verified:
            raise RuntimeError("Strict 4-way sync: RFC 8446 record limits not verified in rocq/Aes256GcmSpec.v")
        manifest_path = case_dir / "reference" / "NIST_SP800_38D_ACVP_MANIFEST.json"
        manifest_data = json.loads(manifest_path.read_text(encoding="utf-8"))
        harness_vectors_info = _audit_harness_vectors(case_dir, manifest_data)

    return {
        "status": "passed_partial" if allow_partial else "passed",
        "types_header_macros_matched": matched_macros,
        "types_header_typedefs_matched": list(REQUIRED_C_TYPEDEFS),
        "spec_headers_audited": [p.relative_to(case_dir).as_posix() for p in spec_headers],
        "c_sources_audited": [p.relative_to(case_dir).as_posix() for p in c_sources],
        "rocq_files_audited": [p.relative_to(case_dir).as_posix() for p in rocq_files],
        "c_sbox_synced": c_sbox_files,
        "c_invsbox_synced": c_invsbox_files,
        "c_rcon_synced": c_rcon_files,
        "c_gf128_r_synced": c_gf128_r_files,
        "acsl_sbox_synced": acsl_sbox_files,
        "acsl_invsbox_synced": acsl_invsbox_files,
        "acsl_gfinv_synced": acsl_gfinv_files,
        "acsl_gf128_r_synced": acsl_gf128_r_files,
        "rocq_sbox_synced": rocq_sbox_files,
        "rocq_invsbox_synced": rocq_invsbox_files,
        "rocq_rcon_synced": rocq_rcon_files,
        "rocq_gf128_r_synced": rocq_gf128_r_files,
        "rocq_tls13_limits_verified": rocq_tls13_limits_verified,
        "harness_vectors_synced": harness_vectors_info,
        "zero_uint128_verified": True,
        "zero_acsl_axioms_verified": True,
        "zero_rocq_admitted_or_axioms_verified": True,
        "zero_solver_caches_verified": True,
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
    excluded_suffixes = (".pyc", ".lia.cache", ".nia.cache", ".nra.cache")
    seen: set[pathlib.Path] = set()
    for pat in patterns:
        for p in sorted(case_dir.glob(pat)):
            if not p.is_file() or p.name == "SHA256SUMS.json" or p in seen:
                continue
            if "__pycache__" in p.parts or any(p.name.endswith(ext) for ext in excluded_suffixes):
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
    # Fail closed if any unpinned file exists under the governed directories
    governed_dirs = ("c", "rocq", "scripts", "reference", "wp_scripts", "reports")
    excluded_suffixes = (".pyc", ".lia.cache", ".nia.cache", ".nra.cache")
    for dname in governed_dirs:
        dpath = case_dir / dname
        if not dpath.is_dir():
            continue
        for p in sorted(dpath.rglob("*")):
            if not p.is_file() or p.name == "SHA256SUMS.json":
                continue
            if "__pycache__" in p.parts or any(p.name.endswith(ext) for ext in excluded_suffixes):
                continue
            rel = p.relative_to(case_dir).as_posix()
            if rel not in files:
                mismatches.append(f"unpinned:{rel}")
    if mismatches:
        raise RuntimeError(f"SHA256SUMS verification failed: {mismatches[:10]}")
    return {"verified_files": len(files), "status": "passed"}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="4-way FIPS 197 / SP 800-38D / RFC 8446 / ACSL / C99 / Rocq sync & pure-Python AES-256-GCM audit."
    )
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--write-sums", action="store_true", help="Write reports/SHA256SUMS.json")
    parser.add_argument("--verify-sums", action="store_true", help="Verify reports/SHA256SUMS.json")
    parser.add_argument(
        "--allow-partial",
        action="store_true",
        help="Allow missing Phase 2 C/ACSL/Rocq files (for Phase 1 foundation verification).",
    )
    args = parser.parse_args(argv)

    case_dir = pathlib.Path(__file__).resolve().parent.parent
    sbox_info = verify_sbox_algebraic()
    gf128_info = verify_gf128_equivalence()
    manifest_data, manifest_info = verify_manifest(case_dir)
    eval_info = eval_manifest_vectors(manifest_data)
    sync_info = audit_four_way_sync(case_dir, allow_partial=args.allow_partial)

    sums_info: dict[str, Any] | None = None
    if args.verify_sums:
        sums_info = verify_sha256sums(case_dir)

    report = {
        "status": "passed",
        "allow_partial": args.allow_partial,
        "sbox_algebraic": sbox_info,
        "gf128_equivalence": gf128_info,
        "manifest_provenance": manifest_info,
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

    mode = "PARTIAL" if args.allow_partial else "FULL"
    vc = manifest_info["vector_counts"]
    print(
        f"[spec-sync] PASSED ({mode}): SBox/InvSBox 256/256 algebraic OK, "
        f"GF(2^128) poly==hilo OK ({gf128_info['total_gf128_mul_checks']} checks), "
        f"ACVP {manifest_info['acvp_commit'][:8]} ({manifest_info['acvp_raw_source_files_pinned']} raw pins, "
        f"{manifest_info['sibling_manifests_verified']} sibling manifests), "
        f"vectors={vc['total']} (block={vc['aes256_block_vectors']}, seal={vc['gcm_seal_vectors']}, "
        f"open={vc['gcm_open_vectors']}, tls13={vc['tls13_record_vectors']}), "
        f"inc32 wraparound + TLS 1.3 0x1302 rejections OK."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
