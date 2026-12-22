#!/usr/bin/env python3
"""Independent 4-way specification-sync auditor and pure-Python CCSDS 131/132/133 evaluator.

Audits:
  1. CCSDS_131_133_MANIFEST.json integrity (pinned ka9q/libfec & nasa/cFE commits,
     algebraic constants, differential oracle parity record, and 24 curated vectors).
  2. Exhaustive algebraic verification:
     - Full 256x256 GF(2^8) mod 0x187 field laws and x^254 multiplicative inverse.
     - Berlekamp dual-basis bijection (tal / tal1) and exact trace-orthogonality
       Tr(l_j * (alpha^117)^m) = delta_{j,m} for all 0 <= j, m <= 7.
     - Palindromic RS(255,223) generator polynomial g(x) (33 coefficients, 17 unique
       symmetric leaves) with roots alpha^{11*j} for j = 112..143.
     - CRC-16-CCITT (0x1021, init 0xFFFF) standard check "123456789" == 0x29B1.
     - CCSDS 131.0-B-5 Section 10 PRNG (x^8+x^7+x^5+x^3+1, init 0xFF) first 8 bytes
       FF 48 0E C0 9A 0D 70 BC and exact period 255.
  3. 4-way constant synchronization across Manifest/Python, C99, ACSL, and Rocq 9.2
     (skipped with --eval-only during Phase 1 before C/ACSL/Rocq modules are authored).
  4. Direct Python evaluation of all 24 manifest vectors covering conventional &
     dual-basis RS(255,223) encode/decode, shortened virtual fill Q, interleaving I=1..5,
     Space Packet headers, TM Transfer Frames with FECF, and end-to-end CADU TX/RX.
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
# Locked CCSDS 131.0-B-5 / 132.0-B-3 / 133.0-B-2 Constants
# ---------------------------------------------------------------------------

CCSDS_GF_POLY_FULL = 0x187
CCSDS_GF_POLY = 0x87
CCSDS_GF_ALPHA = 0x02
CCSDS_RS_N = 255
CCSDS_RS_K = 223
CCSDS_RS_PARITY = 32
CCSDS_RS_T = 16
CCSDS_RS_FCR = 112
CCSDS_RS_PRIM = 11
CCSDS_RS_IPRIM = 116
CCSDS_RS_BETA = 0xAD  # alpha^11 mod 0x187
CCSDS_RS_GAMMA = 0x4D  # alpha^117 mod 0x187
CCSDS_RS_MAX_INTERLEAVE = 5
CCSDS_RS_MAX_PAD = 222
CCSDS_RS_GEN_LEAVES = 17

CCSDS_ASM_U32 = 0x1ACFFC1D
CCSDS_ASM_BYTES = 4
CCSDS_CRC16_POLY = 0x1021
CCSDS_CRC16_INIT = 0xFFFF
CCSDS_PRNG_INIT = 0xFF

CCSDS_SPP_HDR_BYTES = 6
CCSDS_TM_HDR_BYTES = 6
CCSDS_TM_FECF_BYTES = 2
CCSDS_TM_FRAME_BYTES = 223
CCSDS_TM_DATA_BYTES = 215
CCSDS_MAX_CADU_BYTES = 1279

# Berlekamp dual-basis linear transform vectors (matching ka9q/libfec gen_ccsds_tal.c):
#   TAL_CONV_TO_DUAL[j] = Taltab[1 << (7 - j)]  (conventional -> dual basis)
#   TAL1_DUAL_TO_CONV[j] = Tal1tab[1 << (7 - j)] = l_j  (dual -> conventional basis)
TAL_CONV_TO_DUAL = [0x8D, 0xEF, 0xEC, 0x86, 0xFA, 0x99, 0xAF, 0x7B]
TAL1_DUAL_TO_CONV = [0xC5, 0x42, 0x2E, 0xFD, 0xF0, 0x79, 0xAC, 0xCC]

# Palindromic RS(255,223) generator polynomial g(x) = sum_{i=0}^{32} g_i x^i
RS_GEN_LEAVES = [
    0x01,
    0x5B,
    0x7F,
    0x56,
    0x10,
    0x1E,
    0x0D,
    0xEB,
    0x61,
    0xA5,
    0x08,
    0x2A,
    0x36,
    0x56,
    0xAB,
    0x20,
    0x71,
]
RS_GEN_POLY = RS_GEN_LEAVES + RS_GEN_LEAVES[-2::-1]

EXPECTED_PRNG_FIRST8 = [0xFF, 0x48, 0x0E, 0xC0, 0x9A, 0x0D, 0x70, 0xBC]
EXPECTED_CRC16_CHECK = 0x29B1


# ---------------------------------------------------------------------------
# Pure-Python GF(2^8) mod 0x187 & Berlekamp Dual-Basis Primitives
# ---------------------------------------------------------------------------


def gf_xtime(x: int) -> int:
    return ((x << 1) & 0xFF) ^ (CCSDS_GF_POLY if (x & 0x80) != 0 else 0)


def gf_mul(a: int, b: int) -> int:
    acc = a if ((b >> 7) & 1) != 0 else 0
    for bit in range(6, -1, -1):
        acc = gf_xtime(acc) ^ (a if ((b >> bit) & 1) != 0 else 0)
    return acc


def gf_pow(a: int, e: int) -> int:
    res = 1
    base = a & 0xFF
    exp = e
    while exp > 0:
        if (exp & 1) != 0:
            res = gf_mul(res, base)
        base = gf_mul(base, base)
        exp >>= 1
    return res


def gf_inv(x: int) -> int:
    """Multiplicative inverse in GF(2^8) via addition chain for x^254 (0 -> 0)."""
    x2 = gf_mul(x, x)
    x3 = gf_mul(x2, x)
    x6 = gf_mul(x3, x3)
    x12 = gf_mul(x6, x6)
    x14 = gf_mul(x12, x2)
    x15 = gf_mul(x14, x)
    x30 = gf_mul(x15, x15)
    x60 = gf_mul(x30, x30)
    x120 = gf_mul(x60, x60)
    x240 = gf_mul(x120, x120)
    return gf_mul(x240, x14)


def gf_trace(x: int) -> int:
    t = 0
    cur = x & 0xFF
    for _ in range(8):
        t ^= cur
        cur = gf_mul(cur, cur)
    return t


def conv_to_dual(u: int) -> int:
    """Convert conventional-basis GF(2^8) byte to CCSDS Berlekamp dual basis (Taltab)."""
    out = 0
    for j in range(8):
        if ((u >> (7 - j)) & 1) != 0:
            out ^= TAL_CONV_TO_DUAL[j]
    return out


def dual_to_conv(z: int) -> int:
    """Convert CCSDS Berlekamp dual-basis byte to conventional GF(2^8) basis (Tal1tab)."""
    out = 0
    for j in range(8):
        if ((z >> (7 - j)) & 1) != 0:
            out ^= TAL1_DUAL_TO_CONV[j]
    return out


def _build_gf_tables() -> tuple[list[int], list[int], list[int], list[int]]:
    alpha_to = [0] * 256
    index_of = [0] * 256
    sr = 1
    for i in range(255):
        alpha_to[i] = sr
        index_of[sr] = i
        sr = gf_xtime(sr)
    alpha_to[255] = 0
    index_of[0] = 255
    taltab = [conv_to_dual(i) for i in range(256)]
    tal1tab = [dual_to_conv(i) for i in range(256)]
    return alpha_to, index_of, taltab, tal1tab


GF_ALPHA_TO, GF_INDEX_OF, TALTAB, TAL1TAB = _build_gf_tables()


def compute_generator_poly() -> list[int]:
    poly = [1]
    for j in range(CCSDS_RS_FCR, CCSDS_RS_FCR + CCSDS_RS_PARITY):
        root = GF_ALPHA_TO[(CCSDS_RS_PRIM * j) % 255]
        nxt = [0] * (len(poly) + 1)
        for idx, coeff in enumerate(poly):
            nxt[idx + 1] ^= coeff
            nxt[idx] ^= gf_mul(coeff, root)
        poly = nxt
    return poly


# ---------------------------------------------------------------------------
# Pure-Python RS(255,223) Codec (Conventional, Dual-Basis, Virtual Fill, Interleave)
# ---------------------------------------------------------------------------


def rs_encode_conv(data: list[int] | bytes, pad: int = 0) -> list[int]:
    """Systematic conventional-basis RS(255,223) encoder with virtual fill Q=pad."""
    if pad < 0 or pad > CCSDS_RS_MAX_PAD:
        raise ValueError(f"pad out of range [0, {CCSDS_RS_MAX_PAD}]: {pad}")
    expected_len = CCSDS_RS_K - pad
    if len(data) != expected_len:
        raise ValueError(f"data length {len(data)} != K - pad ({expected_len})")

    parity = [0] * CCSDS_RS_PARITY
    for sym in data:
        fb = (sym & 0xFF) ^ parity[0]
        for j in range(CCSDS_RS_PARITY - 1):
            parity[j] = parity[j + 1] ^ gf_mul(fb, RS_GEN_POLY[CCSDS_RS_PARITY - 1 - j])
        parity[CCSDS_RS_PARITY - 1] = gf_mul(fb, RS_GEN_POLY[0])
    return parity


def rs_encode_dual(data: list[int] | bytes, pad: int = 0) -> list[int]:
    """Systematic CCSDS Berlekamp dual-basis RS(255,223) encoder with virtual fill Q=pad."""
    conv_data = [TAL1TAB[b & 0xFF] for b in data]
    conv_parity = rs_encode_conv(conv_data, pad=pad)
    return [TALTAB[p] for p in conv_parity]


def rs_syndromes_conv(cw: list[int] | bytes, pad: int = 0) -> list[int]:
    """Compute the 32 conventional-basis syndromes S_i = cw(alpha^{11*(112+i)})."""
    if pad < 0 or pad > CCSDS_RS_MAX_PAD:
        raise ValueError(f"pad out of range [0, {CCSDS_RS_MAX_PAD}]: {pad}")
    expected_len = CCSDS_RS_N - pad
    if len(cw) != expected_len:
        raise ValueError(f"codeword length {len(cw)} != N - pad ({expected_len})")

    synd = [0] * CCSDS_RS_PARITY
    for i in range(CCSDS_RS_PARITY):
        root = GF_ALPHA_TO[(CCSDS_RS_PRIM * (CCSDS_RS_FCR + i)) % 255]
        acc = 0
        for sym in cw:
            acc = gf_mul(acc, root) ^ (sym & 0xFF)
        synd[i] = acc
    return synd


def rs_decode_conv(cw: list[int] | bytes, pad: int = 0) -> tuple[int, list[int]]:
    """Decode a conventional-basis RS(255,223) codeword (length 255 - pad).

    Returns (err_count, corrected_cw). On uncorrectable errors, returns (-1, list(cw)).
    """
    orig = [b & 0xFF for b in cw]
    synd = rs_syndromes_conv(orig, pad=pad)
    if all(s == 0 for s in synd):
        return 0, orig

    # Berlekamp-Massey algorithm (polynomial form)
    lam = [1] + [0] * CCSDS_RS_PARITY
    b_poly = [1] + [0] * CCSDS_RS_PARITY
    el = 0
    for r in range(1, CCSDS_RS_PARITY + 1):
        discr = 0
        for i in range(r):
            if lam[i] != 0 and synd[r - 1 - i] != 0:
                discr ^= gf_mul(lam[i], synd[r - 1 - i])
        if discr == 0:
            b_poly = [0] + b_poly[:CCSDS_RS_PARITY]
        else:
            t_poly = [lam[0]] + [lam[i + 1] ^ gf_mul(discr, b_poly[i]) for i in range(CCSDS_RS_PARITY)]
            if 2 * el <= r - 1:
                el = r - el
                inv_d = gf_inv(discr)
                b_poly = [gf_mul(c, inv_d) for c in lam]
            else:
                b_poly = [0] + b_poly[:CCSDS_RS_PARITY]
            lam = t_poly

    deg_lam = 0
    for i in range(CCSDS_RS_PARITY + 1):
        if lam[i] != 0:
            deg_lam = i
    if el > CCSDS_RS_T or deg_lam == 0 or deg_lam > CCSDS_RS_T:
        return -1, orig

    # Chien search over active symbol positions pos in [pad, 254]
    roots: list[tuple[int, int]] = []
    for pos in range(pad, CCSDS_RS_N):
        power = CCSDS_RS_N - 1 - pos
        x_inv_exp = (255 - ((CCSDS_RS_PRIM * power) % 255)) % 255
        x_inv = GF_ALPHA_TO[x_inv_exp]
        val = 0
        x_pow = 1
        for j in range(deg_lam + 1):
            val ^= gf_mul(lam[j], x_pow)
            x_pow = gf_mul(x_pow, x_inv)
        if val == 0:
            roots.append((pos, x_inv))

    if len(roots) != deg_lam:
        return -1, orig

    # Error evaluator polynomial omega(x) = S(x) * lambda(x) mod x^{deg_lam}
    omega = [0] * deg_lam
    for i in range(deg_lam):
        acc = 0
        for j in range(i + 1):
            acc ^= gf_mul(synd[i - j], lam[j])
        omega[i] = acc

    # Forney error magnitudes
    out = list(orig)
    for pos, x_inv in roots:
        num1 = 0
        x_pow = 1
        for i in range(deg_lam):
            num1 ^= gf_mul(omega[i], x_pow)
            x_pow = gf_mul(x_pow, x_inv)
        num2 = gf_pow(x_inv, CCSDS_RS_FCR - 1)
        den = 0
        x_sq = gf_mul(x_inv, x_inv)
        x_even = 1
        for i in range(0, deg_lam, 2):
            den ^= gf_mul(lam[i + 1], x_even)
            x_even = gf_mul(x_even, x_sq)
        if den == 0:
            return -1, orig
        err_mag = gf_mul(gf_mul(num1, num2), gf_inv(den))
        out[pos - pad] ^= err_mag

    # Mandatory post-correction zero-syndrome re-check
    if any(s != 0 for s in rs_syndromes_conv(out, pad=pad)):
        return -1, orig

    return deg_lam, out


def rs_decode_dual(cw: list[int] | bytes, pad: int = 0) -> tuple[int, list[int]]:
    """Decode a Berlekamp dual-basis RS(255,223) codeword (length 255 - pad)."""
    orig = [b & 0xFF for b in cw]
    conv_cw = [TAL1TAB[b] for b in orig]
    err_cnt, corr_conv = rs_decode_conv(conv_cw, pad=pad)
    if err_cnt < 0:
        return -1, orig
    return err_cnt, [TALTAB[b] for b in corr_conv]


def rs_interleave_encode(frame: list[int] | bytes, interleave: int, dual_basis: bool = True) -> list[int]:
    """Encode and symbol-interleave a single (223*I)-byte Transfer Frame per CCSDS 131.0-B-5 Fig. 4-1/4-2."""
    if interleave < 1 or interleave > CCSDS_RS_MAX_INTERLEAVE:
        raise ValueError(f"interleave depth out of range 1..5: {interleave}")
    info_len = CCSDS_RS_K * interleave
    if len(frame) != info_len:
        raise ValueError(f"frame length {len(frame)} != {info_len}")

    raw_frame = [b & 0xFF for b in frame]
    codeblock = list(raw_frame) + [0] * (CCSDS_RS_PARITY * interleave)
    for f_idx in range(interleave):
        msg = [raw_frame[pos * interleave + f_idx] for pos in range(CCSDS_RS_K)]
        parity = rs_encode_dual(msg, pad=0) if dual_basis else rs_encode_conv(msg, pad=0)
        for p_idx in range(CCSDS_RS_PARITY):
            codeblock[(CCSDS_RS_K + p_idx) * interleave + f_idx] = parity[p_idx]
    return codeblock


def rs_deinterleave_decode(
    codeblock: list[int] | bytes, interleave: int, dual_basis: bool = True
) -> tuple[int, list[int]]:
    """De-interleave and RS-decode a 255*I codeblock into a single (223*I)-byte Transfer Frame."""
    if interleave < 1 or interleave > CCSDS_RS_MAX_INTERLEAVE:
        raise ValueError(f"interleave depth out of range 1..5: {interleave}")
    if len(codeblock) != CCSDS_RS_N * interleave:
        raise ValueError(f"codeblock length {len(codeblock)} != {CCSDS_RS_N * interleave}")

    total_errors = 0
    frame = [0] * (CCSDS_RS_K * interleave)
    for f_idx in range(interleave):
        cw = [codeblock[pos * interleave + f_idx] & 0xFF for pos in range(CCSDS_RS_N)]
        err_cnt, corr = rs_decode_dual(cw, pad=0) if dual_basis else rs_decode_conv(cw, pad=0)
        if err_cnt < 0:
            return -1, []
        total_errors += err_cnt
        for pos in range(CCSDS_RS_K):
            frame[pos * interleave + f_idx] = corr[pos]
    return total_errors, frame


# ---------------------------------------------------------------------------
# CCSDS 131.0-B-5 CRC-16-CCITT, Section 10 PRNG, 133.0-B-2 SPP, 132.0-B-3 TM, CADU
# ---------------------------------------------------------------------------


def crc16_ccitt(data: list[int] | bytes) -> int:
    crc = CCSDS_CRC16_INIT
    for b in data:
        crc ^= (b & 0xFF) << 8
        for _ in range(8):
            if (crc & 0x8000) != 0:
                crc = ((crc << 1) ^ CCSDS_CRC16_POLY) & 0xFFFF
            else:
                crc = (crc << 1) & 0xFFFF
    return crc


def ccsds_prng_bytes(length: int) -> list[int]:
    """CCSDS 131.0-B-5 Section 10 pseudo-randomizer sequence (x^8+x^7+x^5+x^3+1, init 0xFF)."""
    state = CCSDS_PRNG_INIT
    out: list[int] = []
    for _ in range(length):
        byte_val = 0
        for _ in range(8):
            out_bit = state & 1
            byte_val = (byte_val << 1) | out_bit
            fb = ((state >> 0) ^ (state >> 3) ^ (state >> 5) ^ (state >> 7)) & 1
            state = (state >> 1) | (fb << 7)
        out.append(byte_val)
    return out


def ccsds_randomize(data: list[int] | bytes) -> list[int]:
    seq = ccsds_prng_bytes(len(data))
    return [(b & 0xFF) ^ p for b, p in zip(data, seq, strict=True)]


def spp_pack_hdr(hdr: dict[str, int]) -> list[int]:
    word0 = (
        ((hdr["version"] & 0x07) << 13)
        | ((hdr["type"] & 0x01) << 12)
        | ((hdr["sec_hdr_flag"] & 0x01) << 11)
        | (hdr["apid"] & 0x07FF)
    )
    word1 = ((hdr["seq_flags"] & 0x03) << 14) | (hdr["seq_count"] & 0x3FFF)
    word2 = hdr["data_len"] & 0xFFFF
    return [
        (word0 >> 8) & 0xFF,
        word0 & 0xFF,
        (word1 >> 8) & 0xFF,
        word1 & 0xFF,
        (word2 >> 8) & 0xFF,
        word2 & 0xFF,
    ]


def spp_unpack_hdr(buf: list[int] | bytes) -> dict[str, int]:
    if len(buf) < CCSDS_SPP_HDR_BYTES:
        raise ValueError("SPP header requires 6 bytes")
    word0 = ((buf[0] & 0xFF) << 8) | (buf[1] & 0xFF)
    word1 = ((buf[2] & 0xFF) << 8) | (buf[3] & 0xFF)
    word2 = ((buf[4] & 0xFF) << 8) | (buf[5] & 0xFF)
    return {
        "version": (word0 >> 13) & 0x07,
        "type": (word0 >> 12) & 0x01,
        "sec_hdr_flag": (word0 >> 11) & 0x01,
        "apid": word0 & 0x07FF,
        "seq_flags": (word1 >> 14) & 0x03,
        "seq_count": word1 & 0x3FFF,
        "data_len": word2,
    }


def tm_pack_hdr(hdr: dict[str, int]) -> list[int]:
    word0 = (
        ((hdr["tf_version"] & 0x03) << 14)
        | ((hdr["scid"] & 0x03FF) << 4)
        | ((hdr["vcid"] & 0x07) << 1)
        | (hdr["ocf_flag"] & 0x01)
    )
    word2 = (
        ((hdr["sec_hdr_flag"] & 0x01) << 15)
        | ((hdr["sync_flag"] & 0x01) << 14)
        | ((hdr["pkt_order_flag"] & 0x01) << 13)
        | ((hdr["seg_len_id"] & 0x03) << 11)
        | (hdr["fhp"] & 0x07FF)
    )
    return [
        (word0 >> 8) & 0xFF,
        word0 & 0xFF,
        hdr["mc_frame_cnt"] & 0xFF,
        hdr["vc_frame_cnt"] & 0xFF,
        (word2 >> 8) & 0xFF,
        word2 & 0xFF,
    ]


def tm_unpack_hdr(buf: list[int] | bytes) -> dict[str, int]:
    if len(buf) < CCSDS_TM_HDR_BYTES:
        raise ValueError("TM header requires 6 bytes")
    word0 = ((buf[0] & 0xFF) << 8) | (buf[1] & 0xFF)
    word2 = ((buf[4] & 0xFF) << 8) | (buf[5] & 0xFF)
    return {
        "tf_version": (word0 >> 14) & 0x03,
        "scid": (word0 >> 4) & 0x03FF,
        "vcid": (word0 >> 1) & 0x07,
        "ocf_flag": word0 & 0x01,
        "mc_frame_cnt": buf[2] & 0xFF,
        "vc_frame_cnt": buf[3] & 0xFF,
        "sec_hdr_flag": (word2 >> 15) & 0x01,
        "sync_flag": (word2 >> 14) & 0x01,
        "pkt_order_flag": (word2 >> 13) & 0x01,
        "seg_len_id": (word2 >> 11) & 0x03,
        "fhp": word2 & 0x07FF,
    }


def tm_pack_frame(hdr: dict[str, int], data: list[int] | bytes, interleave: int = 1) -> list[int]:
    if interleave < 1 or interleave > CCSDS_RS_MAX_INTERLEAVE:
        raise ValueError(f"interleave depth out of range 1..5: {interleave}")
    if hdr["tf_version"] != 0:
        raise ValueError(f"TM Transfer Frame Version must be 0, got {hdr['tf_version']}")
    expected_data_len = CCSDS_TM_FRAME_BYTES * interleave - CCSDS_TM_HDR_BYTES - CCSDS_TM_FECF_BYTES
    if len(data) != expected_data_len:
        raise ValueError(f"TM data field must be {expected_data_len} bytes, got {len(data)}")
    body = tm_pack_hdr(hdr) + [b & 0xFF for b in data]
    fecf = crc16_ccitt(body)
    return body + [(fecf >> 8) & 0xFF, fecf & 0xFF]


def tm_unpack_frame(frame: list[int] | bytes, interleave: int = 1) -> tuple[bool, dict[str, int], list[int], int]:
    if interleave < 1 or interleave > CCSDS_RS_MAX_INTERLEAVE:
        raise ValueError(f"interleave depth out of range 1..5: {interleave}")
    expected_len = CCSDS_TM_FRAME_BYTES * interleave
    if len(frame) != expected_len:
        raise ValueError(f"TM frame must be {expected_len} bytes, got {len(frame)}")
    raw = [b & 0xFF for b in frame]
    expected_fecf = crc16_ccitt(raw[: expected_len - CCSDS_TM_FECF_BYTES])
    got_fecf = (raw[expected_len - 2] << 8) | raw[expected_len - 1]
    hdr = tm_unpack_hdr(raw[:CCSDS_TM_HDR_BYTES])
    data = raw[CCSDS_TM_HDR_BYTES : expected_len - CCSDS_TM_FECF_BYTES]
    ok = (expected_fecf == got_fecf) and (hdr["tf_version"] == 0)
    return ok, hdr, data, got_fecf


def asm_bytes() -> list[int]:
    return [
        (CCSDS_ASM_U32 >> 24) & 0xFF,
        (CCSDS_ASM_U32 >> 16) & 0xFF,
        (CCSDS_ASM_U32 >> 8) & 0xFF,
        CCSDS_ASM_U32 & 0xFF,
    ]


def cadu_tx(
    frame: list[int] | bytes, interleave: int = 1, dual_basis: bool = True, randomize: bool = True
) -> list[int]:
    """CCSDS 131.0-B-5 CADU TX: RS encode + interleave -> optional PRNG -> prepend 4-byte ASM."""
    codeblock = rs_interleave_encode(frame, interleave=interleave, dual_basis=dual_basis)
    payload = ccsds_randomize(codeblock) if randomize else codeblock
    return asm_bytes() + payload


def cadu_rx(
    cadu: list[int] | bytes,
    interleave: int,
    dual_basis: bool = True,
    randomize: bool = True,
) -> tuple[int, list[int]]:
    """CCSDS 131.0-B-5 CADU RX: verify ASM -> optional PRNG -> deinterleave + RS decode -> verify FECF & tf_version==0."""
    raw = [b & 0xFF for b in cadu]
    expected_len = CCSDS_ASM_BYTES + CCSDS_RS_N * interleave
    if len(raw) != expected_len:
        return -1, []
    if raw[:CCSDS_ASM_BYTES] != asm_bytes():
        return -1, []
    body = raw[CCSDS_ASM_BYTES:]
    codeblock = ccsds_randomize(body) if randomize else body
    err_cnt, frame = rs_deinterleave_decode(codeblock, interleave=interleave, dual_basis=dual_basis)
    if err_cnt < 0:
        return -1, []
    ok, _, _, _ = tm_unpack_frame(frame, interleave=interleave)
    if not ok:
        return -1, []
    return err_cnt, frame


# ---------------------------------------------------------------------------
# Exhaustive Algebraic Self-Checks
# ---------------------------------------------------------------------------


def verify_algebraic_properties() -> dict[str, Any]:
    # 1. Exhaustive 256x256 GF(2^8) field laws + x^254 inverse
    for a in range(256):
        inv_a = gf_inv(a)
        if a == 0:
            if inv_a != 0:
                raise RuntimeError("gf_inv(0) != 0")
        else:
            if gf_mul(a, inv_a) != 1:
                raise RuntimeError(f"gf_mul({a:#x}, gf_inv({a:#x})) != 1")
            if inv_a != gf_pow(a, 254):
                raise RuntimeError(f"gf_inv({a:#x}) != pow({a:#x}, 254)")
        for b in range(256):
            ab = gf_mul(a, b)
            if ab != gf_mul(b, a):
                raise RuntimeError(f"GF commutativity failed at ({a:#x}, {b:#x})")
            if ab != (0 if (a == 0 or b == 0) else GF_ALPHA_TO[(GF_INDEX_OF[a] + GF_INDEX_OF[b]) % 255]):
                raise RuntimeError(f"GF mul vs log/antilog mismatch at ({a:#x}, {b:#x})")
    # Spot-check distributivity & associativity on structured triples covering all 256 values
    for a in range(256):
        b = (a * 37 + 19) & 0xFF
        c = (a * 73 + 101) & 0xFF
        if gf_mul(a, b ^ c) != (gf_mul(a, b) ^ gf_mul(a, c)):
            raise RuntimeError(f"GF distributivity failed at ({a:#x}, {b:#x}, {c:#x})")
        if gf_mul(gf_mul(a, b), c) != gf_mul(a, gf_mul(b, c)):
            raise RuntimeError(f"GF associativity failed at ({a:#x}, {b:#x}, {c:#x})")

    # Verify primitive element order, beta, gamma, iprim
    if len(set(GF_ALPHA_TO[:255])) != 255 or GF_ALPHA_TO[0] != 1 or GF_ALPHA_TO[255] != 0:
        raise RuntimeError("GF alpha_to table invalid")
    if GF_ALPHA_TO[CCSDS_RS_PRIM] != CCSDS_RS_BETA:
        raise RuntimeError(f"alpha^11 != {CCSDS_RS_BETA:#x}")
    if GF_ALPHA_TO[117] != CCSDS_RS_GAMMA:
        raise RuntimeError(f"alpha^117 != {CCSDS_RS_GAMMA:#x}")
    if (CCSDS_RS_PRIM * CCSDS_RS_IPRIM) % 255 != 1:
        raise RuntimeError("CCSDS_RS_PRIM * CCSDS_RS_IPRIM != 1 mod 255")

    # 2. Trace-orthogonality Tr(l_j * gamma^m) = delta_{j,m} and 256-entry dual-basis bijection
    for j in range(8):
        for m in range(8):
            expected = 1 if j == m else 0
            got = gf_trace(gf_mul(TAL1_DUAL_TO_CONV[j], gf_pow(CCSDS_RS_GAMMA, m)))
            if got != expected:
                raise RuntimeError(f"Trace-orthogonality failed at j={j}, m={m}: got {got}, expected {expected}")
    for u in range(256):
        d = TALTAB[u]
        if TAL1TAB[d] != u or TALTAB[TAL1TAB[u]] != u:
            raise RuntimeError(f"Dual-basis bijection failed at {u:#x}")
        z_trace = 0
        for m in range(8):
            if gf_trace(gf_mul(u, gf_pow(CCSDS_RS_GAMMA, m))) != 0:
                z_trace |= 1 << (7 - m)
        if z_trace != d:
            raise RuntimeError(f"Dual-basis trace formula mismatch at {u:#x}: {z_trace:#x} != {d:#x}")

    # 3. Palindromic g(x) (33 coeffs, 17 unique leaves) and all 32 roots
    computed_g = compute_generator_poly()
    if computed_g != RS_GEN_POLY:
        raise RuntimeError("Computed g(x) does not match locked RS_GEN_POLY")
    if RS_GEN_POLY != RS_GEN_POLY[::-1] or len(RS_GEN_POLY) != 33 or len(RS_GEN_LEAVES) != 17:
        raise RuntimeError("g(x) palindromic structure check failed")
    for j in range(CCSDS_RS_FCR, CCSDS_RS_FCR + CCSDS_RS_PARITY):
        root = GF_ALPHA_TO[(CCSDS_RS_PRIM * j) % 255]
        val = 0
        for coeff in reversed(RS_GEN_POLY):
            val = gf_mul(val, root) ^ coeff
        if val != 0:
            raise RuntimeError(f"g(alpha^{11 * j}) != 0")

    # 4. CRC-16-CCITT check value
    crc_chk = crc16_ccitt(b"123456789")
    if crc_chk != EXPECTED_CRC16_CHECK:
        raise RuntimeError(f"CRC-16-CCITT('123456789') = {crc_chk:#06x} != {EXPECTED_CRC16_CHECK:#06x}")

    # 5. Section 10 PRNG first 8 bytes & exact period 255
    prng_263 = ccsds_prng_bytes(263)
    if prng_263[:8] != EXPECTED_PRNG_FIRST8:
        raise RuntimeError(f"PRNG first 8 bytes mismatch: {prng_263[:8]}")
    if prng_263[:8] != prng_263[255:263]:
        raise RuntimeError("PRNG byte period != 255")
    # Also verify bit-level LFSR period == 255
    st = CCSDS_PRNG_INIT
    seen_states: set[int] = set()
    for _ in range(255):
        seen_states.add(st)
        fb = ((st >> 0) ^ (st >> 3) ^ (st >> 5) ^ (st >> 7)) & 1
        st = (st >> 1) | (fb << 7)
    if len(seen_states) != 255 or st != CCSDS_PRNG_INIT:
        raise RuntimeError("PRNG bit-level period != 255")

    return {
        "gf_mul_pairs_checked": 256 * 256,
        "gf_inv_checked": 256,
        "trace_orthogonality_pairs_checked": 64,
        "dual_basis_bijection_checked": 256,
        "gen_poly_roots_checked": 32,
        "gen_poly_palindromic": True,
        "crc16_check_value": f"0x{crc_chk:04X}",
        "prng_first8_hex": bytes(prng_263[:8]).hex().upper(),
        "prng_period": 255,
    }


# ---------------------------------------------------------------------------
# Manifest Evaluation & 4-Way Constant Synchronization
# ---------------------------------------------------------------------------


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_manifest_and_vectors(case_dir: pathlib.Path) -> dict[str, Any]:
    manifest_path = case_dir / "reference" / "CCSDS_131_133_MANIFEST.json"
    if not manifest_path.is_file():
        raise RuntimeError(f"Missing {manifest_path}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    # Check locked constants in manifest
    consts = manifest["constants"]
    expected_consts = {
        "gf_poly_full": CCSDS_GF_POLY_FULL,
        "gf_poly": CCSDS_GF_POLY,
        "gf_alpha": CCSDS_GF_ALPHA,
        "rs_n": CCSDS_RS_N,
        "rs_k": CCSDS_RS_K,
        "rs_parity": CCSDS_RS_PARITY,
        "rs_t": CCSDS_RS_T,
        "rs_fcr": CCSDS_RS_FCR,
        "rs_prim": CCSDS_RS_PRIM,
        "rs_iprim": CCSDS_RS_IPRIM,
        "rs_beta": CCSDS_RS_BETA,
        "rs_gamma": CCSDS_RS_GAMMA,
        "rs_max_interleave": CCSDS_RS_MAX_INTERLEAVE,
        "asm_u32": CCSDS_ASM_U32,
        "crc16_poly": CCSDS_CRC16_POLY,
        "crc16_init": CCSDS_CRC16_INIT,
        "prng_init": CCSDS_PRNG_INIT,
    }
    for k, expected in expected_consts.items():
        if consts.get(k) != expected:
            raise RuntimeError(f"Manifest constant mismatch for {k}: got {consts.get(k)}, expected {expected}")

    if [int(x, 16) for x in manifest["tal_conv_to_dual_hex"]] != TAL_CONV_TO_DUAL:
        raise RuntimeError("Manifest tal_conv_to_dual_hex mismatch")
    if [int(x, 16) for x in manifest["tal1_dual_to_conv_hex"]] != TAL1_DUAL_TO_CONV:
        raise RuntimeError("Manifest tal1_dual_to_conv_hex mismatch")
    if [int(x, 16) for x in manifest["rs_gen_poly_hex"]] != RS_GEN_POLY:
        raise RuntimeError("Manifest rs_gen_poly_hex mismatch")
    if [int(x, 16) for x in manifest["rs_gen_leaves_hex"]] != RS_GEN_LEAVES:
        raise RuntimeError("Manifest rs_gen_leaves_hex mismatch")

    diff_summary = manifest["differential_oracle_parity"]
    if diff_summary.get("cases_tested", 0) < 100 or diff_summary.get("mismatches", -1) != 0:
        raise RuntimeError(f"Invalid differential oracle parity summary: {diff_summary}")

    vectors = manifest["vectors"]
    expected_counts = {
        "rs_conv_encode": 4,
        "rs_dual_encode": 4,
        "rs_decode_correctable": 8,
        "rs_decode_uncorrectable": 2,
        "rs_shortened_and_interleaved": 2,
        "spp_tm_cadu_e2e": 4,
    }
    for cat, exp_cnt in expected_counts.items():
        if len(vectors.get(cat, [])) != exp_cnt:
            raise RuntimeError(f"Manifest category {cat}: expected {exp_cnt} vectors, got {len(vectors.get(cat, []))}")

    passed = 0

    # Category 1: rs_conv_encode
    for v in vectors["rs_conv_encode"]:
        msg = list(bytes.fromhex(v["msg_hex"]))
        pad = int(v["pad"])
        got_parity = rs_encode_conv(msg, pad=pad)
        if bytes(got_parity).hex() != v["parity_hex"]:
            raise RuntimeError(f"Vector {v['id']} parity mismatch")
        cw = msg + got_parity
        if any(s != 0 for s in rs_syndromes_conv(cw, pad=pad)):
            raise RuntimeError(f"Vector {v['id']} non-zero syndrome")
        passed += 1

    # Category 2: rs_dual_encode
    for v in vectors["rs_dual_encode"]:
        msg = list(bytes.fromhex(v["msg_hex"]))
        pad = int(v["pad"])
        got_parity = rs_encode_dual(msg, pad=pad)
        if bytes(got_parity).hex() != v["parity_hex"]:
            raise RuntimeError(f"Vector {v['id']} dual parity mismatch")
        passed += 1

    # Category 3: rs_decode_correctable
    for v in vectors["rs_decode_correctable"]:
        pad = int(v["pad"])
        basis = v["basis"]
        rx_cw = list(bytes.fromhex(v["received_hex"]))
        exp_cw = list(bytes.fromhex(v["expected_codeword_hex"]))
        exp_errs = int(v["expected_errors"])
        if basis == "dual":
            got_errs, got_cw = rs_decode_dual(rx_cw, pad=pad)
        else:
            got_errs, got_cw = rs_decode_conv(rx_cw, pad=pad)
        if got_errs != exp_errs or got_cw != exp_cw:
            raise RuntimeError(f"Vector {v['id']} decode mismatch: got errs={got_errs}, expected {exp_errs}")
        passed += 1

    # Category 4: rs_decode_uncorrectable
    for v in vectors["rs_decode_uncorrectable"]:
        pad = int(v["pad"])
        basis = v["basis"]
        rx_cw = list(bytes.fromhex(v["received_hex"]))
        if basis == "dual":
            got_errs, _ = rs_decode_dual(rx_cw, pad=pad)
        else:
            got_errs, _ = rs_decode_conv(rx_cw, pad=pad)
        if got_errs != -1:
            raise RuntimeError(f"Vector {v['id']} expected -1 uncorrectable, got {got_errs}")
        passed += 1

    # Category 5: rs_shortened_and_interleaved
    for v in vectors["rs_shortened_and_interleaved"]:
        mode = v["mode"]
        if mode == "shortened":
            pad = int(v["pad"])
            basis = v["basis"]
            msg = list(bytes.fromhex(v["msg_hex"]))
            parity = rs_encode_dual(msg, pad=pad) if basis == "dual" else rs_encode_conv(msg, pad=pad)
            if bytes(parity).hex() != v["parity_hex"]:
                raise RuntimeError(f"Vector {v['id']} shortened parity mismatch")
            rx_cw = list(bytes.fromhex(v["received_hex"]))
            got_errs, got_cw = rs_decode_dual(rx_cw, pad=pad) if basis == "dual" else rs_decode_conv(rx_cw, pad=pad)
            if got_errs != int(v["expected_errors"]) or got_cw != msg + parity:
                raise RuntimeError(f"Vector {v['id']} shortened decode mismatch")
        elif mode == "interleaved":
            depth = int(v["interleave"])
            basis = v["basis"]
            dual_basis = basis == "dual"
            frame = list(bytes.fromhex(v["frame_hex"]))
            cb = rs_interleave_encode(frame, interleave=depth, dual_basis=dual_basis)
            if cb[: CCSDS_RS_K * depth] != frame:
                raise RuntimeError(f"Vector {v['id']} systematic wire order violated")
            if bytes(cb).hex() != v["codeblock_hex"]:
                raise RuntimeError(f"Vector {v['id']} interleaved codeblock mismatch")
            rx_cb = list(bytes.fromhex(v["received_codeblock_hex"]))
            got_errs, got_frame = rs_deinterleave_decode(rx_cb, interleave=depth, dual_basis=dual_basis)
            if got_errs != int(v["expected_errors"]) or got_frame != frame:
                raise RuntimeError(f"Vector {v['id']} interleaved decode mismatch")
        else:
            raise RuntimeError(f"Unknown mode in {v['id']}: {mode}")
        passed += 1

    # Category 6: spp_tm_cadu_e2e
    for v in vectors["spp_tm_cadu_e2e"]:
        spp_hdr = v["spp_hdr"]
        spp_hdr_bytes = spp_pack_hdr(spp_hdr)
        if bytes(spp_hdr_bytes).hex() != v["spp_hdr_hex"] or spp_unpack_hdr(spp_hdr_bytes) != spp_hdr:
            raise RuntimeError(f"Vector {v['id']} SPP header mismatch")

        depth = int(v["interleave"])
        dual_basis = v["basis"] == "dual"
        randomize = bool(v["randomize"])
        tm_spec = v["tm_frame"]
        data = list(bytes.fromhex(tm_spec["data_hex"]))
        frame = tm_pack_frame(tm_spec["tm_hdr"], data, interleave=depth)
        if bytes(frame).hex() != tm_spec["frame_hex"]:
            raise RuntimeError(f"Vector {v['id']} TM frame mismatch")
        ok_fecf, parsed_hdr, parsed_data, got_fecf = tm_unpack_frame(frame, interleave=depth)
        if not ok_fecf or parsed_hdr != tm_spec["tm_hdr"] or parsed_data != data:
            raise RuntimeError(f"Vector {v['id']} TM frame unpack mismatch")
        if got_fecf != int(tm_spec["fecf_hex"], 16):
            raise RuntimeError(f"Vector {v['id']} TM frame FECF mismatch")

        cadu = cadu_tx(frame, interleave=depth, dual_basis=dual_basis, randomize=randomize)
        if bytes(cadu).hex() != v["cadu_hex"]:
            raise RuntimeError(f"Vector {v['id']} CADU TX mismatch")

        rx_cadu = list(bytes.fromhex(v["received_cadu_hex"]))
        got_errs, rx_frame = cadu_rx(rx_cadu, interleave=depth, dual_basis=dual_basis, randomize=randomize)
        if got_errs != int(v["expected_errors"]) or rx_frame != frame:
            raise RuntimeError(f"Vector {v['id']} CADU RX mismatch: got errs={got_errs}")
        passed += 1

    return {
        "manifest_version": manifest["schema_version"],
        "libfec_commit": manifest["upstream_oracles"]["ka9q_libfec"]["commit_sha"],
        "cfe_commit": manifest["upstream_oracles"]["nasa_cfe"]["commit_sha"],
        "differential_cases_tested": diff_summary["cases_tested"],
        "differential_mismatches": diff_summary["mismatches"],
        "vectors_passed": passed,
    }


def _parse_c_define_int(text: str, macro: str) -> int:
    m = re.search(rf"^\s*#define\s+{re.escape(macro)}\s+(0x[0-9a-fA-F]+|\d+)U?\b", text, re.MULTILINE)
    if not m:
        raise RuntimeError(f"Could not locate C macro #define {macro}")
    return int(m.group(1), 0)


def verify_types_header_sync(case_dir: pathlib.Path) -> dict[str, Any]:
    hdr_path = case_dir / "c" / "ccsds_rs255_types.h"
    if not hdr_path.is_file():
        raise RuntimeError(f"Missing {hdr_path}")
    text = hdr_path.read_text(encoding="utf-8")
    expected_macros = {
        "CCSDS_GF_POLY_FULL": CCSDS_GF_POLY_FULL,
        "CCSDS_GF_POLY": CCSDS_GF_POLY,
        "CCSDS_GF_ALPHA": CCSDS_GF_ALPHA,
        "CCSDS_RS_N": CCSDS_RS_N,
        "CCSDS_RS_K": CCSDS_RS_K,
        "CCSDS_RS_PARITY": CCSDS_RS_PARITY,
        "CCSDS_RS_T": CCSDS_RS_T,
        "CCSDS_RS_FCR": CCSDS_RS_FCR,
        "CCSDS_RS_PRIM": CCSDS_RS_PRIM,
        "CCSDS_RS_IPRIM": CCSDS_RS_IPRIM,
        "CCSDS_RS_BETA": CCSDS_RS_BETA,
        "CCSDS_RS_GAMMA": CCSDS_RS_GAMMA,
        "CCSDS_RS_MAX_INTERLEAVE": CCSDS_RS_MAX_INTERLEAVE,
        "CCSDS_RS_MAX_PAD": CCSDS_RS_MAX_PAD,
        "CCSDS_RS_GEN_LEAVES": CCSDS_RS_GEN_LEAVES,
        "CCSDS_ASM_U32": CCSDS_ASM_U32,
        "CCSDS_CRC16_POLY": CCSDS_CRC16_POLY,
        "CCSDS_CRC16_INIT": CCSDS_CRC16_INIT,
        "CCSDS_PRNG_INIT": CCSDS_PRNG_INIT,
        "CCSDS_SPP_HDR_BYTES": CCSDS_SPP_HDR_BYTES,
        "CCSDS_TM_HDR_BYTES": CCSDS_TM_HDR_BYTES,
        "CCSDS_TM_FECF_BYTES": CCSDS_TM_FECF_BYTES,
        "CCSDS_TM_FRAME_BYTES": CCSDS_TM_FRAME_BYTES,
        "CCSDS_TM_DATA_BYTES": CCSDS_TM_DATA_BYTES,
        "CCSDS_MAX_CADU_BYTES": CCSDS_MAX_CADU_BYTES,
    }
    for macro, exp in expected_macros.items():
        got = _parse_c_define_int(text, macro)
        if got != exp:
            raise RuntimeError(f"c/ccsds_rs255_types.h {macro}: got {got:#x}, expected {exp:#x}")
    return {"macros_verified": len(expected_macros)}


def _parse_hex_bytes(snippet: str, expected_len: int, label: str) -> list[int]:
    vals = [int(tok, 16) for tok in re.findall(r"0x[0-9a-fA-F]{2}", snippet)]
    if len(vals) != expected_len:
        raise RuntimeError(f"{label}: expected {expected_len} hex bytes, found {len(vals)}")
    return vals


def _extract_c_array(text: str, name: str, expected_len: int) -> list[int]:
    m = re.search(rf"{re.escape(name)}\[[^\]]*\]\s*=\s*\{{(.*?)\}};", text, re.DOTALL)
    if not m:
        raise RuntimeError(f"Could not locate C array {name}")
    return _parse_hex_bytes(m.group(1), expected_len, f"C:{name}")


def _extract_rocq_list(text: str, name: str, expected_len: int) -> list[int]:
    m = re.search(rf"Definition\s+{re.escape(name)}\s*:\s*list\s+Z\s*:=\s*\[(.*?)\]\.", text, re.DOTALL)
    if not m:
        raise RuntimeError(f"Could not locate Rocq Definition {name}")
    return _parse_hex_bytes(m.group(1), expected_len, f"Rocq:{name}")


def _extract_acsl_table(text: str, fn_name: str, domain_size: int) -> list[int]:
    m = re.search(
        rf"logic\s+integer\s+{re.escape(fn_name)}\(integer\s+([a-zA-Z_]\w*)\)\s*=(.*?);",
        text,
        re.DOTALL,
    )
    if not m:
        raise RuntimeError(f"Could not locate ACSL logic function {fn_name}")
    var = m.group(1)
    expr = m.group(2)
    expr = re.sub(
        rf"^\s*\({re.escape(var)}\s*<\s*0\s*\|\|\s*{re.escape(var)}\s*>\s*\d+\)\s*\?\s*0\s*:",
        "",
        expr,
        count=1,
    ).strip()

    # Extract hex/int leaves either from a ternary chain (var == k ? val : ...) or binary tree (var < mid ? L : R)
    eq_pairs = re.findall(rf"{re.escape(var)}\s*==\s*(\d+)\s*\?\s*(0x[0-9a-fA-F]+|\d+)", expr)
    if eq_pairs:
        mapping = {int(k): int(v, 0) for k, v in eq_pairs}
        # Capture final fallback leaf after last ':'
        last_colon = expr.rfind(":")
        fallback_m = re.search(r"(0x[0-9a-fA-F]+|\d+)", expr[last_colon + 1 :]) if last_colon != -1 else None
        fallback = int(fallback_m.group(1), 0) if fallback_m else 0
        return [mapping.get(i, fallback) for i in range(domain_size)]

    tokens = re.findall(rf"0x[0-9a-fA-F]+|\d+|{re.escape(var)}|[()?:<]", expr)
    pos = 0

    def parse_node() -> Any:
        nonlocal pos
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

    def eval_tree(node: Any, x: int) -> int:
        if isinstance(node, int):
            return node
        mid, left, right = node
        return eval_tree(left, x) if x < mid else eval_tree(right, x)

    return [eval_tree(tree, x) for x in range(domain_size)]


def audit_four_way_sync(case_dir: pathlib.Path) -> dict[str, Any]:
    """Audit 4-way synchronization of GF/dual-basis/g(x) tables across Manifest, C, ACSL, Rocq, and fc-certc."""
    c_gf = (case_dir / "c" / "ccsds_gf256.c").read_text(encoding="utf-8")
    c_rs = (case_dir / "c" / "ccsds_rs255.c").read_text(encoding="utf-8")
    c_certc = (case_dir / "c" / "ccsds_rs255_certc_harness.c").read_text(encoding="utf-8")
    c_tal = _extract_c_array(c_gf, "CCSDS_TAL_CONV_TO_DUAL", 8)
    c_tal1 = _extract_c_array(c_gf, "CCSDS_TAL1_DUAL_TO_CONV", 8)
    c_gen_leaves = _extract_c_array(c_gf, "CCSDS_RS_GEN_LEAVES_TBL", 17)
    c_gen = _extract_c_array(c_rs, "CCSDS_RS_GEN_POLY", 33)
    certc_tal = _extract_c_array(c_certc, "CERTC_TAL", 8)
    certc_tal1 = _extract_c_array(c_certc, "CERTC_TAL1", 8)
    certc_gen = _extract_c_array(c_certc, "CERTC_RS_GEN_POLY", 33)

    acsl_gf = (case_dir / "c" / "ccsds_gf256_spec.h").read_text(encoding="utf-8")
    acsl_tal = _extract_acsl_table(acsl_gf, "CCSDS_TalConvToDual", 8)
    acsl_tal1 = _extract_acsl_table(acsl_gf, "CCSDS_Tal1DualToConv", 8)
    acsl_gen_leaves = _extract_acsl_table(acsl_gf, "CcsdsRsGenLeaf", 17)
    if "CCSDS_RS_GenLeaf" in acsl_gf:
        raise RuntimeError("Dead duplicate logic function CCSDS_RS_GenLeaf found in c/ccsds_gf256_spec.h")
    for idx in range(8):
        if f"CCSDS_TalConvToDual({idx})" not in acsl_gf:
            raise RuntimeError(f"CCSDS_ConvToDual missing reference to CCSDS_TalConvToDual({idx})")
        if f"CCSDS_Tal1DualToConv({idx})" not in acsl_gf:
            raise RuntimeError(f"CCSDS_DualToConv missing reference to CCSDS_Tal1DualToConv({idx})")

    rocq_gf = (case_dir / "rocq" / "CcsdsGf256.v").read_text(encoding="utf-8")
    rocq_rs = (case_dir / "rocq" / "CcsdsRsPoly.v").read_text(encoding="utf-8")
    rocq_tal = _extract_rocq_list(rocq_gf, "tal_conv_to_dual", 8)
    rocq_tal1 = _extract_rocq_list(rocq_gf, "tal1_dual_to_conv", 8)
    rocq_gen = _extract_rocq_list(rocq_rs, "rs_gen_poly", 33)

    if not (TAL_CONV_TO_DUAL == c_tal == acsl_tal == rocq_tal == certc_tal):
        raise RuntimeError("tal_conv_to_dual mismatch across Python/Manifest, C, ACSL, Rocq, and fc-certc")
    if not (TAL1_DUAL_TO_CONV == c_tal1 == acsl_tal1 == rocq_tal1 == certc_tal1):
        raise RuntimeError("tal1_dual_to_conv mismatch across Python/Manifest, C, ACSL, Rocq, and fc-certc")
    if not (RS_GEN_POLY == c_gen == rocq_gen == certc_gen):
        raise RuntimeError("rs_gen_poly mismatch across Python/Manifest, C, Rocq, and fc-certc")
    if not (RS_GEN_LEAVES == c_gen_leaves == acsl_gen_leaves):
        raise RuntimeError("rs_gen_leaves mismatch across Python/Manifest, C, and ACSL spec")

    return {
        "tal_entries_matched": 8,
        "tal1_entries_matched": 8,
        "gen_poly_entries_matched": 33,
        "gen_leaves_entries_matched": 17,
        "certc_tables_verified": True,
        "sources_synced": [
            "reference/CCSDS_131_133_MANIFEST.json",
            "c/ccsds_rs255_types.h",
            "c/ccsds_gf256.c",
            "c/ccsds_gf256_spec.h",
            "c/ccsds_rs255.c",
            "c/ccsds_rs255_certc_harness.c",
            "rocq/CcsdsGf256.v",
            "rocq/CcsdsRsPoly.v",
        ],
    }


def collect_pin_files(case_dir: pathlib.Path) -> dict[str, dict[str, Any]]:
    entries: dict[str, dict[str, Any]] = {}
    patterns = [
        "reference/CCSDS_131_133_MANIFEST.json",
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
    if mismatches:
        raise RuntimeError(f"SHA256SUMS verification failed: {mismatches[:10]}")
    return {"verified_files": len(files), "status": "passed"}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="4-way CCSDS 131/132/133 sync auditor and independent Python evaluator."
    )
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--write-sums", action="store_true", help="Write reports/SHA256SUMS.json")
    parser.add_argument("--verify-sums", action="store_true", help="Verify reports/SHA256SUMS.json")
    parser.add_argument(
        "--eval-only",
        action="store_true",
        help="Run algebraic checks, types header sync, and manifest vector evaluation without C/ACSL/Rocq 4-way sync",
    )
    args = parser.parse_args(argv)

    case_dir = pathlib.Path(__file__).resolve().parent.parent
    alg_info = verify_algebraic_properties()
    types_info = verify_types_header_sync(case_dir)
    manifest_info = verify_manifest_and_vectors(case_dir)

    sync_info: dict[str, Any] | None = None
    if not args.eval_only:
        sync_info = audit_four_way_sync(case_dir)

    sums_info: dict[str, Any] | None = None
    if args.verify_sums:
        sums_info = verify_sha256sums(case_dir)

    report = {
        "status": "passed",
        "eval_only": args.eval_only,
        "algebraic_checks": alg_info,
        "types_header_sync": types_info,
        "manifest_evaluation": manifest_info,
        "four_way_sync": sync_info,
        "sha256sums_verified": sums_info,
    }
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

    if args.write_sums:
        sums_path = write_sha256sums(case_dir)
        print(f"[spec-sync] Wrote {sums_path.name}.")

    mode_str = "eval-only" if args.eval_only else "4-way-sync"
    print(
        f"[spec-sync] PASSED ({mode_str}): libfec={manifest_info['libfec_commit'][:8]}, "
        f"cFE={manifest_info['cfe_commit'][:8]}, "
        f"GF(2^8) 256x256 + Trace-Orthogonality + g(x) + CRC16 + PRNG OK, "
        f"manifest vectors {manifest_info['vectors_passed']}/24 passed."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
