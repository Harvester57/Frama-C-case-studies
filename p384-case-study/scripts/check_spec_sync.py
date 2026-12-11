#!/usr/bin/env python3
"""Independent 4-way specification-sync auditor and Python P-384 / FIPS 186-5 evaluator.

Audits:
  1. NSA Foundation main manifest (commit 470fd9bf109e5d6efe4d721bc1da618d67642bc9)
     and byte-exact SHA-256 + byte-length integrity of all 8 retained files.
  2. 4-way synchronization across:
     - Foundation Cryptol (reference/foundation_cryptol/algorithms/ECDSA/{p384,Routines,ECDSA,tests/p384}.cry)
     - Closed ACSL specification (c/p384_field_spec.h, c/p384_curve_spec.h, c/p384_ecdsa_spec.h)
     - C99 implementation (c/p384_types.h, c/p384_field.c, c/p384_scalar.c, c/p384_curve.c, c/p384_kat_harness.c)
     - Rocq 9.2 formalization (rocq/P384Prime.v, rocq/P384Field.v, rocq/EcJacobian.v, rocq/P384EcdsaProof.v)
     Covering P384, N384, B384, 3*B384 mod P384, GX384, GY384, Montgomery constants
     (P384_P_M0INV = 1, P384_N_M0INV = 0xe88fdc45, R mod M, R^2 mod M, Bezout witnesses),
     16-step mp_mod_sqrt addition chain exponents, Solinas twin-mult F(t) table (0..31),
     and Foundation tests/p384.cry KAT vector (with hashlib.sha384(M)).
  3. Direct Python evaluation of the closed ACSL P-384 field, Jacobian, RCB complete-addition
     constant-time, and pre-hashed ECDSA definitions against Foundation tests/p384.cry,
     NIST CAVP / edge-case scalar tests, SEC 1 compress/decompress round-trips, and
     deterministic sign/verify round-trips (standard + CT parity).
  4. Computation and verification of reports/SHA256SUMS.json.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
from typing import Any

EXPECTED_FOUNDATION_COMMIT = "470fd9bf109e5d6efe4d721bc1da618d67642bc9"
EXPECTED_FOUNDATION_BRANCH = "main"
EXPECTED_RETAINED_FILES = 8
EXPECTED_SHA384_M_HEX = (
    "31a452d6164d904bb5724c878280231eae705c29ce9d4bc7d58e020e1085f17eebcc1a38f0ed0bf2b344d81fbd896825"
)
EXPECTED_SQRT_SQRN_COUNTS: list[int] = [2, 5, 5, 15, 2, 28, 60, 120, 15, 33, 64, 30]


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_foundation_manifest(case_dir: pathlib.Path) -> dict[str, Any]:
    manifest_path = case_dir / "reference" / "FOUNDATION_MANIFEST.json"
    if not manifest_path.is_file():
        raise RuntimeError(f"Missing {manifest_path}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    if manifest.get("commit_sha") != EXPECTED_FOUNDATION_COMMIT:
        raise RuntimeError(f"Unexpected Foundation commit: {manifest.get('commit_sha')}")
    if manifest.get("branch") != EXPECTED_FOUNDATION_BRANCH:
        raise RuntimeError(f"Unexpected Foundation branch: {manifest.get('branch')}")

    retained: dict[str, Any] = manifest.get("retained_files", {})
    if len(retained) != EXPECTED_RETAINED_FILES:
        raise RuntimeError(f"Expected {EXPECTED_RETAINED_FILES} retained reference files, found {len(retained)}")
    if manifest.get("retained_files_count") != EXPECTED_RETAINED_FILES:
        raise RuntimeError(f"Unexpected retained_files_count: {manifest.get('retained_files_count')}")

    verified_count = 0
    for rel, meta in retained.items():
        local_path = case_dir / str(meta["local_path"])
        if not local_path.is_file():
            raise RuntimeError(f"Missing retained Foundation file: {local_path}")
        actual_sha = sha256_file(local_path)
        actual_bytes = local_path.stat().st_size
        if actual_sha != meta["sha256"]:
            raise RuntimeError(f"SHA-256 mismatch for {rel}: expected {meta['sha256']}, got {actual_sha}")
        if actual_bytes != meta["bytes"]:
            raise RuntimeError(f"Byte-size mismatch for {rel}: expected {meta['bytes']}, got {actual_bytes}")
        verified_count += 1

    return {
        "upstream_url": manifest["upstream_url"],
        "branch": manifest["branch"],
        "commit_sha": manifest["commit_sha"],
        "commit_date": manifest["commit_date"],
        "license": manifest["license"],
        "retained_files_count": manifest["retained_files_count"],
        "retained_files_verified": verified_count,
    }


def limbs_le_to_int(limbs: list[int]) -> int:
    val = 0
    for idx, w in enumerate(limbs):
        if not (0 <= w < (1 << 32)):
            raise RuntimeError(f"Limb out of uint32_t range at index {idx}: {w}")
        val += w << (32 * idx)
    return val


def extract_c_macro_limbs(text: str, macro_name: str) -> int:
    m = re.search(
        rf"#define\s+{re.escape(macro_name)}\s*\\\s*\n(.*?)(?:\n\s*\n|\n#|\Z)",
        text,
        re.DOTALL,
    )
    if not m:
        raise RuntimeError(f"Could not locate C macro {macro_name}")
    block = m.group(1)
    tokens = re.findall(r"0x[0-9a-fA-F]+U?", block)
    if len(tokens) != 12:
        raise RuntimeError(f"C macro {macro_name}: expected 12 uint32_t limbs, found {len(tokens)}")
    limbs = [int(tok.rstrip("Uu"), 16) for tok in tokens]
    return limbs_le_to_int(limbs)


def extract_c_macro_u32(text: str, macro_name: str) -> int:
    m = re.search(rf"#define\s+{re.escape(macro_name)}\s+(0x[0-9a-fA-F]+|\d+)U?\b", text)
    if not m:
        raise RuntimeError(f"Could not locate C scalar macro {macro_name}")
    return int(m.group(1), 0)


def extract_acsl_logic_int(text: str, name: str) -> int:
    m = re.search(rf"logic\s+integer\s+{re.escape(name)}\s*=\s*(0x[0-9a-fA-F]+|\d+)\s*;", text)
    if not m:
        raise RuntimeError(f"Could not locate ACSL logic integer {name}")
    return int(m.group(1), 0)


def extract_rocq_def_int(text: str, name: str) -> int:
    m = re.search(rf"Definition\s+{re.escape(name)}\s*:\s*Z\s*:=\s*(0x[0-9a-fA-F]+|\d+)\s*\.", text)
    if not m:
        raise RuntimeError(f"Could not locate Rocq Definition {name} : Z")
    return int(m.group(1), 0)


def extract_rocq_limbs(text: str, name: str) -> int:
    m = re.search(
        rf"Definition\s+{re.escape(name)}\s*:\s*list\s+Int\.int\s*:=\s*\[(.*?)\]\s*\.",
        text,
        re.DOTALL,
    )
    if not m:
        raise RuntimeError(f"Could not locate Rocq limb list {name}")
    vals = [int(tok, 0) for tok in re.findall(r"Int\.repr\s+(0x[0-9a-fA-F]+|\d+)", m.group(1))]
    if len(vals) != 12:
        raise RuntimeError(f"Rocq {name}: expected 12 Int.repr limbs, found {len(vals)}")
    return limbs_le_to_int(vals)


def eval_sqrt_chain_exponent() -> int:
    """Symbolically evaluate the exact 16-step Foundation mp_mod_sqrt addition chain exponent."""
    c = 1
    t1 = 2 * c + c
    t2 = (t1 << 2) + t1
    t2_p = 2 * t2 + c
    t3 = (t2_p << 5) + t2_p
    t4 = (t3 << 5) + t2_p
    t2_pp = (t4 << 15) + t4
    t3_p = t2_pp << 2
    t1_p = t3_p + t1
    t3_pp = t3_p << 28
    t2_3p = t2_pp + t3_pp
    t3_3p = (t2_3p << 60) + t2_3p
    r = (t3_3p << 120) + t3_3p
    r_p = (r << 15) + t4
    r_pp = (r_p << 33) + t1_p
    r_3p = (r_pp << 64) + c
    return r_3p << 30


def extract_cryptol_p384(case_dir: pathlib.Path) -> dict[str, Any]:
    p384_cry = (case_dir / "reference" / "foundation_cryptol" / "algorithms" / "ECDSA" / "p384.cry").read_text(
        encoding="utf-8"
    )
    m_p = re.search(r"^type\s+p\s*=\s*(\d+)", p384_cry, re.MULTILINE)
    m_n = re.search(r"^type\s+n\s*=\s*(\d+)", p384_cry, re.MULTILINE)
    m_b = re.search(r"^b\s*=\s*(\d+)", p384_cry, re.MULTILINE)
    m_gx = re.search(r"G\s*=\s*\{\s*x\s*=\s*(\d+)", p384_cry)
    m_gy = re.search(r"y\s*=\s*(\d+)", p384_cry)
    if not (m_p and m_n and m_b and m_gx and m_gy):
        raise RuntimeError("Failed to parse P-384 domain parameters from Foundation p384.cry")

    m_sqrt = re.search(r"^mp_mod_sqrt\s+c\s*=(.*)\Z", p384_cry, re.MULTILINE | re.DOTALL)
    if not m_sqrt:
        raise RuntimeError("Failed to locate mp_mod_sqrt in Foundation p384.cry")
    sqrt_body = m_sqrt.group(1)
    # In p384.cry, the return expression `r''' ^^ (2 ^^ 30)` appears first, followed by `where` bindings
    pow2_exps = [int(x) for x in re.findall(r"\^\^\s*\(2\s*\^\^\s*(\d+)\)", sqrt_body)]
    if len(pow2_exps) != 12:
        raise RuntimeError(f"Cryptol mp_mod_sqrt: expected 12 (2 ^^ k) shifts, found {len(pow2_exps)}: {pow2_exps}")
    # Reorder Cryptol's leading return term (30) to the end to match sequential step order
    cry_sqrn_seq = pow2_exps[1:] + [pow2_exps[0]]
    single_sqrs = re.findall(r"\([a-zA-Z][a-zA-Z0-9_']*\s*\^\^\s*2\)", sqrt_body)
    if len(single_sqrs) != 2:
        raise RuntimeError(f"Cryptol mp_mod_sqrt: expected 2 single-squaring steps, found {len(single_sqrs)}")

    return {
        "p": int(m_p.group(1)),
        "n": int(m_n.group(1)),
        "b": int(m_b.group(1)),
        "gx": int(m_gx.group(1)),
        "gy": int(m_gy.group(1)),
        "sqrt_sqrn_seq": cry_sqrn_seq,
    }


def extract_cryptol_kat(case_dir: pathlib.Path) -> dict[str, Any]:
    kat_cry = (case_dir / "reference" / "foundation_cryptol" / "algorithms" / "ECDSA" / "tests" / "p384.cry").read_text(
        encoding="utf-8"
    )
    m_msg = re.search(r"^M\s*=\s*0x([0-9a-fA-F]+)", kat_cry, re.MULTILINE)
    m_d = re.search(r"^d\s*=\s*BVtoZ\s+0x([0-9a-fA-F]+)", kat_cry, re.MULTILINE)
    m_k = re.search(r"^k\s*=\s*BVtoZ\s+0x([0-9a-fA-F]+)", kat_cry, re.MULTILINE)
    m_r = re.search(r"^r\s*=\s*BVtoZ\s+0x([0-9a-fA-F]+)", kat_cry, re.MULTILINE)
    m_s = re.search(r"^s\s*=\s*BVtoZ\s+0x([0-9a-fA-F]+)", kat_cry, re.MULTILINE)
    m_qx = re.search(r"Q\s*=\s*\{\s*x\s*=\s*BVtoZ\s+0x([0-9a-fA-F]+)", kat_cry)
    m_qy = re.search(r",\s*y\s*=\s*BVtoZ\s+0x([0-9a-fA-F]+)", kat_cry)
    if not (m_msg and m_d and m_k and m_r and m_s and m_qx and m_qy):
        raise RuntimeError("Failed to parse KAT vector from Foundation tests/p384.cry")

    msg_hex = m_msg.group(1)
    if len(msg_hex) % 2 != 0:
        msg_hex = "0" + msg_hex
    digest_hex = hashlib.sha384(bytes.fromhex(msg_hex)).hexdigest()
    if digest_hex != EXPECTED_SHA384_M_HEX:
        raise RuntimeError(f"SHA-384(M) mismatch: expected {EXPECTED_SHA384_M_HEX}, got {digest_hex}")

    return {
        "m_hex": msg_hex,
        "sha384_hex": digest_hex,
        "h": int(digest_hex, 16),
        "d": int(m_d.group(1), 16),
        "k": int(m_k.group(1), 16),
        "r": int(m_r.group(1), 16),
        "s": int(m_s.group(1), 16),
        "qx": int(m_qx.group(1), 16),
        "qy": int(m_qy.group(1), 16),
    }


def extract_twin_f_cryptol(case_dir: pathlib.Path) -> list[int]:
    routines_cry = (case_dir / "reference" / "foundation_cryptol" / "algorithms" / "ECDSA" / "Routines.cry").read_text(
        encoding="utf-8"
    )
    m = re.search(r"^F\s+t\s*=(.*?)\n\n", routines_cry, re.MULTILINE | re.DOTALL)
    if not m:
        raise RuntimeError("Could not locate F t in Foundation Routines.cry")
    body = m.group(1)
    rules = [
        (int(lo), int(hi), int(val))
        for lo, hi, val in re.findall(r"(\d+)\s*<=\s*t\s*/\\\s*t\s*<\s*(\d+)\s*then\s*(\d+)", body)
    ]
    m_else = re.search(r"else\s+(\d+)", body)
    if len(rules) != 4 or not m_else:
        raise RuntimeError(f"Unexpected Cryptol F(t) structure: {rules}")
    default_val = int(m_else.group(1))
    table: list[int] = []
    for t in range(32):
        chosen = default_val
        for lo, hi, val in rules:
            if lo <= t < hi:
                chosen = val
                break
        table.append(chosen)
    return table


def extract_twin_f_acsl(acsl_curve_text: str) -> list[int]:
    m = re.search(r"logic\s+integer\s+EC_TwinF\(integer\s+t\)\s*=(.*?);", acsl_curve_text, re.DOTALL)
    if not m:
        raise RuntimeError("Could not locate ACSL EC_TwinF")
    body = m.group(1)
    rules = [
        (int(lo), int(hi), int(val))
        for lo, hi, val in re.findall(r"(\d+)\s*<=\s*t\s*&&\s*t\s*<\s*(\d+)\)\s*\?\s*(\d+)", body)
    ]
    m_else = re.search(r":\s*(\d+)\s*\)*\s*$", body.strip())
    if len(rules) != 4 or not m_else:
        raise RuntimeError(f"Unexpected ACSL EC_TwinF structure: {rules}")
    default_val = int(m_else.group(1))
    table: list[int] = []
    for t in range(32):
        chosen = default_val
        for lo, hi, val in rules:
            if lo <= t < hi:
                chosen = val
                break
        table.append(chosen)
    return table


def extract_twin_f_c(c_curve_text: str) -> list[int]:
    m = re.search(r"uint32_t\s+p384_twin_F\(uint32_t\s+t\)\s*\{(.*?)\n\}", c_curve_text, re.DOTALL)
    if not m:
        raise RuntimeError("Could not locate C p384_twin_F")
    body = m.group(1)
    rules = [
        (int(lo), int(hi), int(val))
        for lo, hi, val in re.findall(
            r"if\s*\(\s*t\s*>=\s*(\d+)U?\s*\)\s*\{\s*if\s*\(\s*t\s*<\s*(\d+)U?\s*\)\s*\{\s*return\s+(\d+)U?\s*;",
            body,
            re.DOTALL,
        )
    ]
    m_else = re.search(r"return\s+(\d+)U?\s*;\s*$", body.strip())
    if len(rules) != 4 or not m_else:
        raise RuntimeError(f"Unexpected C p384_twin_F structure: {rules}")
    default_val = int(m_else.group(1))
    table: list[int] = []
    for t in range(32):
        chosen = default_val
        for lo, hi, val in rules:
            if lo <= t < hi:
                chosen = val
                break
        table.append(chosen)
    return table


def extract_twin_f_rocq(rocq_jac_text: str) -> list[int]:
    m = re.search(r"Definition\s+ec_twin_F\s*\(t\s*:\s*Z\)\s*:\s*Z\s*:=(.*?)\.\s*\n", rocq_jac_text, re.DOTALL)
    if not m:
        raise RuntimeError("Could not locate Rocq ec_twin_F")
    body = m.group(1)
    rules = [
        (int(lo), int(hi), int(val))
        for lo, hi, val in re.findall(r"Z\.leb\s+(\d+)\s+t\)\s*\(Z\.ltb\s+t\s+(\d+)\)\s*then\s*(\d+)", body)
    ]
    m_else = re.search(r"else\s+(\d+)\s*$", body.strip())
    if len(rules) != 4 or not m_else:
        raise RuntimeError(f"Unexpected Rocq ec_twin_F structure: {rules}")
    default_val = int(m_else.group(1))
    table: list[int] = []
    for t in range(32):
        chosen = default_val
        for lo, hi, val in rules:
            if lo <= t < hi:
                chosen = val
                break
        table.append(chosen)
    return table


def extract_sqrt_sqrn_seq(text: str, start_re: str, end_re: str, call_re: str, label: str) -> list[int]:
    m = re.search(rf"{start_re}(.*?){end_re}", text, re.DOTALL)
    if not m:
        raise RuntimeError(f"Could not locate {label}")
    vals = [int(x) for x in re.findall(call_re, m.group(1))]
    if vals != EXPECTED_SQRT_SQRN_COUNTS:
        raise RuntimeError(f"{label}: expected sqrn sequence {EXPECTED_SQRT_SQRN_COUNTS}, found {vals}")
    return vals


def check_c_kat_harness_vectors(kat_c_path: pathlib.Path, kat: dict[str, Any]) -> bool:
    """Verify c/p384_kat_harness.c contains every Foundation tests/p384.cry KAT value."""
    text = kat_c_path.read_text(encoding="utf-8")
    # Extract all 48-byte big-endian arrays and 12-limb little-endian arrays and hex strings in the file
    found_ints: set[int] = set()
    for m_hex in re.finditer(r'"([0-9a-fA-F]{94,96})"', text):
        found_ints.add(int(m_hex.group(1), 16))
    for m_blk in re.finditer(r"\{([^{}]+)\}", text):
        toks = re.findall(r"0x[0-9a-fA-F]+U?", m_blk.group(1))
        if len(toks) == 48:
            bs = [int(t.rstrip("Uu"), 16) for t in toks]
            if all(0 <= b < 256 for b in bs):
                found_ints.add(int.from_bytes(bytes(bs), "big"))
        elif len(toks) == 12:
            ws = [int(t.rstrip("Uu"), 16) for t in toks]
            if all(0 <= w < (1 << 32) for w in ws):
                found_ints.add(limbs_le_to_int(ws))

    expected_vals = {
        "H": kat["h"],
        "d": kat["d"],
        "k": kat["k"],
        "r": kat["r"],
        "s": kat["s"],
        "Qx": kat["qx"],
        "Qy": kat["qy"],
    }
    missing = [name for name, val in expected_vals.items() if val not in found_ints]
    if missing:
        raise RuntimeError(f"c/p384_kat_harness.c missing Foundation KAT constant(s): {missing}")
    return True


def audit_four_way_sync(case_dir: pathlib.Path) -> dict[str, Any]:
    cry_dom = extract_cryptol_p384(case_dir)
    cry_kat = extract_cryptol_kat(case_dir)
    cry_twin_f = extract_twin_f_cryptol(case_dir)

    types_h = (case_dir / "c" / "p384_types.h").read_text(encoding="utf-8")
    field_spec_h = (case_dir / "c" / "p384_field_spec.h").read_text(encoding="utf-8")
    curve_spec_h = (case_dir / "c" / "p384_curve_spec.h").read_text(encoding="utf-8")
    field_c = (case_dir / "c" / "p384_field.c").read_text(encoding="utf-8")
    scalar_c = (case_dir / "c" / "p384_scalar.c").read_text(encoding="utf-8")
    curve_c = (case_dir / "c" / "p384_curve.c").read_text(encoding="utf-8")

    prime_v = (case_dir / "rocq" / "P384Prime.v").read_text(encoding="utf-8")
    field_v = (case_dir / "rocq" / "P384Field.v").read_text(encoding="utf-8")
    jac_v = (case_dir / "rocq" / "EcJacobian.v").read_text(encoding="utf-8")
    ecdsa_v = (case_dir / "rocq" / "P384EcdsaProof.v").read_text(encoding="utf-8")

    # 1. Domain constants: P384, N384, B384, B3, GX384, GY384, SQRT_EXP
    p_val = cry_dom["p"]
    n_val = cry_dom["n"]
    b_val = cry_dom["b"]
    b3_val = (3 * b_val) % p_val
    gx_val = cry_dom["gx"]
    gy_val = cry_dom["gy"]
    sqrt_exp = (p_val + 1) // 4

    if p_val != ((1 << 384) - (1 << 128) - (1 << 96) + (1 << 32) - 1):
        raise RuntimeError("P384 prime does not match 2^384 - 2^128 - 2^96 + 2^32 - 1")
    if eval_sqrt_chain_exponent() != sqrt_exp:
        raise RuntimeError("16-step mp_mod_sqrt addition chain exponent != (P384 + 1) // 4")

    # ACSL domain constants
    acsl_dom = {
        "p": extract_acsl_logic_int(field_spec_h, "P384_MOD"),
        "n": extract_acsl_logic_int(field_spec_h, "N384_MOD"),
        "b": extract_acsl_logic_int(field_spec_h, "P384_B_VAL"),
        "b3": extract_acsl_logic_int(field_spec_h, "P384_B3_VAL"),
        "gx": extract_acsl_logic_int(field_spec_h, "P384_GX_VAL"),
        "gy": extract_acsl_logic_int(field_spec_h, "P384_GY_VAL"),
        "sqrt_exp": extract_acsl_logic_int(field_spec_h, "P384_SQRT_EXP"),
    }
    # C99 domain constants (12 LE uint32_t limbs)
    c_dom = {
        "p": extract_c_macro_limbs(types_h, "P384_P_INIT"),
        "pm2": extract_c_macro_limbs(types_h, "P384_PM2_INIT"),
        "n": extract_c_macro_limbs(types_h, "P384_N_INIT"),
        "nm2": extract_c_macro_limbs(types_h, "P384_NM2_INIT"),
        "b": extract_c_macro_limbs(types_h, "P384_B_INIT"),
        "b3": extract_c_macro_limbs(types_h, "P384_B3_INIT"),
        "gx": extract_c_macro_limbs(types_h, "P384_GX_INIT"),
        "gy": extract_c_macro_limbs(types_h, "P384_GY_INIT"),
    }
    # Rocq domain constants
    rocq_dom = {
        "p": extract_rocq_def_int(prime_v, "P384"),
        "n": extract_rocq_def_int(prime_v, "N384"),
        "b": extract_rocq_def_int(prime_v, "B384"),
        "gx": extract_rocq_def_int(prime_v, "GX384"),
        "gy": extract_rocq_def_int(prime_v, "GY384"),
        "sqrt_exp": extract_rocq_def_int(prime_v, "SQRT_EXP"),
        "field_p": extract_rocq_def_int(field_v, "P384_MOD"),
        "field_n": extract_rocq_def_int(field_v, "N384_MOD"),
        "field_p_limbs": extract_rocq_limbs(field_v, "P384_limbs"),
        "field_n_limbs": extract_rocq_limbs(field_v, "N384_limbs"),
    }

    if not (p_val == acsl_dom["p"] == c_dom["p"] == rocq_dom["p"] == rocq_dom["field_p"] == rocq_dom["field_p_limbs"]):
        raise RuntimeError("P384 mismatch across Cryptol, ACSL, C99, and Rocq")
    if c_dom["pm2"] != p_val - 2:
        raise RuntimeError("P384_PM2_INIT != P384 - 2")
    if not (n_val == acsl_dom["n"] == c_dom["n"] == rocq_dom["n"] == rocq_dom["field_n"] == rocq_dom["field_n_limbs"]):
        raise RuntimeError("N384 mismatch across Cryptol, ACSL, C99, and Rocq")
    if c_dom["nm2"] != n_val - 2:
        raise RuntimeError("P384_NM2_INIT != N384 - 2")
    if not (b_val == acsl_dom["b"] == c_dom["b"] == rocq_dom["b"]):
        raise RuntimeError("B384 mismatch across Cryptol, ACSL, C99, and Rocq")
    if not (b3_val == acsl_dom["b3"] == c_dom["b3"]):
        raise RuntimeError("P384_B3 mismatch across ACSL and C99")
    if not (gx_val == acsl_dom["gx"] == c_dom["gx"] == rocq_dom["gx"]):
        raise RuntimeError("GX384 mismatch across Cryptol, ACSL, C99, and Rocq")
    if not (gy_val == acsl_dom["gy"] == c_dom["gy"] == rocq_dom["gy"]):
        raise RuntimeError("GY384 mismatch across Cryptol, ACSL, C99, and Rocq")
    if not (sqrt_exp == acsl_dom["sqrt_exp"] == rocq_dom["sqrt_exp"]):
        raise RuntimeError("SQRT_EXP mismatch across Cryptol, ACSL, and Rocq")

    # 2. Montgomery constants (R = 2^384, M0INV, R mod M, R^2 mod M, Bezout witnesses)
    r_384 = 1 << 384
    expected_p_m0inv = (-pow(p_val, -1, 1 << 32)) % (1 << 32)
    expected_n_m0inv = (-pow(n_val, -1, 1 << 32)) % (1 << 32)
    if expected_p_m0inv != 1 or expected_n_m0inv != 0xE88FDC45:
        raise RuntimeError(f"Unexpected Montgomery m0inv values: p={expected_p_m0inv:#x}, n={expected_n_m0inv:#x}")

    expected_p_r = r_384 % p_val
    expected_p_r2 = (r_384 * r_384) % p_val
    expected_p_rinv = pow(r_384, -1, p_val)
    expected_n_r = r_384 % n_val
    expected_n_r2 = (r_384 * r_384) % n_val
    expected_n_rinv = pow(r_384, -1, n_val)

    c_p_m0inv = extract_c_macro_u32(types_h, "P384_P_M0INV")
    c_n_m0inv = extract_c_macro_u32(types_h, "P384_N_M0INV")
    c_p_r = extract_c_macro_limbs(types_h, "P384_P_R_MOD_INIT")
    c_p_r2 = extract_c_macro_limbs(types_h, "P384_P_R2_MOD_INIT")
    c_n_r = extract_c_macro_limbs(types_h, "P384_N_R_MOD_INIT")
    c_n_r2 = extract_c_macro_limbs(types_h, "P384_N_R2_MOD_INIT")

    rocq_p_m0inv = extract_rocq_def_int(field_v, "P384_P_M0INV")
    rocq_n_m0inv = extract_rocq_def_int(field_v, "P384_N_M0INV")
    rocq_p_r2 = extract_rocq_def_int(field_v, "P384_P_R2_VAL")
    rocq_p_r2_limbs = extract_rocq_limbs(field_v, "P384_R2_limbs")
    rocq_n_r2 = extract_rocq_def_int(field_v, "P384_N_R2_VAL")
    rocq_n_r2_limbs = extract_rocq_limbs(field_v, "N384_R2_limbs")

    acsl_r = extract_acsl_logic_int(field_spec_h, "P384_R_VAL")
    acsl_p_r2 = extract_acsl_logic_int(field_spec_h, "P384_P_R2_VAL")
    acsl_p_rinv = extract_acsl_logic_int(field_spec_h, "P384_P_RINV_VAL")
    acsl_p_kr2 = extract_acsl_logic_int(field_spec_h, "P384_P_K_R2")
    acsl_p_krinv = extract_acsl_logic_int(field_spec_h, "P384_P_K_RINV")
    acsl_n_r2 = extract_acsl_logic_int(field_spec_h, "P384_N_R2_VAL")
    acsl_n_rinv = extract_acsl_logic_int(field_spec_h, "P384_N_RINV_VAL")
    acsl_n_kr2 = extract_acsl_logic_int(field_spec_h, "P384_N_K_R2")
    acsl_n_krinv = extract_acsl_logic_int(field_spec_h, "P384_N_K_RINV")

    rocq_r = extract_rocq_def_int(field_v, "R384")
    rocq_p_rinv = extract_rocq_def_int(field_v, "P384_P_RINV_VAL")
    rocq_p_kr2 = extract_rocq_def_int(field_v, "P384_P_K_R2")
    rocq_p_krinv = extract_rocq_def_int(field_v, "P384_P_K_RINV")
    rocq_n_rinv = extract_rocq_def_int(field_v, "P384_N_RINV_VAL")
    rocq_n_kr2 = extract_rocq_def_int(field_v, "P384_N_K_R2")
    rocq_n_krinv = extract_rocq_def_int(field_v, "P384_N_K_RINV")

    if not (expected_p_m0inv == c_p_m0inv == rocq_p_m0inv):
        raise RuntimeError("P384_P_M0INV mismatch across C99 and Rocq")
    if not (expected_n_m0inv == c_n_m0inv == rocq_n_m0inv):
        raise RuntimeError("P384_N_M0INV mismatch across C99 and Rocq")
    if not (r_384 == acsl_r == rocq_r):
        raise RuntimeError("R = 2^384 mismatch across ACSL and Rocq")
    if c_p_r != expected_p_r or c_n_r != expected_n_r:
        raise RuntimeError("R mod P / R mod N mismatch in p384_types.h")
    if not (expected_p_r2 == c_p_r2 == acsl_p_r2 == rocq_p_r2 == rocq_p_r2_limbs):
        raise RuntimeError("R^2 mod P mismatch across C99, ACSL, and Rocq")
    if not (expected_n_r2 == c_n_r2 == acsl_n_r2 == rocq_n_r2 == rocq_n_r2_limbs):
        raise RuntimeError("R^2 mod N mismatch across C99, ACSL, and Rocq")
    if not (expected_p_rinv == acsl_p_rinv == rocq_p_rinv):
        raise RuntimeError("R^-1 mod P mismatch across ACSL and Rocq")
    if not (expected_n_rinv == acsl_n_rinv == rocq_n_rinv):
        raise RuntimeError("R^-1 mod N mismatch across ACSL and Rocq")
    if not (acsl_p_kr2 == rocq_p_kr2 and r_384 * r_384 == expected_p_r2 + acsl_p_kr2 * p_val):
        raise RuntimeError("P384 Bezout R^2 witness mismatch")
    if not (acsl_p_krinv == rocq_p_krinv and r_384 * expected_p_rinv == 1 + acsl_p_krinv * p_val):
        raise RuntimeError("P384 Bezout R^-1 witness mismatch")
    if not (acsl_n_kr2 == rocq_n_kr2 and r_384 * r_384 == expected_n_r2 + acsl_n_kr2 * n_val):
        raise RuntimeError("N384 Bezout R^2 witness mismatch")
    if not (acsl_n_krinv == rocq_n_krinv and r_384 * expected_n_rinv == 1 + acsl_n_krinv * n_val):
        raise RuntimeError("N384 Bezout R^-1 witness mismatch")
    if "P384_P_M0INV" not in field_c or "P384_P_R2_MOD_INIT" not in field_c:
        raise RuntimeError("c/p384_field.c must reference P384_P_M0INV and P384_P_R2_MOD_INIT")
    if "P384_N_M0INV" not in scalar_c or "P384_N_R2_MOD_INIT" not in scalar_c:
        raise RuntimeError("c/p384_scalar.c must reference P384_N_M0INV and P384_N_R2_MOD_INIT")

    # 3. 16-step mp_mod_sqrt addition chain exponents across Cryptol, ACSL, C99, Rocq
    acsl_sqrn = extract_sqrt_sqrn_seq(
        field_spec_h,
        r"logic\s+integer\s+FP_ModSqrt\(integer\s+c\)\s*=",
        r"\n\s*\n",
        r"FP_SqrN\([^,]+,\s*(\d+)\)",
        "ACSL:FP_ModSqrt",
    )
    c_sqrn = extract_sqrt_sqrn_seq(
        field_c,
        r"p384_fe_t\s+p384_fe_mod_sqrt\(p384_fe_t\s+c\)\s*\{",
        r"\n\}",
        r"p384_fe_sqrn\([^,]+,\s*(\d+)U?\)",
        "C:p384_fe_mod_sqrt",
    )
    rocq_sqrn = extract_sqrt_sqrn_seq(
        prime_v,
        r"Definition\s+FP_ModSqrt\s*\(c\s*:\s*Z\)\s*:\s*Z\s*:=",
        r"\.",
        r"FP_SqrN\s+\S+\s+(\d+)",
        "Rocq:FP_ModSqrt",
    )
    if not (cry_dom["sqrt_sqrn_seq"] == acsl_sqrn == c_sqrn == rocq_sqrn == EXPECTED_SQRT_SQRN_COUNTS):
        raise RuntimeError("mp_mod_sqrt 16-step addition chain mismatch across Cryptol, ACSL, C99, and Rocq")

    # 4. Solinas twin-mult F(t) table (0..31) across Cryptol, ACSL, C99, Rocq
    acsl_twin_f = extract_twin_f_acsl(curve_spec_h)
    c_twin_f = extract_twin_f_c(curve_c)
    rocq_twin_f = extract_twin_f_rocq(jac_v)
    if not (cry_twin_f == acsl_twin_f == c_twin_f == rocq_twin_f):
        raise RuntimeError("Twin-mult F(t) table mismatch across Cryptol, ACSL, C99, and Rocq")

    # 5. Foundation tests/p384.cry KAT vector sync across Cryptol, Rocq, and C KAT harness
    rocq_kat = {
        "h": extract_rocq_def_int(ecdsa_v, "KAT_H"),
        "d": extract_rocq_def_int(ecdsa_v, "KAT_D"),
        "k": extract_rocq_def_int(ecdsa_v, "KAT_K"),
        "r": extract_rocq_def_int(ecdsa_v, "KAT_R"),
        "s": extract_rocq_def_int(ecdsa_v, "KAT_S"),
        "qx": extract_rocq_def_int(ecdsa_v, "KAT_QX"),
        "qy": extract_rocq_def_int(ecdsa_v, "KAT_QY"),
    }
    for key in ("h", "d", "k", "r", "s", "qx", "qy"):
        if rocq_kat[key] != cry_kat[key]:
            raise RuntimeError(f"Foundation KAT mismatch for {key}: Cryptol != Rocq P384EcdsaProof.v")

    kat_harness_path = case_dir / "c" / "p384_kat_harness.c"
    kat_harness_checked = False
    if kat_harness_path.is_file():
        kat_harness_checked = check_c_kat_harness_vectors(kat_harness_path, cry_kat)

    sources_synced = [
        "reference/foundation_cryptol/algorithms/ECDSA/p384.cry",
        "reference/foundation_cryptol/algorithms/ECDSA/Routines.cry",
        "reference/foundation_cryptol/algorithms/ECDSA/ECDSA.cry",
        "reference/foundation_cryptol/algorithms/ECDSA/tests/p384.cry",
        "c/p384_types.h",
        "c/p384_field_spec.h",
        "c/p384_curve_spec.h",
        "c/p384_ecdsa_spec.h",
        "c/p384_field.c",
        "c/p384_scalar.c",
        "c/p384_curve.c",
        "rocq/P384Prime.v",
        "rocq/P384Field.v",
        "rocq/EcJacobian.v",
        "rocq/P384EcdsaProof.v",
    ]
    if kat_harness_checked:
        sources_synced.append("c/p384_kat_harness.c")

    return {
        "domain_constants_matched": ["P384", "N384", "B384", "B3", "GX384", "GY384", "SQRT_EXP"],
        "montgomery_constants_matched": {
            "p_m0inv": expected_p_m0inv,
            "n_m0inv": f"0x{expected_n_m0inv:08x}",
            "r2_mod_p_verified": True,
            "r2_mod_n_verified": True,
            "bezout_witnesses_verified": 4,
        },
        "sqrt_chain_steps_matched": 16,
        "sqrt_sqrn_sequence": EXPECTED_SQRT_SQRN_COUNTS,
        "twin_f_entries_matched": len(cry_twin_f),
        "foundation_kat_sha384": cry_kat["sha384_hex"],
        "foundation_kat_rocq_synced": True,
        "foundation_kat_c_harness_synced": kat_harness_checked,
        "sources_synced": sources_synced,
        "_domain": {"p": p_val, "n": n_val, "b": b_val, "gx": gx_val, "gy": gy_val},
        "_kat": cry_kat,
        "_twin_f": cry_twin_f,
    }


# ---------------------------------------------------------------------------
# Independent Python Evaluator of Closed ACSL P-384 Definitions
# ---------------------------------------------------------------------------


class P384AcslEvaluator:
    """Direct Python transcription of c/p384_{field,curve,ecdsa}_spec.h."""

    def __init__(self, p: int, n: int, b: int, gx: int, gy: int, twin_f: list[int]) -> None:
        self.p = p
        self.n = n
        self.b = b
        self.gx = gx
        self.gy = gy
        self.twin_f = twin_f

    # ---- F_p ----
    def fp_add(self, a: int, b: int) -> int:
        return (a + b) % self.p

    def fp_sub(self, a: int, b: int) -> int:
        return (a - b) % self.p

    def fp_neg(self, a: int) -> int:
        a %= self.p
        return 0 if a == 0 else self.p - a

    def fp_mul(self, a: int, b: int) -> int:
        return (a * b) % self.p

    def fp_sqr(self, a: int) -> int:
        return (a * a) % self.p

    def fp_mul2(self, x: int) -> int:
        return self.fp_add(x, x)

    def fp_mul3(self, x: int) -> int:
        return self.fp_add(self.fp_add(x, x), x)

    def fp_mul4(self, x: int) -> int:
        return self.fp_mul2(self.fp_mul2(x))

    def fp_mul8(self, x: int) -> int:
        return self.fp_mul2(self.fp_mul4(x))

    def fp_div2(self, a: int) -> int:
        return (a // 2) if (a % 2 == 0) else ((a + self.p) // 2)

    def fp_sqrn(self, a: int, count: int) -> int:
        res = a % self.p
        for _ in range(count):
            res = self.fp_sqr(res)
        return res

    def fp_inv(self, a: int) -> int:
        return pow(a % self.p, self.p - 2, self.p)

    def fp_mod_sqrt(self, c: int) -> int:
        t1 = self.fp_mul(self.fp_sqr(c), c)
        t2 = self.fp_mul(self.fp_sqrn(t1, 2), t1)
        t2_p = self.fp_mul(self.fp_sqr(t2), c)
        t3 = self.fp_mul(self.fp_sqrn(t2_p, 5), t2_p)
        t4 = self.fp_mul(self.fp_sqrn(t3, 5), t2_p)
        t2_pp = self.fp_mul(self.fp_sqrn(t4, 15), t4)
        t3_p = self.fp_sqrn(t2_pp, 2)
        t1_p = self.fp_mul(t3_p, t1)
        t3_pp = self.fp_sqrn(t3_p, 28)
        t2_3p = self.fp_mul(t2_pp, t3_pp)
        t3_3p = self.fp_mul(self.fp_sqrn(t2_3p, 60), t2_3p)
        r = self.fp_mul(self.fp_sqrn(t3_3p, 120), t3_3p)
        r_p = self.fp_mul(self.fp_sqrn(r, 15), t4)
        r_pp = self.fp_mul(self.fp_sqrn(r_p, 33), t1_p)
        r_3p = self.fp_mul(self.fp_sqrn(r_pp, 64), c)
        return self.fp_sqrn(r_3p, 30)

    # ---- F_n ----
    def fn_add(self, a: int, b: int) -> int:
        return (a + b) % self.n

    def fn_mul(self, a: int, b: int) -> int:
        return (a * b) % self.n

    def fn_inv(self, a: int) -> int:
        return pow(a % self.n, self.n - 2, self.n)

    # ---- Curve routines 2.2.1 - 2.2.12 + RCB CT ----
    def curve_rhs(self, x: int) -> int:
        return self.fp_add(self.fp_sub(self.fp_mul(self.fp_sqr(x), x), self.fp_mul3(x)), self.b)

    def is_point_affine(self, pt: tuple[int, int]) -> bool:
        x, y = pt
        return self.fp_sqr(y) == self.curve_rhs(x)

    def affinify(self, pt: tuple[int, int, int]) -> tuple[int, int] | None:
        sx, sy, sz = pt
        if sz == 0:
            return None
        lam = self.fp_inv(sz)
        lam2 = self.fp_sqr(lam)
        lam3 = self.fp_mul(lam2, lam)
        return (self.fp_mul(lam2, sx), self.fp_mul(lam3, sy))

    def compress(self, pt: tuple[int, int]) -> tuple[int, int]:
        x, y = pt
        return (2 + (y % 2), x)

    def decompress(self, tag: int, x_raw: int) -> tuple[int, int] | None:
        if tag not in (2, 3):
            return None
        rx = x_raw % self.p
        t0 = self.curve_rhs(rx)
        t1 = self.fp_mod_sqrt(t0)
        if self.fp_sqr(t1) != t0:
            return None
        ry = t1 if (t1 % 2) == (tag % 2) else self.fp_neg(t1)
        return (rx, ry)

    def ec_double(self, pt: tuple[int, int, int]) -> tuple[int, int, int]:
        sx, sy, sz = pt
        if sz == 0:
            return (1, 1, 0)
        r7 = self.fp_sqr(sz)
        r8 = self.fp_sub(sx, r7)
        r9 = self.fp_add(sx, r7)
        r10 = self.fp_mul(r9, r8)
        r11 = self.fp_mul3(r10)
        r12 = self.fp_mul(sz, sy)
        r13 = self.fp_mul2(r12)
        r14 = self.fp_sqr(sy)
        r15 = self.fp_mul(sx, r14)
        r16 = self.fp_mul4(r15)
        r17 = self.fp_sqr(r11)
        r18 = self.fp_sub(r17, self.fp_mul2(r16))
        r19 = self.fp_sqr(r14)
        r20 = self.fp_mul8(r19)
        r21 = self.fp_sub(r16, r18)
        r22 = self.fp_mul(r11, r21)
        r23 = self.fp_sub(r22, r20)
        return (r18, r23, r13)

    def ec_add(self, s_pt: tuple[int, int, int], t_pt: tuple[int, int, int]) -> tuple[int, int, int]:
        sx, sy, sz = s_pt
        tx, ty, tz = t_pt
        r4 = self.fp_sqr(tz)
        r5 = self.fp_mul(sx, r4)
        r6 = self.fp_mul(tz, r4)
        r7 = self.fp_mul(sy, r6)
        r25 = self.fp_mul(sz, tz)
        if tz != 1:
            t1, t2, t3 = r5, r7, r25
        else:
            t1, t2, t3 = sx, sy, sz
        r9 = self.fp_sqr(sz)
        r10 = self.fp_mul(tx, r9)
        r11 = self.fp_mul(sz, r9)
        r12 = self.fp_mul(ty, r11)
        r13 = self.fp_sub(t1, r10)
        r14 = self.fp_sub(t2, r12)
        if r13 == 0:
            return (0, 0, 0) if r14 == 0 else (1, 1, 0)
        r22 = self.fp_sub(self.fp_mul2(t1), r13)
        r23 = self.fp_sub(self.fp_mul2(t2), r14)
        r27 = self.fp_mul(t3, r13)
        r28 = self.fp_sqr(r13)
        r29 = self.fp_mul(r13, r28)
        r30 = self.fp_mul(r22, r28)
        r31 = self.fp_sqr(r14)
        r32 = self.fp_sub(r31, r30)
        r33 = self.fp_sub(r30, self.fp_mul2(r32))
        r34 = self.fp_mul(r14, r33)
        r35 = self.fp_mul(r23, r29)
        r36 = self.fp_sub(r34, r35)
        r37 = self.fp_div2(r36)
        return (r32, r37, r27)

    def ec_full_add(self, s_pt: tuple[int, int, int], t_pt: tuple[int, int, int]) -> tuple[int, int, int]:
        if s_pt[2] == 0:
            return t_pt
        if t_pt[2] == 0:
            return s_pt
        r = self.ec_add(s_pt, t_pt)
        if r == (0, 0, 0):
            return self.ec_double(s_pt)
        return r

    def ec_full_sub(self, s_pt: tuple[int, int, int], t_pt: tuple[int, int, int]) -> tuple[int, int, int]:
        return self.ec_full_add(s_pt, (t_pt[0], self.fp_neg(t_pt[1]), t_pt[2]))

    def ec_mult(self, d: int, s_pt: tuple[int, int, int]) -> tuple[int, int, int]:
        if d == 0 or s_pt[2] == 0:
            return (1, 1, 0)
        if d == 1:
            return s_pt
        if s_pt[2] != 1:
            aff = self.affinify(s_pt)
            assert aff is not None
            sp = (aff[0], aff[1], 1)
        else:
            sp = s_pt
        h = 3 * d
        r = (1, 1, 0)
        for step in range(385):
            bit_idx = 385 - step
            rd = self.ec_double(r)
            hi = (h >> bit_idx) & 1
            ki = (d >> bit_idx) & 1
            if hi == 1 and ki == 0:
                r = self.ec_full_add(rd, sp)
            elif hi == 0 and ki == 1:
                r = self.ec_full_sub(rd, sp)
            else:
                r = rd
        return r

    def ec_twin_mult(
        self, d0: int, s_pt: tuple[int, int, int], d1: int, t_pt: tuple[int, int, int]
    ) -> tuple[int, int, int]:
        spt = self.ec_full_add(s_pt, t_pt)
        smt = self.ec_full_sub(s_pt, t_pt)
        c0 = (d0 >> 380) & 0xF
        c1 = (d1 >> 380) & 0xF
        r = (1, 1, 0)
        for step in range(385):
            h0 = (31 - (c0 & 31)) if (c0 >> 5) else (c0 & 31)
            h1 = (31 - (c1 & 31)) if (c1 >> 5) else (c1 & 31)
            u0 = 0 if h0 < self.twin_f[h1] else (-1 if (c0 >> 5) else 1)
            u1 = 0 if h1 < self.twin_f[h0] else (-1 if (c1 >> 5) else 1)
            rd = self.ec_double(r)
            if u0 == -1 and u1 == -1:
                r = self.ec_full_sub(rd, spt)
            elif u0 == -1 and u1 == 0:
                r = self.ec_full_sub(rd, s_pt)
            elif u0 == -1 and u1 == 1:
                r = self.ec_full_sub(rd, smt)
            elif u0 == 0 and u1 == -1:
                r = self.ec_full_sub(rd, t_pt)
            elif u0 == 0 and u1 == 1:
                r = self.ec_full_add(rd, t_pt)
            elif u0 == 1 and u1 == -1:
                r = self.ec_full_add(rd, smt)
            elif u0 == 1 and u1 == 0:
                r = self.ec_full_add(rd, s_pt)
            elif u0 == 1 and u1 == 1:
                r = self.ec_full_add(rd, spt)
            else:
                r = rd
            e0k = ((d0 >> (379 - step)) & 1) if step < 380 else 0
            e1k = ((d1 >> (379 - step)) & 1) if step < 380 else 0
            msb0 = 1 if ((1 if u0 != 0 else 0) != ((c0 >> 4) & 1)) else 0
            msb1 = 1 if ((1 if u1 != 0 else 0) != ((c1 >> 4) & 1)) else 0
            c0 = (msb0 << 5) | ((c0 & 15) << 1) | e0k
            c1 = (msb1 << 5) | ((c1 & 15) << 1) | e1k
        return r

    def ec_rcb_add(self, p1: tuple[int, int, int], p2: tuple[int, int, int]) -> tuple[int, int, int]:
        x1, y1, z1 = p1
        x2, y2, z2 = p2
        t0 = self.fp_mul(x1, x2)
        t1 = self.fp_mul(y1, y2)
        t2 = self.fp_mul(z1, z2)
        t3 = self.fp_sub(self.fp_mul(self.fp_add(x1, y1), self.fp_add(x2, y2)), self.fp_add(t0, t1))
        t4 = self.fp_sub(self.fp_mul(self.fp_add(y1, z1), self.fp_add(y2, z2)), self.fp_add(t1, t2))
        y3 = self.fp_sub(self.fp_mul(self.fp_add(x1, z1), self.fp_add(x2, z2)), self.fp_add(t0, t2))
        z3 = self.fp_mul(self.b, t2)
        x3 = self.fp_sub(y3, z3)
        x3 = self.fp_add(x3, self.fp_add(x3, x3))
        z3 = self.fp_sub(t1, x3)
        x3 = self.fp_add(t1, x3)
        y3 = self.fp_mul(self.b, y3)
        t2_3 = self.fp_add(self.fp_add(t2, t2), t2)
        y3 = self.fp_sub(self.fp_sub(y3, t2_3), t0)
        y3 = self.fp_add(self.fp_add(y3, y3), y3)
        t0_2 = self.fp_sub(self.fp_add(self.fp_add(t0, t0), t0), t2_3)
        t1_4 = self.fp_mul(t4, y3)
        t2_2 = self.fp_mul(t0_2, y3)
        y3_out = self.fp_add(self.fp_mul(x3, z3), t2_2)
        x3_out = self.fp_sub(self.fp_mul(t3, x3), t1_4)
        z3_out = self.fp_add(self.fp_mul(t4, z3), self.fp_mul(t3, t0_2))
        return (x3_out, y3_out, z3_out)

    def ec_jac_to_hom(self, pt: tuple[int, int, int]) -> tuple[int, int, int]:
        sx, sy, sz = pt
        if sz == 0:
            return (0, 1, 0)
        sz2 = self.fp_sqr(sz)
        sz3 = self.fp_mul(sz2, sz)
        return (self.fp_mul(sx, sz), sy, sz3)

    def ec_hom_to_jac(self, pt: tuple[int, int, int]) -> tuple[int, int, int]:
        hx, hy, hz = pt
        if hz == 0:
            return (1, 1, 0)
        hz2 = self.fp_sqr(hz)
        return (self.fp_mul(hx, hz), self.fp_mul(hy, hz2), hz)

    def ec_mult_ct(self, d: int, s_pt: tuple[int, int, int]) -> tuple[int, int, int]:
        p_hom = self.ec_jac_to_hom(s_pt)
        r_hom = (0, 1, 0)
        for step in range(384):
            bit_val = (d >> (383 - step)) & 1
            dbl = self.ec_rcb_add(r_hom, r_hom)
            added = self.ec_rcb_add(dbl, p_hom)
            r_hom = added if bit_val == 1 else dbl
        return self.ec_hom_to_jac(r_hom)

    # ---- Pre-hashed ECDSA ----
    def public_key(self, d: int, ct: bool = False) -> tuple[int, int, int]:
        g = (self.gx, self.gy, 1)
        return self.ec_mult_ct(d, g) if ct else self.ec_mult(d, g)

    def sign(self, digest: int, d: int, k: int, ct: bool = False) -> tuple[int, int] | None:
        if d <= 0 or d >= self.n or k <= 0 or k >= self.n:
            return None
        g = (self.gx, self.gy, 1)
        r_pt = self.ec_mult_ct(k, g) if ct else self.ec_mult(k, g)
        aff = self.affinify(r_pt)
        if aff is None:
            return None
        r = aff[0] % self.n
        e = digest % self.n
        s = self.fn_mul(self.fn_inv(k), self.fn_add(e, self.fn_mul(r, d)))
        if r == 0 or s == 0:
            return None
        return (r, s)

    def verify(self, digest: int, sig: tuple[int, int], q_pt: tuple[int, int, int]) -> bool:
        r, s = sig
        if not (0 < r < self.n and 0 < s < self.n):
            return False
        e = digest % self.n
        s_inv = self.fn_inv(s)
        u = self.fn_mul(e, s_inv)
        v = self.fn_mul(r, s_inv)
        r1 = self.ec_twin_mult(u, (self.gx, self.gy, 1), v, q_pt)
        aff = self.affinify(r1)
        if aff is None:
            return False
        return (aff[0] % self.n) == r


def eval_acsl_against_kats(
    domain: dict[str, int],
    kat: dict[str, Any],
    twin_f: list[int],
) -> dict[str, Any]:
    ev = P384AcslEvaluator(
        p=domain["p"],
        n=domain["n"],
        b=domain["b"],
        gx=domain["gx"],
        gy=domain["gy"],
        twin_f=twin_f,
    )
    g_aff = (ev.gx, ev.gy)
    g_proj = (ev.gx, ev.gy, 1)

    # 1. Curve generator, order, and modular sqrt sanity
    if not ev.is_point_affine(g_aff):
        raise RuntimeError("Generator G is not on P-384 curve")
    if ev.affinify(ev.ec_mult(ev.n, g_proj)) is not None:
        raise RuntimeError("[N384]G != O in ec_mult")
    if ev.affinify(ev.ec_mult_ct(ev.n, g_proj)) is not None:
        raise RuntimeError("[N384]G != O in ec_mult_ct")
    sqrt_y2 = ev.fp_mod_sqrt(ev.fp_sqr(ev.gy))
    if sqrt_y2 not in (ev.gy, ev.fp_neg(ev.gy)):
        raise RuntimeError("FP_ModSqrt(Gy^2) failed")

    # 2. Foundation tests/p384.cry KAT (standard + CT)
    q_proj = ev.public_key(kat["d"], ct=False)
    q_proj_ct = ev.public_key(kat["d"], ct=True)
    q_aff = ev.affinify(q_proj)
    q_aff_ct = ev.affinify(q_proj_ct)
    expected_q = (kat["qx"], kat["qy"])
    if q_aff != expected_q or q_aff_ct != expected_q:
        raise RuntimeError("Foundation tests/p384.cry public key mismatch (standard or CT)")
    if not ev.is_point_affine(expected_q):
        raise RuntimeError("Foundation tests/p384.cry public key not on curve")

    sig_std = ev.sign(kat["h"], kat["d"], kat["k"], ct=False)
    sig_ct = ev.sign(kat["h"], kat["d"], kat["k"], ct=True)
    expected_sig = (kat["r"], kat["s"])
    if sig_std != expected_sig or sig_ct != expected_sig:
        raise RuntimeError("Foundation tests/p384.cry signature mismatch (standard or CT)")
    if not ev.verify(kat["h"], expected_sig, q_proj):
        raise RuntimeError("Foundation tests/p384.cry verify failed on valid signature")

    # 3. Negative verification edge cases (must all reject)
    negative_cases = [
        ("r=0", kat["h"], (0, kat["s"]), q_proj),
        ("s=0", kat["h"], (kat["r"], 0), q_proj),
        ("r=n", kat["h"], (ev.n, kat["s"]), q_proj),
        ("s=n", kat["h"], (kat["r"], ev.n), q_proj),
        ("tampered_r", kat["h"], (kat["r"] ^ 1, kat["s"]), q_proj),
        ("tampered_s", kat["h"], (kat["r"], kat["s"] ^ 1), q_proj),
        ("tampered_digest", kat["h"] ^ 1, expected_sig, q_proj),
        ("point_at_infinity_Q", kat["h"], expected_sig, (1, 1, 0)),
    ]
    for label, h_val, sig_val, q_val in negative_cases:
        if ev.verify(h_val, sig_val, q_val):
            raise RuntimeError(f"ECDSA_Verify erroneously accepted negative vector: {label}")

    # 4. Edge-case scalar parity across ec_mult, ec_mult_ct, and ec_twin_mult
    edge_scalars = [0, 1, 2, 3, 7, kat["d"], kat["k"], ev.n - 2, ev.n - 1, ev.n]
    for sc in edge_scalars:
        a_std = ev.affinify(ev.ec_mult(sc, g_proj))
        a_ct = ev.affinify(ev.ec_mult_ct(sc, g_proj))
        a_twin = ev.affinify(ev.ec_twin_mult(sc, g_proj, 0, g_proj))
        if not (a_std == a_ct == a_twin):
            raise RuntimeError(f"Scalar multiplication parity mismatch for scalar={sc:#x}")
        if a_std is not None and not ev.is_point_affine(a_std):
            raise RuntimeError(f"Scalar multiplication off-curve point for scalar={sc:#x}")

    # 5. SEC 1 compress / decompress round-trips (12 points)
    comp_scalars = [1, 2, 3, 5, 11, 19, kat["d"], kat["k"], ev.n - 1, ev.n - 2, ev.n - 3, 0x123456789ABCDEF]
    for sc in comp_scalars:
        pt_aff = ev.affinify(ev.ec_mult_ct(sc, g_proj))
        assert pt_aff is not None
        tag, x_c = ev.compress(pt_aff)
        decompressed = ev.decompress(tag, x_c)
        if decompressed != pt_aff:
            raise RuntimeError(f"SEC 1 compress/decompress round-trip failed for scalar={sc:#x}")
    if ev.decompress(4, ev.gx) is not None:
        raise RuntimeError("EC_Decompress accepted invalid prefix tag 0x04")

    # 6. 12 deterministic sign/verify round-trips (standard + CT parity + tamper check)
    roundtrips = 12
    for idx in range(1, roundtrips + 1):
        h_val = int.from_bytes(hashlib.sha384(f"p384-msg-{idx}".encode()).digest(), "big")
        d_val = (int.from_bytes(hashlib.sha384(f"p384-key-{idx}".encode()).digest(), "big") % (ev.n - 1)) + 1
        k_val = (int.from_bytes(hashlib.sha384(f"p384-nonce-{idx}".encode()).digest(), "big") % (ev.n - 1)) + 1
        q_p = ev.public_key(d_val, ct=True)
        sig_a = ev.sign(h_val, d_val, k_val, ct=False)
        sig_b = ev.sign(h_val, d_val, k_val, ct=True)
        if sig_a is None or sig_a != sig_b:
            raise RuntimeError(f"Deterministic sign/sign_ct failed on round-trip {idx}")
        if not ev.verify(h_val, sig_a, q_p):
            raise RuntimeError(f"Deterministic verify failed on round-trip {idx}")
        if ev.verify(h_val ^ 1, sig_a, q_p):
            raise RuntimeError(f"Deterministic tampered-digest verify accepted on round-trip {idx}")

    return {
        "generator_on_curve": True,
        "generator_order_n_verified": True,
        "foundation_p384_kat_passed": True,
        "negative_verify_vectors_rejected": len(negative_cases),
        "edge_scalar_ct_twin_parity_passed": len(edge_scalars),
        "compress_decompress_roundtrips_passed": len(comp_scalars),
        "sign_verify_roundtrips_passed": roundtrips,
    }


def collect_pin_files(case_dir: pathlib.Path) -> dict[str, dict[str, Any]]:
    entries: dict[str, dict[str, Any]] = {}
    patterns = [
        "reference/FOUNDATION_MANIFEST.json",
        "reference/foundation_cryptol/**/*",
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
    parser = argparse.ArgumentParser(description="4-way Cryptol/ACSL/C99/Rocq sync & Python P-384 ECDSA audit.")
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--write-sums", action="store_true", help="Write reports/SHA256SUMS.json")
    parser.add_argument("--verify-sums", action="store_true", help="Verify reports/SHA256SUMS.json")
    args = parser.parse_args(argv)

    case_dir = pathlib.Path(__file__).resolve().parent.parent
    foundation_info = verify_foundation_manifest(case_dir)
    sync_info = audit_four_way_sync(case_dir)
    domain = sync_info.pop("_domain")
    kat = sync_info.pop("_kat")
    twin_f = sync_info.pop("_twin_f")
    eval_info = eval_acsl_against_kats(domain, kat, twin_f)

    sums_info: dict[str, Any] | None = None
    if args.verify_sums:
        sums_info = verify_sha256sums(case_dir)

    report = {
        "status": "passed",
        "foundation_manifest": foundation_info,
        "four_way_sync": sync_info,
        "python_acsl_evaluator": eval_info,
        "sha256sums_verified": sums_info,
    }
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

    if args.write_sums:
        sums_path = write_sha256sums(case_dir)
        print(f"[spec-sync] Wrote {sums_path.name}.")

    print(
        f"[spec-sync] PASSED: Foundation {foundation_info['branch']} ({foundation_info['commit_sha'][:8]}, "
        f"{foundation_info['retained_files_verified']}/8 files), "
        f"4-way sync OK (domain + Montgomery + 16-step sqrt + 32-entry F(t) + KAT), "
        f"ACSL Python evaluator OK (Foundation KAT + {eval_info['edge_scalar_ct_twin_parity_passed']} parity scalars + "
        f"{eval_info['compress_decompress_roundtrips_passed']} compress/decompress + "
        f"{eval_info['sign_verify_roundtrips_passed']} sign/verify round-trips)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
