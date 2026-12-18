#!/usr/bin/env python3
"""Adversarial 16-mutant fail-closed rejection suite for ecgdsa-case-study.

Applies 16 isolated single-defect mutations (8 brainpoolP256r1 + 8 brainpoolP384r1)
to temporary copies of the dual-curve BSI TR-03111 ECGDSA C99 sources (never modifying
the source tree) and asserts that:
  1. Frama-C WP + RTE (with all 12 canonical proved .mlw theories overlaid)
     rejects the mutated function's contract obligation (non-valid > 0).
  2. The corresponding curve's standalone ECGDSA KAT harness rejects the mutated
     binary (exit_code != 0).
Writes reports/mutants_report.json.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import shutil
import subprocess
import tempfile
import time
from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class MutantSpec:
    mutant_id: str
    description: str
    target_file: str
    target_function: str
    old_snippet: str
    new_snippet: str
    curve: str = "brainpoolP256r1"
    regex_pattern: str | None = None
    regex_replacement: str | None = None


MUTANTS: tuple[MutantSpec, ...] = (
    MutantSpec(
        mutant_id="mut_carry_drop",
        description="Dropped limb carry propagation in bp256_fe_add (carry = sum / 2^32 -> 0)",
        target_file="bp256_field.c",
        target_function="bp256_fe_add",
        old_snippet=(
            "    uint64_t sum = (uint64_t)a.w[i] + (uint64_t)b.w[i] + carry;\n"
            "    s.w[i] = (uint32_t)(sum % 4294967296ULL);\n"
            "    carry = sum / 4294967296ULL;"
        ),
        new_snippet=(
            "    uint64_t sum = (uint64_t)a.w[i] + (uint64_t)b.w[i] + carry;\n"
            "    s.w[i] = (uint32_t)(sum % 4294967296ULL);\n"
            "    carry = 0ULL;"
        ),
    ),
    MutantSpec(
        mutant_id="mut_mont_m0inv",
        description=(
            "Corrupted Montgomery quotient constant in fe_mont_q / bp256_fe_mont_mul "
            "(BP256_P_M0INV -> BP256_P_M0INV + 1U)"
        ),
        target_file="bp256_field.c",
        target_function="fe_mont_q",
        old_snippet=(
            "  uint64_t q_prod = (uint64_t)t0 * (uint64_t)BP256_P_M0INV;\n"
            "  uint32_t q = (uint32_t)(q_prod % 4294967296ULL);"
        ),
        new_snippet=(
            "  uint64_t q_prod = (uint64_t)t0 * (uint64_t)(BP256_P_M0INV + 1U);\n"
            "  uint32_t q = (uint32_t)(q_prod % 4294967296ULL);"
        ),
    ),
    MutantSpec(
        mutant_id="mut_sqrt_exp",
        description="Off-by-one square-root exponent loop bound in bp256_fe_mod_sqrt (k < 254 -> k < 253)",
        target_file="bp256_field.c",
        target_function="bp256_fe_mod_sqrt",
        old_snippet=(
            "  for (int k = 0; k < 254; k++) {\n    uint32_t bit = bp256_fe_get_bit(exp, (uint32_t)(253 - k));"
        ),
        new_snippet=(
            "  for (int k = 0; k < 253; k++) {\n    uint32_t bit = bp256_fe_get_bit(exp, (uint32_t)(253 - k));"
        ),
    ),
    MutantSpec(
        mutant_id="mut_wrong_a",
        description="Replaced curve parameter a with 1 in bp256_ec_is_point_affine (bp256_fe_a() -> bp256_fe_one())",
        target_file="bp256_curve.c",
        target_function="bp256_ec_is_point_affine",
        old_snippet=(
            "  bp256_fe_t ax = bp256_fe_mul(bp256_fe_a(), S.x);\n"
            "  bp256_fe_t rhs = bp256_fe_add(bp256_fe_add(x3, ax), bp256_fe_b());"
        ),
        new_snippet=(
            "  bp256_fe_t ax = bp256_fe_mul(bp256_fe_one(), S.x);\n"
            "  bp256_fe_t rhs = bp256_fe_add(bp256_fe_add(x3, ax), bp256_fe_b());"
        ),
    ),
    MutantSpec(
        mutant_id="mut_double_a_term",
        description="Dropped A * Z^4 term in general-a Jacobian doubling bp256_ec_double (bp256_fe_a() -> bp256_fe_zero())",
        target_file="bp256_curve.c",
        target_function="bp256_ec_double",
        old_snippet=("  bp256_fe_t az4 = bp256_fe_mul(bp256_fe_a(), z4);\n  bp256_fe_t m = bp256_fe_add(x2_3, az4);"),
        new_snippet=(
            "  bp256_fe_t az4 = bp256_fe_mul(bp256_fe_zero(), z4);\n  bp256_fe_t m = bp256_fe_add(x2_3, az4);"
        ),
    ),
    MutantSpec(
        mutant_id="mut_ecgdsa_sign_plus_e",
        description="Flipped - e to + e in ECGDSA signing equation s = (k*r - e)*d mod n in bp256_ecgdsa_sign",
        target_file="bp256_ecgdsa.c",
        target_function="bp256_ecgdsa_sign",
        old_snippet=(
            "  bp256_sc_t kr = bp256_sc_mul(k, r);\n"
            "  bp256_sc_t kr_minus_e = bp256_sc_sub(kr, e);\n"
            "  bp256_sc_t s = bp256_sc_mul(kr_minus_e, d);\n"
            "  /*@ assert sc_val(s) == ECGDSA_Sign_s(bytes32_val(digest), sc_val(d), sc_val(k)); */"
        ),
        new_snippet=(
            "  bp256_sc_t kr = bp256_sc_mul(k, r);\n"
            "  bp256_sc_t kr_minus_e = bp256_sc_add(kr, e);\n"
            "  bp256_sc_t s = bp256_sc_mul(kr_minus_e, d);\n"
            "  /*@ assert sc_val(s) == ECGDSA_Sign_s(bytes32_val(digest), sc_val(d), sc_val(k)); */"
        ),
    ),
    MutantSpec(
        mutant_id="mut_ecgdsa_pubkey_no_inv",
        description="Omitted d^-1 mod n inversion in ECGDSA keygen P'_A = [d^-1]G in bp256_ecgdsa_public_key",
        target_file="bp256_ecgdsa.c",
        target_function="bp256_ecgdsa_public_key",
        old_snippet=(
            "  bp256_sc_t d_inv = bp256_sc_inv(d);\n"
            "  bp256_fe_t d_inv_fe = bp256_sc_to_fe(d_inv);\n"
            "  bp256_point_t G = bp256_point_G();\n"
            "  return bp256_ec_mult(d_inv_fe, G);"
        ),
        new_snippet=(
            "  bp256_fe_t d_inv_fe = bp256_sc_to_fe(d);\n"
            "  bp256_point_t G = bp256_point_G();\n"
            "  return bp256_ec_mult(d_inv_fe, G);"
        ),
    ),
    MutantSpec(
        mutant_id="mut_verify_skip_rs_zero",
        description="Fail-open zero-signature guard bypass in bp256_ecgdsa_verify (return 0U -> return 1U)",
        target_file="bp256_ecgdsa.c",
        target_function="bp256_ecgdsa_verify",
        old_snippet=(
            "  if (bp256_sc_is_zero(sig.r) != 0U) {\n"
            "    return 0U;\n"
            "  }\n"
            "  if (bp256_sc_is_zero(sig.s) != 0U) {\n"
            "    return 0U;\n"
            "  }"
        ),
        new_snippet=(
            "  if (bp256_sc_is_zero(sig.r) != 0U) {\n"
            "    return 1U;\n"
            "  }\n"
            "  if (bp256_sc_is_zero(sig.s) != 0U) {\n"
            "    return 1U;\n"
            "  }"
        ),
    ),
    MutantSpec(
        mutant_id="mut_bp384_carry_drop",
        description="Dropped limb carry propagation in bp384_fe_add (carry = sum / 2^32 -> 0)",
        target_file="bp384_field.c",
        target_function="bp384_fe_add",
        curve="brainpoolP384r1",
        old_snippet=(
            "    uint64_t sum = (uint64_t)a.w[i] + (uint64_t)b.w[i] + carry;\n"
            "    s.w[i] = (uint32_t)(sum % 4294967296ULL);\n"
            "    carry = sum / 4294967296ULL;"
        ),
        new_snippet=(
            "    uint64_t sum = (uint64_t)a.w[i] + (uint64_t)b.w[i] + carry;\n"
            "    s.w[i] = (uint32_t)(sum % 4294967296ULL);\n"
            "    carry = 0ULL;"
        ),
    ),
    MutantSpec(
        mutant_id="mut_bp384_mont_m0inv",
        description=(
            "Corrupted Montgomery quotient constant in fe_mont_q / bp384_fe_mont_mul "
            "(BP384_P_M0INV -> BP384_P_M0INV + 1U)"
        ),
        target_file="bp384_field.c",
        target_function="fe_mont_q",
        curve="brainpoolP384r1",
        old_snippet=(
            "  uint64_t q_prod = (uint64_t)t0 * (uint64_t)BP384_P_M0INV;\n"
            "  uint32_t q = (uint32_t)(q_prod % 4294967296ULL);"
        ),
        new_snippet=(
            "  uint64_t q_prod = (uint64_t)t0 * (uint64_t)(BP384_P_M0INV + 1U);\n"
            "  uint32_t q = (uint32_t)(q_prod % 4294967296ULL);"
        ),
    ),
    MutantSpec(
        mutant_id="mut_bp384_sqrt_exp",
        description="Off-by-one square-root exponent loop bound in bp384_fe_mod_sqrt (k < 382 -> k < 381)",
        target_file="bp384_field.c",
        target_function="bp384_fe_mod_sqrt",
        curve="brainpoolP384r1",
        old_snippet=(
            "  for (int k = 0; k < 382; k++) {\n    uint32_t bit = bp384_fe_get_bit(exp, (uint32_t)(381 - k));"
        ),
        new_snippet=(
            "  for (int k = 0; k < 381; k++) {\n    uint32_t bit = bp384_fe_get_bit(exp, (uint32_t)(381 - k));"
        ),
    ),
    MutantSpec(
        mutant_id="mut_bp384_wrong_a",
        description="Replaced curve parameter a with 1 in bp384_ec_is_point_affine (bp384_fe_a() -> bp384_fe_one())",
        target_file="bp384_curve.c",
        target_function="bp384_ec_is_point_affine",
        curve="brainpoolP384r1",
        old_snippet=(
            "  bp384_fe_t ax = bp384_fe_mul(bp384_fe_a(), S.x);\n"
            "  bp384_fe_t rhs = bp384_fe_add(bp384_fe_add(x3, ax), bp384_fe_b());"
        ),
        new_snippet=(
            "  bp384_fe_t ax = bp384_fe_mul(bp384_fe_one(), S.x);\n"
            "  bp384_fe_t rhs = bp384_fe_add(bp384_fe_add(x3, ax), bp384_fe_b());"
        ),
    ),
    MutantSpec(
        mutant_id="mut_bp384_double_a_term",
        description="Dropped A * Z^4 term in general-a Jacobian doubling bp384_ec_double (bp384_fe_a() -> bp384_fe_zero())",
        target_file="bp384_curve.c",
        target_function="bp384_ec_double",
        curve="brainpoolP384r1",
        old_snippet=("  bp384_fe_t az4 = bp384_fe_mul(bp384_fe_a(), z4);\n  bp384_fe_t m = bp384_fe_add(x2_3, az4);"),
        new_snippet=(
            "  bp384_fe_t az4 = bp384_fe_mul(bp384_fe_zero(), z4);\n  bp384_fe_t m = bp384_fe_add(x2_3, az4);"
        ),
    ),
    MutantSpec(
        mutant_id="mut_bp384_ecgdsa_sign_plus_e",
        description="Flipped - e to + e in ECGDSA signing equation s = (k*r - e)*d mod n in bp384_ecgdsa_sign",
        target_file="bp384_ecgdsa.c",
        target_function="bp384_ecgdsa_sign",
        curve="brainpoolP384r1",
        old_snippet=(
            "  bp384_sc_t kr = bp384_sc_mul(k, r);\n"
            "  bp384_sc_t kr_minus_e = bp384_sc_sub(kr, e);\n"
            "  bp384_sc_t s = bp384_sc_mul(kr_minus_e, d);\n"
            "  /*@ assert sc_val(s) == ECGDSA_Sign_s(bytes48_val(digest), sc_val(d), sc_val(k)); */"
        ),
        new_snippet=(
            "  bp384_sc_t kr = bp384_sc_mul(k, r);\n"
            "  bp384_sc_t kr_minus_e = bp384_sc_add(kr, e);\n"
            "  bp384_sc_t s = bp384_sc_mul(kr_minus_e, d);\n"
            "  /*@ assert sc_val(s) == ECGDSA_Sign_s(bytes48_val(digest), sc_val(d), sc_val(k)); */"
        ),
    ),
    MutantSpec(
        mutant_id="mut_bp384_ecgdsa_pubkey_no_inv",
        description="Omitted d^-1 mod n inversion in ECGDSA keygen P'_A = [d^-1]G in bp384_ecgdsa_public_key",
        target_file="bp384_ecgdsa.c",
        target_function="bp384_ecgdsa_public_key",
        curve="brainpoolP384r1",
        old_snippet=(
            "  bp384_sc_t d_inv = bp384_sc_inv(d);\n"
            "  bp384_fe_t d_inv_fe = bp384_sc_to_fe(d_inv);\n"
            "  bp384_point_t G = bp384_point_G();\n"
            "  return bp384_ec_mult(d_inv_fe, G);"
        ),
        new_snippet=(
            "  bp384_fe_t d_inv_fe = bp384_sc_to_fe(d);\n"
            "  bp384_point_t G = bp384_point_G();\n"
            "  return bp384_ec_mult(d_inv_fe, G);"
        ),
    ),
    MutantSpec(
        mutant_id="mut_bp384_verify_skip_rs_zero",
        description="Fail-open zero-signature guard bypass in bp384_ecgdsa_verify (return 0U -> return 1U)",
        target_file="bp384_ecgdsa.c",
        target_function="bp384_ecgdsa_verify",
        curve="brainpoolP384r1",
        old_snippet=(
            "  if (bp384_sc_is_zero(sig.r) != 0U) {\n"
            "    return 0U;\n"
            "  }\n"
            "  if (bp384_sc_is_zero(sig.s) != 0U) {\n"
            "    return 0U;\n"
            "  }"
        ),
        new_snippet=(
            "  if (bp384_sc_is_zero(sig.r) != 0U) {\n"
            "    return 1U;\n"
            "  }\n"
            "  if (bp384_sc_is_zero(sig.s) != 0U) {\n"
            "    return 1U;\n"
            "  }"
        ),
    ),
)

KAT_C_SOURCES: tuple[str, ...] = (
    "bp256_field.c",
    "bp256_scalar.c",
    "bp256_curve.c",
    "bp256_ecgdsa.c",
    "bp256_kat_harness.c",
)

BP384_KAT_C_SOURCES: tuple[str, ...] = (
    "bp384_field.c",
    "bp384_scalar.c",
    "bp384_curve.c",
    "bp384_ecgdsa.c",
    "bp384_kat_harness.c",
)

KAT_C_SOURCES_BY_CURVE: dict[str, tuple[str, ...]] = {
    "brainpoolP256r1": KAT_C_SOURCES,
    "brainpoolP384r1": BP384_KAT_C_SOURCES,
}


def apply_mutation_text(original: str, spec: MutantSpec) -> str:
    exact_hits = original.count(spec.old_snippet)
    if exact_hits == 1:
        return original.replace(spec.old_snippet, spec.new_snippet, 1)
    if exact_hits > 1:
        raise RuntimeError(f"Mutant {spec.mutant_id}: expected 1 match in {spec.target_file}, found {exact_hits}")
    if spec.regex_pattern is not None and spec.regex_replacement is not None:
        mutated, count = re.subn(spec.regex_pattern, spec.regex_replacement, original, flags=re.DOTALL)
        if count == 1:
            return mutated
        raise RuntimeError(f"Mutant {spec.mutant_id}: expected 1 regex match in {spec.target_file}, found {count}")
    raise RuntimeError(f"Mutant {spec.mutant_id}: anchor snippet not found in {spec.target_file}")


def check_anchors(c_dir: pathlib.Path, require_all: bool = True) -> dict[str, str]:
    """Verify every mutant anchor matches uniquely in its target C file."""
    status: dict[str, str] = {}
    for spec in MUTANTS:
        path = c_dir / spec.target_file
        if not path.is_file():
            if require_all:
                raise RuntimeError(f"Missing target source file {path}")
            status[spec.mutant_id] = "skipped_missing_file"
            continue
        text = path.read_text(encoding="utf-8")
        mutated = apply_mutation_text(text, spec)
        if mutated == text:
            raise RuntimeError(f"Mutant {spec.mutant_id}: mutation produced identical file")
        status[spec.mutant_id] = "matched"
    return status


def find_framac_bin() -> str:
    for cand in ("frama-c-verified", "frama-c"):
        res = subprocess.run(["opam", "exec", "--", "which", cand], capture_output=True, text=True, check=False)
        if res.returncode == 0 and res.stdout.strip():
            return cand
    return "frama-c"


def prepare_wp_share(fc_bin: str, mlw_dir: pathlib.Path | None, dest: pathlib.Path) -> int:
    share_res = subprocess.run(
        ["opam", "exec", "--", fc_bin, "-print-share-path"],
        capture_output=True,
        text=True,
        check=True,
    )
    base_share = pathlib.Path(share_res.stdout.strip()) / "wp"
    shutil.copytree(base_share, dest)
    overlaid = 0
    if mlw_dir is not None and mlw_dir.is_dir():
        for mlw in sorted(mlw_dir.glob("*.mlw")):
            shutil.copy2(mlw, dest / "why3" / "frama_c_wp" / mlw.name)
            overlaid += 1
    if overlaid != 12:
        raise RuntimeError(f"Expected 12 canonical .mlw files overlaid into -wp-share, got {overlaid}")
    return overlaid


def parse_wp_json(path: pathlib.Path) -> tuple[int, list[dict[str, Any]]]:
    if not path.is_file():
        return 0, [{"goal": "missing_report", "verdict": "failed"}]
    raw = json.loads(path.read_text(encoding="utf-8"))
    goals: list[dict[str, Any]] = []
    if isinstance(raw, list):
        goals = [g for g in raw if isinstance(g, dict)]
    elif isinstance(raw, dict):
        for gid, info in raw.items():
            if isinstance(info, dict):
                e = dict(info)
                e.setdefault("goal", gid)
                goals.append(e)
    non_valid: list[dict[str, Any]] = []
    for g in goals:
        verdict = str(g.get("verdict") or g.get("status") or "unknown").lower()
        if verdict not in ("valid", "proved"):
            non_valid.append({"goal": g.get("goal"), "verdict": verdict})
    return len(goals), non_valid


def run_mutant(
    spec: MutantSpec,
    c_dir: pathlib.Path,
    fc_bin: str,
    wp_share: pathlib.Path,
) -> dict[str, Any]:
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix=f"ecgdsa_{spec.mutant_id}_") as td:
        work = pathlib.Path(td)
        for src in sorted(c_dir.iterdir()):
            if src.is_file() and src.suffix in (".h", ".c"):
                shutil.copy2(src, work / src.name)

        src_path = work / spec.target_file
        original = src_path.read_text(encoding="utf-8")
        mutated = apply_mutation_text(original, spec)
        src_path.write_text(mutated, encoding="utf-8")

        wp_json = work / "wp.json"
        wp_cmd = [
            "timeout",
            "-k",
            "10",
            "180",
            "opam",
            "exec",
            "--",
            fc_bin,
            "-wp",
            "-wp-rte",
            "-wp-share",
            str(wp_share),
            "-wp-fct",
            spec.target_function,
            "-wp-prover",
            "alt-ergo,z3,cvc5",
            "-wp-timeout",
            "6",
            "-wp-cache",
            "none",
            "-wp-report-json",
            str(wp_json),
            spec.target_file,
        ]
        wp_res = subprocess.run(wp_cmd, cwd=str(work), capture_output=True, text=True, check=False)
        total_goals, non_valid = parse_wp_json(wp_json)
        wp_rejected = len(non_valid) > 0 or wp_res.returncode != 0

        # Also verify the corresponding curve's ECGDSA KAT harness fails closed on the mutant
        kat_sources = KAT_C_SOURCES_BY_CURVE[spec.curve]
        kat_bin = work / "kat_mut"
        cc_res = subprocess.run(
            ["gcc", "-std=c99", "-O2", *kat_sources, "-o", str(kat_bin)],
            cwd=str(work),
            capture_output=True,
            text=True,
            check=False,
        )
        kat_rc = -1
        if cc_res.returncode == 0 and kat_bin.is_file():
            run_res = subprocess.run(
                [str(kat_bin)], cwd=str(work), capture_output=True, text=True, timeout=30, check=False
            )
            kat_rc = run_res.returncode
        kat_rejected = kat_rc != 0

    elapsed = round(time.monotonic() - t0, 3)
    return {
        "mutant_id": spec.mutant_id,
        "curve": spec.curve,
        "description": spec.description,
        "target_file": f"c/{spec.target_file}",
        "target_function": spec.target_function,
        "wp_goals_total": total_goals,
        "wp_non_valid_count": len(non_valid),
        "wp_non_valid_goals": non_valid[:5],
        "wp_rejected": wp_rejected,
        "kat_exit_code": kat_rc,
        "kat_rejected": kat_rejected,
        "both_rejected": wp_rejected and kat_rejected,
        "elapsed_seconds": elapsed,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run 16 adversarial dual-curve ECGDSA single-defect mutants against WP + KAT."
    )
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--mlw-dir", type=pathlib.Path, default=None, help="Canonical proved .mlw directory")
    parser.add_argument(
        "--check-anchors",
        action="store_true",
        help="Only verify mutant anchor uniqueness without invoking Frama-C or gcc",
    )
    args = parser.parse_args(argv)

    script_dir = pathlib.Path(__file__).resolve().parent
    case_dir = script_dir.parent
    c_dir = case_dir / "c"

    if args.check_anchors:
        anchor_status = check_anchors(c_dir, require_all=False)
        for mid, st in anchor_status.items():
            print(f"[mutants-anchor] {mid}: {st}")
        return 0

    out_path = args.out or (case_dir / "reports" / "mutants_report.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)

    mlw_dir = args.mlw_dir
    if mlw_dir is None:
        for cand in (
            pathlib.Path("/tmp/work/wp_mlw/canonical_mlw"),
            case_dir.parent / "wp-why3-proofcheck" / "mlw_sync" / "canonical_mlw",
        ):
            if cand.is_dir():
                mlw_dir = cand
                break

    fc_bin = find_framac_bin()
    t_start = time.monotonic()

    with tempfile.TemporaryDirectory(prefix="ecgdsa_mut_share_") as share_tmp:
        wp_share = pathlib.Path(share_tmp) / "wp"
        overlaid = prepare_wp_share(fc_bin, mlw_dir, wp_share)
        results: list[dict[str, Any]] = []
        for spec in MUTANTS:
            res = run_mutant(spec, c_dir, fc_bin, wp_share)
            results.append(res)
            print(
                f"[mutants] {spec.mutant_id} ({spec.curve} {spec.target_file}:{spec.target_function}): "
                f"wp_rejected={res['wp_rejected']} (non_valid={res['wp_non_valid_count']}/{res['wp_goals_total']}), "
                f"kat_rejected={res['kat_rejected']} (rc={res['kat_exit_code']}) [{res['elapsed_seconds']}s]"
            )

    wp_rejected_count = sum(1 for r in results if r["wp_rejected"])
    kat_rejected_count = sum(1 for r in results if r["kat_rejected"])
    both_rejected_count = sum(1 for r in results if r["both_rejected"])
    all_passed = both_rejected_count == len(MUTANTS)

    by_curve: dict[str, dict[str, int]] = {}
    for curve_name in ("brainpoolP256r1", "brainpoolP384r1"):
        c_rows = [r for r in results if r["curve"] == curve_name]
        by_curve[curve_name] = {
            "mutants_total": len(c_rows),
            "wp_rejected_count": sum(1 for r in c_rows if r["wp_rejected"]),
            "kat_rejected_count": sum(1 for r in c_rows if r["kat_rejected"]),
            "both_rejected_count": sum(1 for r in c_rows if r["both_rejected"]),
        }

    report = {
        "tool": fc_bin,
        "canonical_mlw_overlaid": overlaid,
        "status": "passed" if all_passed else "failed",
        "mutants_total": len(MUTANTS),
        "wp_rejected_count": wp_rejected_count,
        "kat_rejected_count": kat_rejected_count,
        "both_rejected_count": both_rejected_count,
        "by_curve": by_curve,
        "elapsed_seconds": round(time.monotonic() - t_start, 3),
        "mutants": results,
    }
    out_path.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(
        f"[mutants] Summary: WP rejected {wp_rejected_count}/{len(MUTANTS)}, "
        f"KAT rejected {kat_rejected_count}/{len(MUTANTS)}, "
        f"both {both_rejected_count}/{len(MUTANTS)}."
    )
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
