#!/usr/bin/env python3
"""Adversarial 8-mutant fail-closed rejection suite for mldsa87-case-study.

Applies 8 isolated single-defect mutations to temporary copies of the FIPS 204
ML-DSA-87 C99 sources (never modifying the source tree) and asserts that:
  1. Frama-C WP + RTE (with all 12 canonical proved .mlw theories overlaid and
     -cpp-extra-args=-I<sha3_c_dir>) rejects the mutated function's contract
     obligation (non-valid > 0).
  2. The standalone ML-DSA-87 KAT harness (linked with sha3_keccak.c) rejects
     the mutated binary (exit_code != 0).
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
    regex_pattern: str | None = None
    regex_replacement: str | None = None


MUTANTS: tuple[MutantSpec, ...] = (
    MutantSpec(
        mutant_id="mut_mont_qinv",
        description="Corrupted Montgomery inverse MLDSA_QINV_U32 (+1) in mldsa_mont_reduce",
        target_file="mldsa87_ntt.c",
        target_function="mldsa_mont_reduce",
        old_snippet="int64_t u = (a_low * (int64_t)MLDSA_QINV_U32) % 4294967296LL;",
        new_snippet="int64_t u = (a_low * ((int64_t)MLDSA_QINV_U32 + 1LL)) % 4294967296LL;",
    ),
    MutantSpec(
        mutant_id="mut_zeta_table",
        description="Corrupted Montgomery NTT zeta table entry MLDSA_ZETAS_MONT[1] (25847 -> 25848) in mldsa_zeta_mont_const",
        target_file="mldsa87_ntt.c",
        target_function="mldsa_zeta_mont_const",
        old_snippet="-4186625,    25847, -2608894,  -518909,",
        new_snippet="-4186625,    25848, -2608894,  -518909,",
    ),
    MutantSpec(
        mutant_id="mut_decompose_corner",
        description="Dropped r >= q - gamma2 corner-case subtraction in mldsa_decompose",
        target_file="mldsa87_ntt.c",
        target_function="mldsa_decompose",
        old_snippet="a0 = a0 - ((int32_t)gt * MLDSA_Q);",
        new_snippet="a0 = a0 - 0;",
    ),
    MutantSpec(
        mutant_id="mut_hint_drop_set",
        description="Dropped hint bit assignment h[i][in[idx]] = 1U (-> 0U) in mldsa_unpack_hint",
        target_file="mldsa87_codec.c",
        target_function="mldsa_unpack_hint",
        old_snippet="h[i][in[idx]] = 1U;",
        new_snippet="h[i][in[idx]] = 0U;",
    ),
    MutantSpec(
        mutant_id="mut_eta2_strict_bypass",
        description="Weakened strict eta=2 code bound (uj <= 4 -> uj <= 5) in mldsa_unpack_eta2",
        target_file="mldsa87_codec.c",
        target_function="mldsa_unpack_eta2",
        old_snippet="uint32_t viol = (uj + 3U) / 8U;",
        new_snippet="uint32_t viol = (uj + 2U) / 8U;",
    ),
    MutantSpec(
        mutant_id="mut_mat_vec_mul_drop_term",
        description="Dropped 7th inner-product term p6 in dot7_at (mldsa87_mat_vec_mul core)",
        target_file="mldsa87_keygen.c",
        target_function="dot7_at",
        old_snippet="int32_t s = p0 + p1 + p2 + p3 + p4 + p5 + p6;",
        new_snippet="int32_t s = p0 + p1 + p2 + p3 + p4 + p5 + (0 * p6);",
    ),
    MutantSpec(
        mutant_id="mut_z_norm_bound",
        description="Weakened z infinity-norm bound (MLDSA_GAMMA1 - MLDSA_BETA -> +1) in mldsa87_check_z_bound",
        target_file="mldsa87_sign.c",
        target_function="mldsa87_check_z_bound",
        old_snippet="uint32_t poly_bad = (uint32_t)mldsa_poly_check_norm(z[j], MLDSA_GAMMA1 - MLDSA_BETA);",
        new_snippet="uint32_t poly_bad = (uint32_t)mldsa_poly_check_norm(z[j], MLDSA_GAMMA1 - MLDSA_BETA + 1);",
    ),
    MutantSpec(
        mutant_id="mut_verify_bypass_hint",
        description="Bypassed mldsa_unpack_hint strict canonical rejection in mldsa87_verify_internal_mu",
        target_file="mldsa87_sign.c",
        target_function="mldsa87_verify_internal_mu",
        old_snippet="if (mldsa_unpack_hint(h, sig + MLDSA_CTILDE_BYTES + (MLDSA_L * MLDSA_POLYZ_PACKEDBYTES)) != 0) {",
        new_snippet="if (mldsa_unpack_hint(h, sig + MLDSA_CTILDE_BYTES + (MLDSA_L * MLDSA_POLYZ_PACKEDBYTES)) == 2) {",
    ),
)

KAT_C_SOURCES: tuple[str, ...] = (
    "mldsa87_ntt.c",
    "mldsa87_codec.c",
    "mldsa87_keygen.c",
    "mldsa87_sign.c",
    "mldsa87_kat_harness.c",
)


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


def find_sha3_c_dir(case_dir: pathlib.Path, explicit: pathlib.Path | None) -> pathlib.Path:
    candidates: list[pathlib.Path] = []
    if explicit is not None:
        candidates.append(explicit)
    candidates.extend(
        [
            case_dir.parent / "sha3-kdf-case-study" / "c",
            pathlib.Path("/tmp/work/sha3-kdf-case-study/c"),
        ]
    )
    for cand in candidates:
        if (cand / "sha3_keccak.c").is_file() and (cand / "sha3_keccak_spec.h").is_file():
            return cand.resolve()
    raise RuntimeError("Could not locate sha3-kdf-case-study/c with sha3_keccak.c and sha3_keccak_spec.h")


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


MUTANT_WP_TIMEOUT = 20


def run_wp_function(
    work: pathlib.Path,
    target_file: str,
    target_function: str,
    sha3_c_dir: pathlib.Path,
    fc_bin: str,
    wp_share: pathlib.Path,
    wp_json: pathlib.Path,
) -> tuple[subprocess.CompletedProcess[str], int, list[dict[str, Any]]]:
    wp_cmd = [
        "timeout",
        "-k",
        "10",
        "180",
        "opam",
        "exec",
        "--",
        fc_bin,
        f"-cpp-extra-args=-I{sha3_c_dir}",
        "-wp",
        "-wp-rte",
        "-wp-share",
        str(wp_share),
        "-wp-fct",
        target_function,
        "-wp-prover",
        "alt-ergo,z3,cvc5",
        "-wp-timeout",
        str(MUTANT_WP_TIMEOUT),
        "-wp-cache",
        "none",
        "-wp-report-json",
        str(wp_json),
        target_file,
    ]
    wp_res = subprocess.run(wp_cmd, cwd=str(work), capture_output=True, text=True, check=False)
    total_goals, non_valid = parse_wp_json(wp_json)
    return wp_res, total_goals, non_valid


def run_mutant(
    spec: MutantSpec,
    c_dir: pathlib.Path,
    sha3_c_dir: pathlib.Path,
    fc_bin: str,
    wp_share: pathlib.Path,
) -> dict[str, Any]:
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix=f"mldsa87_{spec.mutant_id}_") as td:
        work = pathlib.Path(td)
        for src in sorted(c_dir.iterdir()):
            if src.is_file() and src.suffix in (".h", ".c"):
                shutil.copy2(src, work / src.name)

        # Fail-closed baseline check: unmutated target function must pass cleanly at MUTANT_WP_TIMEOUT
        base_json = work / "wp_baseline.json"
        base_res, base_total, base_non_valid = run_wp_function(
            work, spec.target_file, spec.target_function, sha3_c_dir, fc_bin, wp_share, base_json
        )
        baseline_passed = base_res.returncode == 0 and base_total > 0 and len(base_non_valid) == 0

        src_path = work / spec.target_file
        original = src_path.read_text(encoding="utf-8")
        mutated = apply_mutation_text(original, spec)
        src_path.write_text(mutated, encoding="utf-8")

        wp_json = work / "wp.json"
        wp_res, total_goals, non_valid = run_wp_function(
            work, spec.target_file, spec.target_function, sha3_c_dir, fc_bin, wp_share, wp_json
        )
        # Fail-closed WP rejection: Frama-C must parse/run cleanly (rc==0), generate >0 goals,
        # and produce at least one non-valid proof obligation (not a CLI or syntax crash).
        wp_clean_invocation = wp_res.returncode == 0 and total_goals > 0 and wp_json.is_file()
        wp_rejected = baseline_passed and wp_clean_invocation and len(non_valid) > 0

        # Also verify the ML-DSA-87 KAT harness compiles cleanly and fails closed on the mutant
        kat_bin = work / "kat_mut"
        cc_res = subprocess.run(
            [
                "gcc",
                "-std=c99",
                "-O2",
                f"-I{sha3_c_dir}",
                *KAT_C_SOURCES,
                str(sha3_c_dir / "sha3_keccak.c"),
                "-o",
                str(kat_bin),
            ],
            cwd=str(work),
            capture_output=True,
            text=True,
            check=False,
        )
        kat_compiled = cc_res.returncode == 0 and kat_bin.is_file()
        if not kat_compiled:
            raise RuntimeError(
                f"Mutant {spec.mutant_id} failed to compile with gcc (rc={cc_res.returncode}):\n{cc_res.stderr[:1000]}"
            )
        run_res = subprocess.run([str(kat_bin)], cwd=str(work), capture_output=True, text=True, timeout=60, check=False)
        kat_rc = run_res.returncode
        kat_rejected = kat_compiled and kat_rc != 0

    elapsed = round(time.monotonic() - t0, 3)
    return {
        "mutant_id": spec.mutant_id,
        "description": spec.description,
        "target_file": f"c/{spec.target_file}",
        "target_function": spec.target_function,
        "wp_timeout_seconds": MUTANT_WP_TIMEOUT,
        "wp_baseline_goals_total": base_total,
        "wp_baseline_passed": baseline_passed,
        "wp_clean_invocation": wp_clean_invocation,
        "wp_goals_total": total_goals,
        "wp_non_valid_count": len(non_valid),
        "wp_non_valid_goals": non_valid[:5],
        "wp_rejected": wp_rejected,
        "kat_compiled": kat_compiled,
        "kat_exit_code": kat_rc,
        "kat_rejected": kat_rejected,
        "elapsed_seconds": elapsed,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run 8 adversarial ML-DSA-87 single-defect mutants against WP + KAT.")
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--mlw-dir", type=pathlib.Path, default=None, help="Canonical proved .mlw directory")
    parser.add_argument("--sha3-c-dir", type=pathlib.Path, default=None, help="Path to sha3-kdf-case-study/c")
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

    sha3_c_dir = find_sha3_c_dir(case_dir, args.sha3_c_dir)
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

    with tempfile.TemporaryDirectory(prefix="mldsa87_mut_share_") as share_tmp:
        wp_share = pathlib.Path(share_tmp) / "wp"
        overlaid = prepare_wp_share(fc_bin, mlw_dir, wp_share)
        results: list[dict[str, Any]] = []
        for spec in MUTANTS:
            res = run_mutant(spec, c_dir, sha3_c_dir, fc_bin, wp_share)
            results.append(res)
            print(
                f"[mutants] {spec.mutant_id} ({spec.target_file}:{spec.target_function}): "
                f"wp_rejected={res['wp_rejected']} (non_valid={res['wp_non_valid_count']}/{res['wp_goals_total']}), "
                f"kat_rejected={res['kat_rejected']} (rc={res['kat_exit_code']}) [{res['elapsed_seconds']}s]"
            )

    wp_rejected_count = sum(1 for r in results if r["wp_rejected"])
    kat_rejected_count = sum(1 for r in results if r["kat_rejected"])
    all_passed = wp_rejected_count == len(MUTANTS) and kat_rejected_count == len(MUTANTS)

    report = {
        "tool": fc_bin,
        "canonical_mlw_overlaid": overlaid,
        "status": "passed" if all_passed else "failed",
        "mutants_total": len(MUTANTS),
        "wp_rejected_count": wp_rejected_count,
        "kat_rejected_count": kat_rejected_count,
        "elapsed_seconds": round(time.monotonic() - t_start, 3),
        "mutants": results,
    }
    out_path.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(
        f"[mutants] Summary: WP rejected {wp_rejected_count}/{len(MUTANTS)}, "
        f"KAT rejected {kat_rejected_count}/{len(MUTANTS)}."
    )
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
