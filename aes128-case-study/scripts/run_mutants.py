#!/usr/bin/env python3
"""Adversarial 7-mutant fail-closed rejection suite for aes128-case-study.

Applies 7 isolated single-defect mutations to temporary copies of c/aes128.c
(never modifying the source tree) and asserts that:
  1. Frama-C WP + RTE rejects the mutated function's contract obligation (non-valid).
  2. The standalone FIPS-197 KAT harness rejects the mutated binary (non-zero exit).
Writes reports/mutants_report.json.
"""

from __future__ import annotations

import argparse
import json
import pathlib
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
    target_function: str
    old_snippet: str
    new_snippet: str
    use_strategy: bool = False


MUTANTS: tuple[MutantSpec, ...] = (
    MutantSpec(
        mutant_id="mut_rcon",
        description="Round 9 constant 0x1b -> 0x1c in aes128_encrypt_block",
        target_function="aes128_encrypt_block",
        old_snippet="  aes_block_t k9 = aes_key_step(k8, 0x1BU);\n  aes_block_t k10 = aes_key_step(k9, 0x36U);\n  aes_block_t s = aes_add_round_key(plaintext, k0);",
        new_snippet="  aes_block_t k9 = aes_key_step(k8, 0x1CU);\n  aes_block_t k10 = aes_key_step(k9, 0x36U);\n  aes_block_t s = aes_add_round_key(plaintext, k0);",
    ),
    MutantSpec(
        mutant_id="mut_shiftrows",
        description="Swapped byte position in aes_shift_rows (c1.b1 -> c2.b1)",
        target_function="aes_shift_rows",
        old_snippet="  out.c0.b0 = s.c0.b0;\n  out.c0.b1 = s.c1.b1;",
        new_snippet="  out.c0.b0 = s.c0.b0;\n  out.c0.b1 = s.c2.b1;",
    ),
    MutantSpec(
        mutant_id="mut_xtime",
        description="Missing 0x1b modular reduction mask in aes_xtime",
        target_function="aes_xtime",
        old_snippet="  uint8_t red = ((x & 0x80U) != 0U) ? (uint8_t)0x1BU : (uint8_t)0x00U;",
        new_snippet="  uint8_t red = ((x & 0x80U) != 0U) ? (uint8_t)0x00U : (uint8_t)0x00U;",
    ),
    MutantSpec(
        mutant_id="mut_sbox_1bit",
        description="Single bit flipped in AES_SBOX[0x53] (0xed -> 0xec)",
        target_function="aes_sbox",
        old_snippet="  0x53U, 0xd1U, 0x00U, 0xedU,",
        new_snippet="  0x53U, 0xd1U, 0x00U, 0xecU,",
    ),
    MutantSpec(
        mutant_id="mut_missing_round",
        description="Skipped round 9 in aes128_encrypt_block",
        target_function="aes128_encrypt_block",
        old_snippet="  s = aes_round(s, k8);\n  s = aes_round(s, k9);\n  return aes_final_round(s, k10);",
        new_snippet="  s = aes_round(s, k8);\n  /* MUTANT: skipped round 9 */\n  return aes_final_round(s, k10);",
    ),
    MutantSpec(
        mutant_id="mut_inv_mixcol",
        description="Altered 0x0e multiplier (mul14 -> mul13) in aes_inv_mix_word",
        target_function="aes_inv_mix_word",
        old_snippet="  out.b0 = (uint8_t)(aes_gf_mul14(w.b0) ^ aes_gf_mul11(w.b1) ^ aes_gf_mul13(w.b2) ^ aes_gf_mul9(w.b3));",
        new_snippet="  out.b0 = (uint8_t)(aes_gf_mul13(w.b0) ^ aes_gf_mul11(w.b1) ^ aes_gf_mul13(w.b2) ^ aes_gf_mul9(w.b3));",
    ),
    MutantSpec(
        mutant_id="mut_sbox_ct_affine",
        description="Wrong affine constant (0x63 -> 0x62) in aes_sbox_ct",
        target_function="aes_sbox_ct",
        old_snippet="  return (uint8_t)((y ^ r1 ^ r2 ^ r3 ^ r4 ^ 0x63U) & 0xFFU);",
        new_snippet="  return (uint8_t)((y ^ r1 ^ r2 ^ r3 ^ r4 ^ 0x62U) & 0xFFU);",
        use_strategy=True,
    ),
)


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
    with tempfile.TemporaryDirectory(prefix=f"aes128_{spec.mutant_id}_") as td:
        work = pathlib.Path(td)
        for fname in ("aes128.h", "aes128_spec.h", "aes128.c", "aes128_kat_harness.c"):
            shutil.copy2(c_dir / fname, work / fname)

        src_path = work / "aes128.c"
        original = src_path.read_text(encoding="utf-8")
        if original.count(spec.old_snippet) != 1:
            raise RuntimeError(
                f"Mutant {spec.mutant_id}: expected exactly 1 match for snippet, found {original.count(spec.old_snippet)}"
            )
        src_path.write_text(original.replace(spec.old_snippet, spec.new_snippet, 1), encoding="utf-8")

        wp_json = work / "wp.json"
        sess_dir = work / "sess"
        sess_dir.mkdir()
        provers = "tip" if spec.use_strategy else "alt-ergo,z3,cvc5"
        wp_cmd = [
            "timeout",
            "-k",
            "5",
            "60",
            "opam",
            "exec",
            "--",
            fc_bin,
            "-wp",
            "-wp-rte",
            "-wp-share",
            str(wp_share),
            "-wp-strategy-engine",
            "-wp-auto-depth",
            "30",
            "-wp-session",
            str(sess_dir),
            "-wp-fct",
            spec.target_function,
            "-wp-prover",
            provers,
            "-wp-timeout",
            "4",
            "-wp-cache",
            "none",
            "-wp-report-json",
            str(wp_json),
            "aes128.c",
        ]
        wp_res = subprocess.run(wp_cmd, cwd=str(work), capture_output=True, text=True, check=False)
        total_goals, non_valid = parse_wp_json(wp_json)
        wp_rejected = len(non_valid) > 0 or wp_res.returncode != 0

        # Also verify the FIPS-197 KAT harness fails closed on the mutant
        kat_bin = work / "kat_mut"
        cc_res = subprocess.run(
            ["gcc", "-std=c99", "-O2", "aes128.c", "aes128_kat_harness.c", "-o", str(kat_bin)],
            cwd=str(work),
            capture_output=True,
            text=True,
            check=False,
        )
        kat_rc = -1
        if cc_res.returncode == 0 and kat_bin.is_file():
            run_res = subprocess.run(
                [str(kat_bin)], cwd=str(work), capture_output=True, text=True, timeout=15, check=False
            )
            kat_rc = run_res.returncode
        kat_rejected = kat_rc != 0

    elapsed = round(time.monotonic() - t0, 3)
    return {
        "mutant_id": spec.mutant_id,
        "description": spec.description,
        "target_function": spec.target_function,
        "wp_goals_total": total_goals,
        "wp_non_valid_count": len(non_valid),
        "wp_non_valid_goals": non_valid[:5],
        "wp_rejected": wp_rejected,
        "kat_exit_code": kat_rc,
        "kat_rejected": kat_rejected,
        "elapsed_seconds": elapsed,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run 7 adversarial AES-128 single-defect mutants against WP + KAT.")
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--mlw-dir", type=pathlib.Path, default=None, help="Canonical proved .mlw directory")
    args = parser.parse_args(argv)

    script_dir = pathlib.Path(__file__).resolve().parent
    case_dir = script_dir.parent
    c_dir = case_dir / "c"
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

    with tempfile.TemporaryDirectory(prefix="aes128_mut_share_") as share_tmp:
        wp_share = pathlib.Path(share_tmp) / "wp"
        overlaid = prepare_wp_share(fc_bin, mlw_dir, wp_share)
        results: list[dict[str, Any]] = []
        for spec in MUTANTS:
            res = run_mutant(spec, c_dir, fc_bin, wp_share)
            results.append(res)
            print(
                f"[mutants] {spec.mutant_id} ({spec.target_function}): "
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
        f"[mutants] Summary: WP rejected {wp_rejected_count}/{len(MUTANTS)}, KAT rejected {kat_rejected_count}/{len(MUTANTS)}."
    )
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
