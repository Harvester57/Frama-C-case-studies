#!/usr/bin/env python3
"""Adversarial 8-mutant fail-closed rejection suite for mlkem1024-case-study.

Applies 8 isolated single-defect mutations to temporary copies of the FIPS 203
ML-KEM-1024 C99 sources (never modifying the source tree) and asserts that:
  1. Frama-C WP + RTE (with all 12 canonical proved .mlw theories overlaid and
     -cpp-extra-args=-I<sha3_c_dir>) rejects the mutated function's contract
     obligation (non-valid > 0).
  2. The standalone ML-KEM-1024 KAT harness (linked with sha3_keccak.c) rejects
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
        description="Corrupted Montgomery inverse MLKEM_QINV_U16 (+1) in mlkem_mont_reduce",
        target_file="mlkem1024_ntt.c",
        target_function="mlkem_mont_reduce",
        old_snippet="MLKEM_QINV_U16",
        new_snippet="(MLKEM_QINV_U16 + 1U)",
    ),
    MutantSpec(
        mutant_id="mut_barrett_v",
        description="Corrupted Barrett multiplier MLKEM_BARRETT_V (+1) in mlkem_barrett_reduce",
        target_file="mlkem1024_ntt.c",
        target_function="mlkem_barrett_reduce",
        old_snippet="MLKEM_BARRETT_V",
        new_snippet="(MLKEM_BARRETT_V + 1)",
    ),
    MutantSpec(
        mutant_id="mut_zeta_table",
        description="Corrupted Montgomery NTT zeta table entry ZETAS_MONT[1] (-758 -> -757) in mlkem_zeta_mont_const",
        target_file="mlkem1024_ntt.c",
        target_function="mlkem_zeta_mont_const",
        old_snippet="-1044,  -758,  -359, -1517,",
        new_snippet="-1044,  -757,  -359, -1517,",
    ),
    MutantSpec(
        mutant_id="mut_compress_round",
        description="Dropped +MLKEM_COMPRESS_HALF_Q rounding bias in mlkem_compress_11",
        target_file="mlkem1024_codec.c",
        target_function="mlkem_compress_11",
        old_snippet="(((uint64_t)(uint16_t)x) * 2048ULL) + MLKEM_COMPRESS_HALF_Q;",
        new_snippet="(((uint64_t)(uint16_t)x) * 2048ULL) + 0ULL;",
    ),
    MutantSpec(
        mutant_id="mut_ek_modulus_check",
        description="Weakened strict modulus bound (MLKEM_Q_U -> MLKEM_Q_U + 2U) in mlkem_byte_decode_12_strict",
        target_file="mlkem1024_codec.c",
        target_function="mlkem_byte_decode_12_strict",
        old_snippet="if (d0 >= MLKEM_Q_U)",
        new_snippet="if (d0 >= (MLKEM_Q_U + 2U))",
    ),
    MutantSpec(
        mutant_id="mut_cbd2_sign",
        description="Flipped CBD_2 subtraction sign (a0 - b0 -> b0 - a0) in mlkem_sample_poly_cbd2",
        target_file="mlkem1024_codec.c",
        target_function="mlkem_sample_poly_cbd2",
        old_snippet="r[2U * i] = (int16_t)(a0 - b0);",
        new_snippet="r[2U * i] = (int16_t)(b0 - a0);",
    ),
    MutantSpec(
        mutant_id="mut_pke_domain_byte",
        description="Corrupted FIPS 203 K-PKE.KeyGen domain byte (MLKEM_K -> 3U) in mlkem1024_prepare_keygen_seed",
        target_file="mlkem1024_pke.c",
        target_function="mlkem1024_prepare_keygen_seed",
        old_snippet="out[MLKEM_SEED_BYTES] = (uint8_t)MLKEM_K;",
        new_snippet="out[MLKEM_SEED_BYTES] = 3U;",
    ),
    MutantSpec(
        mutant_id="mut_fo_cmov_flip",
        description="Flipped Fujisaki-Okamoto constant-time cmov selection operands in mlkem_ct_cmov",
        target_file="mlkem1024_kem.c",
        target_function="mlkem_ct_cmov",
        old_snippet="uint8_t sel = (uint8_t)((a & mask) | (b & nmask));",
        new_snippet="uint8_t sel = (uint8_t)((b & mask) | (a & nmask));",
    ),
)

KAT_C_SOURCES: tuple[str, ...] = (
    "mlkem1024_ntt.c",
    "mlkem1024_codec.c",
    "mlkem1024_pke.c",
    "mlkem1024_kem.c",
    "mlkem1024_kat_harness.c",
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


def run_mutant(
    spec: MutantSpec,
    c_dir: pathlib.Path,
    sha3_c_dir: pathlib.Path,
    fc_bin: str,
    wp_share: pathlib.Path,
) -> dict[str, Any]:
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix=f"mlkem1024_{spec.mutant_id}_") as td:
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
            "120",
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

        # Also verify the ML-KEM-1024 KAT harness fails closed on the mutant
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
        kat_rc = -1
        if cc_res.returncode == 0 and kat_bin.is_file():
            run_res = subprocess.run(
                [str(kat_bin)], cwd=str(work), capture_output=True, text=True, timeout=60, check=False
            )
            kat_rc = run_res.returncode
        kat_rejected = kat_rc != 0

    elapsed = round(time.monotonic() - t0, 3)
    return {
        "mutant_id": spec.mutant_id,
        "description": spec.description,
        "target_file": f"c/{spec.target_file}",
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
    parser = argparse.ArgumentParser(
        description="Run 8 adversarial ML-KEM-1024 single-defect mutants against WP + KAT."
    )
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

    with tempfile.TemporaryDirectory(prefix="mlkem1024_mut_share_") as share_tmp:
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
