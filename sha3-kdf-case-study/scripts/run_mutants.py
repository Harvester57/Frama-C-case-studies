#!/usr/bin/env python3
"""Adversarial 8-mutant fail-closed rejection suite for sha3-kdf-case-study.

Applies 8 isolated single-defect mutations to temporary copies of the SHA-3 /
SHAKE / SHA-384 / HMAC / HKDF C99 sources (never modifying the source tree)
and asserts that:
  1. Frama-C WP + RTE (with all 12 canonical proved .mlw theories overlaid)
     rejects the mutated function's contract obligation (non-valid > 0).
  2. The standalone SHA-3/KDF KAT harness rejects the mutated binary (exit_code != 0).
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
        mutant_id="mut_keccak_rc",
        description="Corrupted Keccak-f[1600] round constant RC[0] (0x01 -> 0x03) checked by keccak_rc_const",
        target_file="sha3_keccak.c",
        target_function="keccak_rc_const",
        old_snippet="0x0000000000000001ULL, 0x0000000000008082ULL,",
        new_snippet="0x0000000000000003ULL, 0x0000000000008082ULL,",
    ),
    MutantSpec(
        mutant_id="mut_keccak_rho",
        description="Off-by-one Keccak rho rotation offset RHO[0] (1U -> 2U) checked by keccak_rho_const",
        target_file="sha3_keccak.c",
        target_function="keccak_rho_const",
        old_snippet="1U, 3U, 6U, 10U, 15U, 21U, 28U, 36U,",
        new_snippet="2U, 3U, 6U, 10U, 15U, 21U, 28U, 36U,",
    ),
    MutantSpec(
        mutant_id="mut_domain_sep_swap",
        description="Swapped SHA-3 domain separator to SHAKE domain separator in sha3_256_init",
        target_file="sha3_keccak.c",
        target_function="sha3_256_init",
        old_snippet="keccak_init(st, SHA3_256_RATE, (uint8_t)KECCAK_DS_SHA3);",
        new_snippet="keccak_init(st, SHA3_256_RATE, (uint8_t)KECCAK_DS_SHAKE);",
    ),
    MutantSpec(
        mutant_id="mut_pad_drop_end_bit",
        description="Dropped final 0x80 pad10*1 end bit XOR in keccak_pad_block",
        target_file="sha3_keccak.c",
        target_function="keccak_pad_block",
        old_snippet="st->lanes[end_lane] ^= ((uint64_t)KECCAK_PAD_END_BYTE) << end_shift;",
        new_snippet="st->lanes[end_lane] ^= ((uint64_t)0U) << end_shift;",
    ),
    MutantSpec(
        mutant_id="mut_sha384_k",
        description="Corrupted SHA-384 round constant K[0] (0x428a2f98d728ae22 -> ...23) checked by sha384_k_const",
        target_file="sha384_core.c",
        target_function="sha384_k_const",
        old_snippet="0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL,",
        new_snippet="0x428a2f98d728ae23ULL, 0x7137449123ef65cdULL,",
    ),
    MutantSpec(
        mutant_id="mut_sha384_len_carry_drop",
        description="Dropped 64-to-128-bit length carry increment in sha384_add_bits",
        target_file="sha384_core.c",
        target_function="sha384_add_bits",
        old_snippet="  if (new_lo < st->len_lo) {\n    st->len_hi += 1ULL;\n  }",
        new_snippet="  if (new_lo < st->len_lo) {\n    st->len_hi += 0ULL;\n  }",
    ),
    MutantSpec(
        mutant_id="mut_hmac_ipad_opad_swap",
        description="Swapped HMAC ipad/opad XOR constants in hmac_prepare_pads",
        target_file="hmac_hkdf.c",
        target_function="hmac_prepare_pads",
        old_snippet=(
            "    ipad[i] = (uint8_t)(key_block[i] ^ HMAC_IPAD_BYTE);\n"
            "    opad[i] = (uint8_t)(key_block[i] ^ HMAC_OPAD_BYTE);"
        ),
        new_snippet=(
            "    ipad[i] = (uint8_t)(key_block[i] ^ HMAC_OPAD_BYTE);\n"
            "    opad[i] = (uint8_t)(key_block[i] ^ HMAC_IPAD_BYTE);"
        ),
    ),
    MutantSpec(
        mutant_id="mut_hkdf_counter_zero",
        description="Started HKDF-Expand block counter at 0 instead of 1 in hkdf_block_counter",
        target_file="hmac_hkdf.c",
        target_function="hkdf_block_counter",
        old_snippet="return (uint8_t)(block_index_zero_based + 1U);",
        new_snippet="return (uint8_t)(block_index_zero_based);",
    ),
)

KAT_C_SOURCES: tuple[str, ...] = (
    "sha3_keccak.c",
    "sha384_core.c",
    "hmac_hkdf.c",
    "sha3_kdf_kat_harness.c",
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
    with tempfile.TemporaryDirectory(prefix=f"sha3_kdf_{spec.mutant_id}_") as td:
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

        # Also verify the SHA-3/KDF KAT harness fails closed on the mutant
        kat_bin = work / "kat_mut"
        cc_res = subprocess.run(
            ["gcc", "-std=c99", "-O2", *KAT_C_SOURCES, "-o", str(kat_bin)],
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
    parser = argparse.ArgumentParser(description="Run 8 adversarial SHA-3/KDF single-defect mutants against WP + KAT.")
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

    with tempfile.TemporaryDirectory(prefix="sha3_kdf_mut_share_") as share_tmp:
        wp_share = pathlib.Path(share_tmp) / "wp"
        overlaid = prepare_wp_share(fc_bin, mlw_dir, wp_share)
        results: list[dict[str, Any]] = []
        for spec in MUTANTS:
            res = run_mutant(spec, c_dir, fc_bin, wp_share)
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
