#!/usr/bin/env python3
"""Adversarial 13-mutant fail-closed rejection suite for ccsds-rs255-case-study.

Applies 13 isolated single-defect mutations to temporary copies of the 4 core C99
translation units (never modifying the source tree) and asserts that:
  1. Frama-C WP + RTE (with 12/12 canonical proved .mlw theories and -wp-cache none)
     rejects the mutated function's contract obligation (non-valid).
  2. The compiled CCSDS KAT harness rejects the mutated binary (non-zero exit).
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

KAT_SOURCES: tuple[str, ...] = (
    "ccsds_gf256.c",
    "ccsds_rs255.c",
    "ccsds_sync_crc.c",
    "ccsds_packet.c",
    "ccsds_rs255_kat_harness.c",
)


@dataclass(frozen=True)
class MutantSpec:
    mutant_id: str
    description: str
    target_file: str
    target_function: str
    old_snippet: str
    new_snippet: str


MUTANTS: tuple[MutantSpec, ...] = (
    MutantSpec(
        mutant_id="mut_gf256_poly",
        description="Wrong GF(2^8) reduction polynomial (0x87 -> 0x1B AES poly) in ccsds_gf_xtime",
        target_file="ccsds_gf256.c",
        target_function="ccsds_gf_xtime",
        old_snippet="  uint8_t mask = (uint8_t)((0U - hi) & CCSDS_GF_POLY);",
        new_snippet="  uint8_t mask = (uint8_t)((0U - hi) & 0x1BU);",
    ),
    MutantSpec(
        mutant_id="mut_dual_basis_col",
        description="Single bit flip in Berlekamp dual-basis column 0 (0x8D -> 0x8C) in ccsds_conv_to_dual_raw",
        target_file="ccsds_gf256.c",
        target_function="ccsds_conv_to_dual_raw",
        old_snippet="  0x8DU, 0xEFU, 0xECU, 0x86U, 0xFAU, 0x99U, 0xAFU, 0x7BU",
        new_snippet="  0x8CU, 0xEFU, 0xECU, 0x86U, 0xFAU, 0x99U, 0xAFU, 0x7BU",
    ),
    MutantSpec(
        mutant_id="mut_rs_gen_coeff",
        description="Corrupted RS(255,223) generator polynomial coefficient g_1 (0x5B -> 0x5A) in ccsds_rs_gen_poly_at",
        target_file="ccsds_rs255.c",
        target_function="ccsds_rs_gen_poly_at",
        old_snippet="  0x01U, 0x5BU, 0x7FU, 0x56U, 0x10U, 0x1EU, 0x0DU, 0xEBU,",
        new_snippet="  0x01U, 0x5AU, 0x7FU, 0x56U, 0x10U, 0x1EU, 0x0DU, 0xEBU,",
    ),
    MutantSpec(
        mutant_id="mut_forney_fcr_exp",
        description="Off-by-one Forney FCR exponent (CCSDS_RS_FCR - 1 -> CCSDS_RS_FCR) in ccsds_rs_forney_mag",
        target_file="ccsds_rs255.c",
        target_function="ccsds_rs_forney_mag",
        old_snippet="  uint8_t num2 = ccsds_gf_pow(x_inv, (uint8_t)(CCSDS_RS_FCR - 1U));",
        new_snippet="  uint8_t num2 = ccsds_gf_pow(x_inv, (uint8_t)CCSDS_RS_FCR);",
    ),
    MutantSpec(
        mutant_id="mut_bm_degree_guard",
        description="Weakened Berlekamp-Massey degree/LFSR guard (CCSDS_RS_T -> CCSDS_RS_PARITY) in ccsds_rs_berlekamp_massey",
        target_file="ccsds_rs255.c",
        target_function="ccsds_rs_berlekamp_massey",
        old_snippet="  if (el > CCSDS_RS_T || deg_lam == 0U || deg_lam > CCSDS_RS_T) {",
        new_snippet="  if (el > CCSDS_RS_PARITY || deg_lam == 0U || deg_lam > CCSDS_RS_PARITY) {",
    ),
    MutantSpec(
        mutant_id="mut_rs_encode_conv_noop",
        description="No-op / zero-parity sabotage skipping LFSR step in ccsds_rs_encode_conv",
        target_file="ccsds_rs255.c",
        target_function="ccsds_rs_encode_conv",
        old_snippet="    ccsds_rs_lfsr_step(parity, msg[i]);",
        new_snippet="    (void)msg[i];",
    ),
    MutantSpec(
        mutant_id="mut_rs_syndromes_zero",
        description="Zeroed syndrome accumulation output in ccsds_rs_syndromes_conv",
        target_file="ccsds_rs255.c",
        target_function="ccsds_rs_syndromes_conv",
        old_snippet="    syn[i] = acc;",
        new_snippet="    syn[i] = 0U;",
    ),
    MutantSpec(
        mutant_id="mut_rs_postcheck_disabled",
        description="Disabled post-correction zero-syndrome re-check in ccsds_rs_decode_conv_padded",
        target_file="ccsds_rs255.c",
        target_function="ccsds_rs_decode_conv_padded",
        old_snippet="  if (any_syn != 0U) {",
        new_snippet="  if (any_syn == 2U) {",
    ),
    MutantSpec(
        mutant_id="mut_rs_virtual_fill_guard",
        description="Disabled virtual-fill err_pos[0] < pad guard in ccsds_rs_decode_conv_padded",
        target_file="ccsds_rs255.c",
        target_function="ccsds_rs_decode_conv_padded",
        old_snippet="  if (err_pos[0] < pad) {",
        new_snippet="  if (err_pos[0] > 255U) {",
    ),
    MutantSpec(
        mutant_id="mut_crc16_init",
        description="Wrong CRC-16-CCITT initial seed (0xFFFF -> 0x0000) in ccsds_crc16_ccitt",
        target_file="ccsds_sync_crc.c",
        target_function="ccsds_crc16_ccitt",
        old_snippet="  uint16_t crc = CCSDS_CRC16_INIT;",
        new_snippet="  uint16_t crc = 0x0000U;",
    ),
    MutantSpec(
        mutant_id="mut_prng_tap",
        description="Corrupted Section 10 LFSR feedback tap (s >> 3 -> s >> 2) in ccsds_prng_byte",
        target_file="ccsds_sync_crc.c",
        target_function="ccsds_prng_byte",
        old_snippet="                   ((uint32_t)s >> 3U) ^",
        new_snippet="                   ((uint32_t)s >> 2U) ^",
    ),
    MutantSpec(
        mutant_id="mut_spp_version_check",
        description="Bypassed Space Packet Version==0 fail-closed guard (ver != 0 -> ver > 7) in ccsds_spp_decode_header",
        target_file="ccsds_packet.c",
        target_function="ccsds_spp_decode_header",
        old_snippet="  if (ver != 0U) {\n    return -1;\n  }",
        new_snippet="  if (ver > 7U) {\n    return -1;\n  }",
    ),
    MutantSpec(
        mutant_id="mut_cadu_tx_skip_prng",
        description="Skipped Section 10 PRNG randomization in ccsds_cadu_tx_packet",
        target_file="ccsds_packet.c",
        target_function="ccsds_cadu_tx_packet",
        old_snippet="  if (randomize != 0U) {\n    ccsds_derandomize(cadu_out + CCSDS_ASM_BYTES, cb_len);\n  }",
        new_snippet="  if (randomize == 255U) {\n    ccsds_derandomize(cadu_out + CCSDS_ASM_BYTES, cb_len);\n  }",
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
    with tempfile.TemporaryDirectory(prefix=f"ccsds_{spec.mutant_id}_") as td:
        work = pathlib.Path(td)
        for p in sorted(c_dir.iterdir()):
            if p.is_file() and p.suffix in (".h", ".c"):
                shutil.copy2(p, work / p.name)

        src_path = work / spec.target_file
        original = src_path.read_text(encoding="utf-8")
        if original.count(spec.old_snippet) != 1:
            raise RuntimeError(
                f"Mutant {spec.mutant_id} ({spec.target_file}): expected exactly 1 match for snippet, "
                f"found {original.count(spec.old_snippet)}"
            )
        src_path.write_text(original.replace(spec.old_snippet, spec.new_snippet, 1), encoding="utf-8")

        wp_json = work / "wp.json"
        wp_cmd = [
            "timeout",
            "-k",
            "5",
            "90",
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

        # Also verify the standalone CCSDS KAT harness fails closed on the mutant
        kat_bin = work / "kat_mut"
        cc_res = subprocess.run(
            ["gcc", "-std=c99", "-O2", *KAT_SOURCES, "-o", str(kat_bin)],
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
    parser = argparse.ArgumentParser(description="Run 13 adversarial CCSDS RS(255,223) mutants against WP + KAT.")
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
            case_dir.parent.parent / "Frama-C-Verification" / "wp-why3-proofcheck" / "mlw_sync" / "canonical_mlw",
        ):
            if cand.is_dir():
                mlw_dir = cand
                break

    fc_bin = find_framac_bin()
    t_start = time.monotonic()

    with tempfile.TemporaryDirectory(prefix="ccsds_mut_share_") as share_tmp:
        wp_share = pathlib.Path(share_tmp) / "wp"
        overlaid = prepare_wp_share(fc_bin, mlw_dir, wp_share)
        if overlaid != 12:
            raise SystemExit(f"ERROR: expected 12 canonical .mlw files overlaid, got {overlaid}.")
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
        f"[mutants] Summary: WP rejected {wp_rejected_count}/{len(MUTANTS)}, KAT rejected {kat_rejected_count}/{len(MUTANTS)}."
    )
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
