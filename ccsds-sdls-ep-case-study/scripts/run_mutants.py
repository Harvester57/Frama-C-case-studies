#!/usr/bin/env python3
"""Adversarial 11-mutant fail-closed rejection suite for ccsds-sdls-ep-case-study.

Applies 11 isolated single-defect mutations (including 3 permanent anti-theater
mutants: CEX A inactive OTAR master key, CEX B skipped TM FECF CRC-16 check,
CEX C skipped TC GCM crypto verification) to temporary copies of the CCSDS
355.0-B-2 SDLS + CCSDS 355.1-B-1 SDLS-EP ISO C99 sources (never modifying the
source tree) and asserts that:
  1. Frama-C WP + RTE (with all 12 canonical proved .mlw theories overlaid,
     sibling -I include paths, and -wp-cache none) rejects the mutated
     function's contract obligation (non-valid > 0).
  2. The standalone SDLS-EP KAT harness (linked with aes256-gcm and
     ccsds-rs255 sibling C sources) rejects the mutated binary (exit_code != 0).
Writes reports/mutants_report.json.
"""

from __future__ import annotations

import argparse
import json
import os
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


# Exact anchors finalized against c/sdls_sa.c, c/sdls_frame.c, and c/sdls_ep.c
MUTANTS: tuple[MutantSpec, ...] = (
    MutantSpec(
        mutant_id="mut_arsn_allow_replay",
        description="Allows exact ARSN replay (delta == 0) in sdls_arsn_check_window",
        target_file="sdls_sa.c",
        target_function="sdls_arsn_check_window",
        old_snippet="  if (delta == 0U) {\n    return SDLS_ERR_REPLAY;\n  }",
        new_snippet="  if (0) {\n    return SDLS_ERR_REPLAY;\n  }",
    ),
    MutantSpec(
        mutant_id="mut_sa_start_skip_gvcid",
        description="Skips duplicate active GVCID collision check in sdls_ep_sa_start",
        target_file="sdls_ep.c",
        target_function="sdls_ep_sa_start",
        old_snippet=(
            "              if (ctx->sas[s].gvcid.vcid == vcid) {\n"
            "                sdls_ctx_log_event(ctx, SDLS_EID_SA_STATE_ERR, spi, SDLS_ERR_DUPLICATE_GVCID, 0U);\n"
            "                return SDLS_ERR_DUPLICATE_GVCID;\n"
            "              }"
        ),
        new_snippet=(
            "              if (0) {\n"
            "                sdls_ctx_log_event(ctx, SDLS_EID_SA_STATE_ERR, spi, SDLS_ERR_DUPLICATE_GVCID, 0U);\n"
            "                return SDLS_ERR_DUPLICATE_GVCID;\n"
            "              }"
        ),
    ),
    MutantSpec(
        mutant_id="mut_sa_skip_operational",
        description="Skips SA_OPERATIONAL state check in sdls_tc_process_security",
        target_file="sdls_frame.c",
        target_function="sdls_tc_process_security",
        old_snippet=(
            "  if (ctx->sas[spi].sa_state != SA_OPERATIONAL) {\n"
            "    sdls_ctx_log_event(ctx, SDLS_EID_SA_STATE_ERR, spi, SDLS_ERR_SA_STATE, 0U);\n"
            "    sdls_fail_zero_pt(ctx, pt_out, SDLS_TC_MAX_PT_BYTES, pt_len_out, spi_out);\n"
            "    return SDLS_ERR_SA_STATE;\n"
            "  }"
        ),
        new_snippet=(
            "  if (0) {\n"
            "    sdls_ctx_log_event(ctx, SDLS_EID_SA_STATE_ERR, spi, SDLS_ERR_SA_STATE, 0U);\n"
            "    sdls_fail_zero_pt(ctx, pt_out, SDLS_TC_MAX_PT_BYTES, pt_len_out, spi_out);\n"
            "    return SDLS_ERR_SA_STATE;\n"
            "  }"
        ),
    ),
    MutantSpec(
        mutant_id="mut_tc_len_underflow",
        description="Weakens TC frame length underflow guard in sdls_tc_process_security",
        target_file="sdls_frame.c",
        target_function="sdls_tc_process_security",
        old_snippet=(
            "  min_len = SDLS_TC_AAD_BYTES + tag_len;\n"
            "  if (sec_len < min_len) {\n"
            "    sdls_fail_zero_pt(ctx, pt_out, SDLS_TC_MAX_PT_BYTES, pt_len_out, spi_out);\n"
            "    return SDLS_ERR_UNDERFLOW;\n"
            "  }"
        ),
        new_snippet=(
            "  min_len = SDLS_TC_AAD_BYTES + tag_len;\n"
            "  if (0) {\n"
            "    sdls_fail_zero_pt(ctx, pt_out, SDLS_TC_MAX_PT_BYTES, pt_len_out, spi_out);\n"
            "    return SDLS_ERR_UNDERFLOW;\n"
            "  }"
        ),
    ),
    MutantSpec(
        mutant_id="mut_tm_arsn_mutate_on_fail",
        description="Mutates SA ARSN on authentication failure in sdls_tm_process_security",
        target_file="sdls_frame.c",
        target_function="sdls_tm_process_security",
        old_snippet=(
            "  if (crypto_rc != SDLS_OK) {\n"
            "    sdls_ctx_log_event(ctx, SDLS_EID_AUTH_ERR, spi, SDLS_ERR_AUTH_FAILED, 1U);\n"
            "    sdls_fail_zero_pt(ctx, pt_out, SDLS_TM_MAX_PT_BYTES, pt_len_out, spi_out);\n"
            "    return SDLS_ERR_AUTH_FAILED;\n"
            "  }"
        ),
        new_snippet=(
            "  if (crypto_rc != SDLS_OK) {\n"
            "    ctx->sas[spi].arsn = rx_arsn;\n"
            "    sdls_ctx_log_event(ctx, SDLS_EID_AUTH_ERR, spi, SDLS_ERR_AUTH_FAILED, 1U);\n"
            "    sdls_fail_zero_pt(ctx, pt_out, SDLS_TM_MAX_PT_BYTES, pt_len_out, spi_out);\n"
            "    return SDLS_ERR_AUTH_FAILED;\n"
            "  }"
        ),
    ),
    MutantSpec(
        mutant_id="mut_otar_allow_session_mkid",
        description="Skips KEY_TYPE_MASTER guard on OTAR master key in sdls_ep_key_otar",
        target_file="sdls_ep.c",
        target_function="sdls_ep_key_otar",
        old_snippet=(
            "  if (ctx->keys[mkid].key_type != KEY_TYPE_MASTER) {\n"
            "    sdls_ctx_log_event(ctx, SDLS_EID_MKID_INVALID, mkid, SDLS_ERR_KEY_TYPE, 1U);\n"
            "    return SDLS_ERR_KEY_TYPE;\n"
            "  }"
        ),
        new_snippet=(
            "  if (0) {\n"
            "    sdls_ctx_log_event(ctx, SDLS_EID_MKID_INVALID, mkid, SDLS_ERR_KEY_TYPE, 1U);\n"
            "    return SDLS_ERR_KEY_TYPE;\n"
            "  }"
        ),
    ),
    MutantSpec(
        mutant_id="mut_otar_install_active",
        description="Installs OTAR keys directly as KEY_ACTIVE instead of KEY_PREACTIVE in sdls_ep_key_otar",
        target_file="sdls_ep.c",
        target_function="sdls_ep_key_otar",
        old_snippet="    ctx->keys[ekid].key_state = KEY_PREACTIVE;",
        new_snippet="    ctx->keys[ekid].key_state = KEY_ACTIVE;",
    ),
    MutantSpec(
        mutant_id="mut_key_deactivate_in_use",
        description="Skips operational/keyed SA key-in-use guard in sdls_ep_key_deactivate",
        target_file="sdls_ep.c",
        target_function="sdls_ep_key_deactivate",
        old_snippet=(
            "      if (ctx->sas[s].sa_state == SA_OPERATIONAL || ctx->sas[s].sa_state == SA_KEYED) {\n"
            "        if (ctx->sas[s].service_type != SDLS_SVC_CLEAR) {\n"
            "          if (ctx->sas[s].ekid == kid) {\n"
            "            sdls_ctx_log_event(ctx, SDLS_EID_KEY_TRANSITION_ERR, kid, SDLS_ERR_KEY_STATE, 0U);\n"
            "            return SDLS_ERR_KEY_STATE;\n"
            "          }\n"
            "        }\n"
            "      }"
        ),
        new_snippet=(
            "      if (ctx->sas[s].sa_state == SA_OPERATIONAL || ctx->sas[s].sa_state == SA_KEYED) {\n"
            "        if (ctx->sas[s].service_type != SDLS_SVC_CLEAR) {\n"
            "          if (0) {\n"
            "            sdls_ctx_log_event(ctx, SDLS_EID_KEY_TRANSITION_ERR, kid, SDLS_ERR_KEY_STATE, 0U);\n"
            "            return SDLS_ERR_KEY_STATE;\n"
            "          }\n"
            "        }\n"
            "      }"
        ),
    ),
    MutantSpec(
        mutant_id="mut_otar_inactive_mkid",
        description="CEX A: skips KEY_ACTIVE state guard on OTAR master key in sdls_ep_key_otar",
        target_file="sdls_ep.c",
        target_function="sdls_ep_key_otar",
        old_snippet=(
            "  if (ctx->keys[mkid].key_state != KEY_ACTIVE) {\n"
            "    sdls_ctx_log_event(ctx, SDLS_EID_MKID_STATE_ERR, mkid, SDLS_ERR_KEY_STATE, 1U);\n"
            "    return SDLS_ERR_KEY_STATE;\n"
            "  }"
        ),
        new_snippet=(
            "  if (0) {\n"
            "    sdls_ctx_log_event(ctx, SDLS_EID_MKID_STATE_ERR, mkid, SDLS_ERR_KEY_STATE, 1U);\n"
            "    return SDLS_ERR_KEY_STATE;\n"
            "  }"
        ),
    ),
    MutantSpec(
        mutant_id="mut_tm_skip_fecf_verify",
        description="CEX B: skips CRC-16 FECF verification in sdls_tm_process_security",
        target_file="sdls_frame.c",
        target_function="sdls_tm_process_security",
        old_snippet=(
            "  if (ccsds_crc16_verify(frame, SDLS_TM_FRAME_BYTES) != 1) {\n"
            "    sdls_ctx_log_event(ctx, SDLS_EID_FECF_ERR, 0U, SDLS_ERR_BAD_FECF, 0U);\n"
            "    sdls_fail_zero_pt(ctx, pt_out, SDLS_TM_MAX_PT_BYTES, pt_len_out, spi_out);\n"
            "    return SDLS_ERR_BAD_FECF;\n"
            "  }"
        ),
        new_snippet=(
            "  if (0) {\n"
            "    sdls_ctx_log_event(ctx, SDLS_EID_FECF_ERR, 0U, SDLS_ERR_BAD_FECF, 0U);\n"
            "    sdls_fail_zero_pt(ctx, pt_out, SDLS_TM_MAX_PT_BYTES, pt_len_out, spi_out);\n"
            "    return SDLS_ERR_BAD_FECF;\n"
            "  }"
        ),
    ),
    MutantSpec(
        mutant_id="mut_tc_skip_crypto_verify",
        description="CEX C: replaces sdls_tc_process_crypto call with crypto_rc = SDLS_OK in sdls_tc_process_security",
        target_file="sdls_frame.c",
        target_function="sdls_tc_process_security",
        old_snippet=(
            "  crypto_rc = sdls_tc_process_crypto(ctx,\n"
            "                                     spi,\n"
            "                                     svc,\n"
            "                                     ekid,\n"
            "                                     rx_arsn,\n"
            "                                     sec_frame,\n"
            "                                     pt_len,\n"
            "                                     pt_out);"
        ),
        new_snippet="  crypto_rc = SDLS_OK;",
    ),
)

LOCAL_KAT_C_SOURCES: tuple[str, ...] = (
    "sdls_sa.c",
    "sdls_frame.c",
    "sdls_ep.c",
    "sdls_link.c",
    "sdls_ep_kat_harness.c",
)

AES256_GCM_C_SOURCES: tuple[str, ...] = (
    "aes256_block.c",
    "ghash_gf128.c",
    "aes256_gcm.c",
)

CCSDS_RS255_C_SOURCES: tuple[str, ...] = (
    "ccsds_gf256.c",
    "ccsds_rs255.c",
    "ccsds_sync_crc.c",
    "ccsds_packet.c",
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


def find_sibling_c_dir(
    case_dir: pathlib.Path,
    explicit: pathlib.Path | None,
    sibling_name: str,
    required_files: tuple[str, ...],
) -> pathlib.Path:
    candidates: list[pathlib.Path] = []
    if explicit is not None:
        candidates.append(explicit)
    candidates.extend(
        [
            case_dir.parent / sibling_name / "c",
            pathlib.Path(f"/tmp/work/{sibling_name}/c"),
        ]
    )
    for cand in candidates:
        if all((cand / fname).is_file() for fname in required_files):
            return cand.resolve()
    raise RuntimeError(f"Could not locate {sibling_name}/c with {', '.join(required_files)}")


def find_framac_bin() -> str:
    env_bin = os.environ.get("FRAMA_C_BIN", "").strip()
    if env_bin:
        return env_bin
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
    aes_c_dir: pathlib.Path,
    rs_c_dir: pathlib.Path,
    fc_bin: str,
    wp_share: pathlib.Path,
) -> dict[str, Any]:
    t0 = time.monotonic()
    cpp_extra = f"-I{aes_c_dir} -I{rs_c_dir}"
    with tempfile.TemporaryDirectory(prefix=f"sdls_ep_{spec.mutant_id}_") as td:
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
            f"-cpp-extra-args={cpp_extra}",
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

        # Also verify the standalone SDLS-EP KAT harness fails closed on the mutant
        kat_bin = work / "kat_mut"
        cc_cmd = [
            "gcc",
            "-std=c99",
            "-O2",
            f"-I{work}",
            f"-I{aes_c_dir}",
            f"-I{rs_c_dir}",
            *LOCAL_KAT_C_SOURCES,
            *(str(aes_c_dir / s) for s in AES256_GCM_C_SOURCES),
            *(str(rs_c_dir / s) for s in CCSDS_RS255_C_SOURCES),
            "-o",
            str(kat_bin),
        ]
        cc_res = subprocess.run(cc_cmd, cwd=str(work), capture_output=True, text=True, check=False)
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
        description="Run 11 adversarial CCSDS 355.0/355.1 SDLS-EP single-defect mutants against WP + KAT."
    )
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--mlw-dir", type=pathlib.Path, default=None, help="Canonical proved .mlw directory")
    parser.add_argument("--aes-c-dir", type=pathlib.Path, default=None, help="Path to aes256-gcm-case-study/c")
    parser.add_argument("--rs-c-dir", type=pathlib.Path, default=None, help="Path to ccsds-rs255-case-study/c")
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

    aes_c_dir = find_sibling_c_dir(
        case_dir, args.aes_c_dir, "aes256-gcm-case-study", ("aes256_gcm_spec.h", *AES256_GCM_C_SOURCES)
    )
    rs_c_dir = find_sibling_c_dir(
        case_dir, args.rs_c_dir, "ccsds-rs255-case-study", ("ccsds_packet_spec.h", *CCSDS_RS255_C_SOURCES)
    )
    out_path = args.out or (case_dir / "reports" / "mutants_report.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)

    mlw_dir = args.mlw_dir
    if mlw_dir is None:
        env_mlw = os.environ.get("CANONICAL_MLW_DIR") or os.environ.get("WP_CANONICAL_MLW")
        cands: list[pathlib.Path] = []
        if env_mlw:
            cands.append(pathlib.Path(env_mlw))
        cands.extend(
            [
                pathlib.Path("/tmp/work/wp_mlw/canonical_mlw"),
                case_dir.parent / "wp-why3-proofcheck" / "mlw_sync" / "canonical_mlw",
                case_dir.parent.parent / "Frama-C-Verification" / "wp-why3-proofcheck" / "mlw_sync" / "canonical_mlw",
            ]
        )
        for cand in cands:
            if cand.is_dir():
                mlw_dir = cand
                break

    fc_bin = find_framac_bin()
    t_start = time.monotonic()

    with tempfile.TemporaryDirectory(prefix="sdls_ep_mut_share_") as share_tmp:
        wp_share = pathlib.Path(share_tmp) / "wp"
        overlaid = prepare_wp_share(fc_bin, mlw_dir, wp_share)
        results: list[dict[str, Any]] = []
        for spec in MUTANTS:
            res = run_mutant(spec, c_dir, aes_c_dir, rs_c_dir, fc_bin, wp_share)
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
