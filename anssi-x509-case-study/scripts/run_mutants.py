#!/usr/bin/env python3
"""Adversarial 15-mutant fail-closed rejection suite for anssi-x509-case-study.

First runs an unmutated WP baseline check per unique (target_file, target_function)
using the exact same -wp-no-init-const, -wp-prover (alt-ergo,cvc5), and
-wp-timeout across all 6 verified ANSSI + PKI bridge library TUs to ensure slow
valid proofs can never masquerade as mutant rejections. Then applies 15 isolated
single-defect mutations to temporary copies of the verified ISO C99 sources
(never modifying the source tree) and asserts that:
  1. Frama-C WP + RTE (with all 12 canonical proved .mlw theories overlaid,
     -wp-no-init-const, alt-ergo,cvc5 only, and -wp-cache none) parses cleanly
     and rejects at least one non-RTE semantic contract obligation
     (wp_goals_total > 0 and wp_failed_non_rte_count > 0).
  2. The 12-TU production ANSSI x509-parser + verified PKI bridge + P-384/SHA-384
     KAT harness compiles cleanly and rejects the mutated binary at runtime
     (exit_code != 0 and "KAT FAILURE:" in stderr).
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


MUTANTS: tuple[MutantSpec, ...] = (
    MutantSpec(
        mutant_id="mut_bufs_differ_skip_last",
        description="Stops comparison loop one byte early (n - 1) in bufs_differ, missing last-byte differences",
        target_file="x509-utils.c",
        target_function="bufs_differ",
        old_snippet="for (i = 0; i < n; i++) {",
        new_snippet="for (i = 0; (n > 0) && (i < n - 1); i++) {",
    ),
    MutantSpec(
        mutant_id="mut_get_length_allow_indefinite",
        description="Skips BER indefinite-length (0x80) rejection in get_length",
        target_file="x509-common.c",
        target_function="get_length",
        old_snippet=(
            "\tif (b0 == 0x80) {\n"
            "\t\tret = -X509_FILE_LINE_NUM_ERR;\n"
            "\t\tERROR_TRACE_APPEND(X509_FILE_LINE_NUM_ERR);\n"
            "\t\tgoto out;\n"
            "\t}"
        ),
        new_snippet=("\tif (b0 == 0x80) {\n\t\t*adv_len = 0;\n\t\t*eaten = 1;\n\t\tret = 0;\n\t\tgoto out;\n\t}"),
    ),
    MutantSpec(
        mutant_id="mut_get_length_allow_nonminimal_1b",
        description="Accepts non-minimal 1-byte long-form DER lengths (<= 127) in get_length",
        target_file="x509-common.c",
        target_function="get_length",
        old_snippet="\t\tif (l <= 127) {",
        new_snippet="\t\tif (0 && l <= 127) {",
    ),
    MutantSpec(
        mutant_id="mut_get_length_allow_overflow",
        description="Skips remaining-buffer bounds check ((len - rbytes) < l) in get_length",
        target_file="x509-common.c",
        target_function="get_length",
        old_snippet="\tif ((len - rbytes) < l) {",
        new_snippet="\tif (0 && ((len - rbytes) < l)) {",
    ),
    MutantSpec(
        mutant_id="mut_parse_id_len_skip_tag",
        description="Skips expected ASN.1 tag type check (t != exp_type) in parse_id_len",
        target_file="x509-common.c",
        target_function="parse_id_len",
        old_snippet="\tif (t != exp_type) {",
        new_snippet="\tif (0 && t != exp_type) {",
    ),
    MutantSpec(
        mutant_id="mut_parse_integer_nonminimal",
        description="Accepts non-minimal leading 0x00 octet in DER INTEGER (_parse_integer)",
        target_file="x509-common.c",
        target_function="_parse_integer",
        old_snippet="\t\tif ((buf[0] == 0) && ((buf[1] & 0x80) == 0)) {",
        new_snippet="\t\tif (0 && (buf[0] == 0) && ((buf[1] & 0x80) == 0)) {",
    ),
    MutantSpec(
        mutant_id="mut_cert_skip_trailing_check",
        description="Accepts trailing bytes after outer certificate SEQUENCE in parse_x509_cert",
        target_file="x509-cert-parser.c",
        target_function="parse_x509_cert",
        old_snippet=(
            "\tif (seq_data_len != len) {\n"
            "\t\tret = -X509_FILE_LINE_NUM_ERR;\n"
            "\t\tERROR_TRACE_APPEND(X509_FILE_LINE_NUM_ERR);\n"
            "\t\tgoto out;\n"
            "\t}"
        ),
        new_snippet=(
            "\tif (seq_data_len > len) {\n\t\tret = -X509_FILE_LINE_NUM_ERR;\n\t\tgoto out;\n\t}\n\tlen = seq_data_len;"
        ),
    ),
    MutantSpec(
        mutant_id="mut_cert_skip_sig_alg_match",
        description="Skips outer vs tbsCertificate signatureAlgorithm equality check in parse_x509_signatureAlgorithm",
        target_file="x509-cert-parser.c",
        target_function="parse_x509_signatureAlgorithm",
        old_snippet="\tret = bufs_differ(cert + ctx->tbs_sig_alg_start, cert + off, prev_len);",
        new_snippet="\tret = 0;",
    ),
    MutantSpec(
        mutant_id="mut_crl_skip_trailing_check",
        description="Accepts trailing bytes after outer CRL SEQUENCE in parse_x509_crl",
        target_file="x509-crl-parser.c",
        target_function="parse_x509_crl",
        old_snippet=(
            "\tif (seq_data_len != len) {\n"
            "\t\tret = -X509_FILE_LINE_NUM_ERR;\n"
            "\t\tERROR_TRACE_APPEND(X509_FILE_LINE_NUM_ERR);\n"
            "\t\tgoto out;\n"
            "\t}"
        ),
        new_snippet=(
            "\tif (seq_data_len > len) {\n\t\tret = -X509_FILE_LINE_NUM_ERR;\n\t\tgoto out;\n\t}\n\tlen = seq_data_len;"
        ),
    ),
    MutantSpec(
        mutant_id="mut_relaxed_bad_eaten",
        description="Returns off-by-one *eaten in parse_x509_cert_relaxed",
        target_file="x509-parser.c",
        target_function="parse_x509_cert_relaxed",
        old_snippet="\t/* Certificate has that exact length */\n\t*eaten = hdr_len + data_len;",
        new_snippet="\t/* MUTANT */\n\t*eaten = hdr_len + data_len - 1;",
    ),
    MutantSpec(
        mutant_id="mut_parse_boolean_allow_0x01",
        description="Accepts non-canonical DER BOOLEAN 0x01 in parse_boolean",
        target_file="x509-common.c",
        target_function="parse_boolean",
        old_snippet="\tswitch (buf[2]) {\n\tcase 0x00: /* FALSE */\n\tcase 0xff: /* TRUE  */\n\t\tbreak;",
        new_snippet="\tswitch (buf[2]) {\n\tcase 0x00: /* FALSE */\n\tcase 0x01: /* MUTANT */\n\tcase 0xff: /* TRUE  */\n\t\tbreak;",
    ),
    MutantSpec(
        mutant_id="mut_cert_allow_v2_version",
        description="Accepts X.509 v2 (0x01) certificate version in parse_x509_tbsCertificate",
        target_file="x509-cert-parser.c",
        target_function="parse_x509_tbsCertificate",
        old_snippet=(
            "\tif (ctx->version != 0x02) {\n"
            "\t\tret = X509_PARSER_ERROR_VERSION_NOT_3;\n"
            "\t\tERROR_TRACE_APPEND(X509_FILE_LINE_NUM_ERR);\n"
            "\t\tgoto out;\n"
            "\t}"
        ),
        new_snippet=(
            "\tif ((ctx->version != 0x02) && (ctx->version != 0x01)) {\n"
            "\t\tret = X509_PARSER_ERROR_VERSION_NOT_3;\n"
            "\t\tERROR_TRACE_APPEND(X509_FILE_LINE_NUM_ERR);\n"
            "\t\tgoto out;\n"
            "\t}"
        ),
    ),
    MutantSpec(
        mutant_id="mut_cert_skip_validity_order",
        description="Skips notBefore >= notAfter validity ordering check in parse_x509_Validity",
        target_file="x509-cert-parser.c",
        target_function="parse_x509_Validity",
        old_snippet=(
            "\tif (not_before >= not_after) {\n"
            "\t\tret = -X509_FILE_LINE_NUM_ERR;\n"
            "\t\tERROR_TRACE_APPEND(X509_FILE_LINE_NUM_ERR);\n"
            "\t\tgoto out;\n"
            "\t}"
        ),
        new_snippet=(
            "\tif (0 && (not_before >= not_after)) {\n"
            "\t\tret = -X509_FILE_LINE_NUM_ERR;\n"
            "\t\tERROR_TRACE_APPEND(X509_FILE_LINE_NUM_ERR);\n"
            "\t\tgoto out;\n"
            "\t}"
        ),
    ),
    MutantSpec(
        mutant_id="mut_crl_skip_sig_alg_match",
        description="Skips outer vs tbsCertList signatureAlgorithm equality check in parse_x509_crl_signatureAlgorithm",
        target_file="x509-crl-parser.c",
        target_function="parse_x509_crl_signatureAlgorithm",
        old_snippet="\tret = bufs_differ(crl + ctx->tbs_sig_alg_start, crl + off, prev_len);",
        new_snippet="\tret = 0;",
    ),
    MutantSpec(
        mutant_id="mut_pki_bridge_skip_on_curve",
        description="Skips P-384 affine on-curve validation in x509_p384_extract_spki_point",
        target_file="x509-pki-bridge.c",
        target_function="x509_p384_extract_spki_point",
        old_snippet="if (p384_ec_is_point_affine(aff) != 1U) {",
        new_snippet="if (0 && (p384_ec_is_point_affine(aff) != 1U)) {",
    ),
)

WP_MUTANT_PROVERS = "alt-ergo,cvc5"
WP_MUTANT_TIMEOUT = "15"

RTE_GOAL_RE = re.compile(
    r"(?:^|_)rte_|(?:^|_)(?:mem_access|signed_overflow|unsigned_overflow|index_bound|shift"
    r"|division_by_zero|signed_downcast|unsigned_downcast|pointer_downcast|float_to_int)(?:_|$)",
    re.IGNORECASE,
)
ENSURES_GOAL_RE = re.compile(r"(?:^|_)ensures(?:_|$)", re.IGNORECASE)
ASSERT_GOAL_RE = re.compile(r"(?:^|_)assert(?:_|$)", re.IGNORECASE)

ANSSI_WP_SOURCES: tuple[str, ...] = (
    "x509-utils.c",
    "x509-common.c",
    "x509-crl-parser.c",
    "x509-cert-parser.c",
    "x509-parser.c",
    "x509-pki-bridge.c",
)

LOCAL_KAT_C_SOURCES: tuple[str, ...] = (
    *ANSSI_WP_SOURCES,
    "anssi_x509_kat_harness.c",
)

SIBLING_SPECS: tuple[tuple[str, str, tuple[str, ...], tuple[str, ...]], ...] = (
    (
        "p384",
        "p384-case-study",
        ("p384_ecdsa_spec.h",),
        ("p384_field.c", "p384_scalar.c", "p384_curve.c", "p384_ecdsa.c"),
    ),
    (
        "sha3",
        "sha3-kdf-case-study",
        ("sha384_spec.h",),
        ("sha384_core.c",),
    ),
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


def is_rte_goal(goal_name: str) -> bool:
    return bool(RTE_GOAL_RE.search(goal_name))


def classify_non_valid_goals(non_valid: list[dict[str, Any]]) -> tuple[list[dict[str, Any]], int, int]:
    non_rte = [g for g in non_valid if not is_rte_goal(str(g.get("goal") or ""))]
    ensures_cnt = sum(1 for g in non_rte if ENSURES_GOAL_RE.search(str(g.get("goal") or "")))
    assert_cnt = sum(1 for g in non_rte if ASSERT_GOAL_RE.search(str(g.get("goal") or "")))
    return non_rte, ensures_cnt, assert_cnt


def run_baseline_wp_check(
    target_file: str,
    target_function: str,
    c_dir: pathlib.Path,
    sibling_dirs: dict[str, pathlib.Path],
    fc_bin: str,
    wp_share: pathlib.Path,
) -> dict[str, Any]:
    """Verify the unmutated target function proves 100% cleanly at the exact mutant WP settings."""
    t0 = time.monotonic()
    cpp_extra = " ".join(f"-I{sibling_dirs[key]}" for key, _, _, _ in SIBLING_SPECS)
    with tempfile.TemporaryDirectory(prefix=f"anssi_x509_base_{target_function}_") as td:
        work = pathlib.Path(td)
        for src in sorted(c_dir.iterdir()):
            if src.is_file() and src.suffix in (".h", ".c"):
                shutil.copy2(src, work / src.name)
        wp_json = work / "wp.json"
        wp_cmd = [
            "timeout",
            "-k",
            "10",
            "300",
            "opam",
            "exec",
            "--",
            fc_bin,
            f"-cpp-extra-args={cpp_extra}",
            "-wp",
            "-wp-rte",
            "-wp-no-init-const",
            "-wp-share",
            str(wp_share),
            "-wp-par",
            "8",
            "-wp-fct",
            target_function,
            "-wp-prover",
            WP_MUTANT_PROVERS,
            "-wp-timeout",
            WP_MUTANT_TIMEOUT,
            "-wp-cache",
            "none",
            "-wp-report-json",
            str(wp_json),
            *ANSSI_WP_SOURCES,
        ]
        wp_res = subprocess.run(wp_cmd, cwd=str(work), capture_output=True, text=True, check=False)
        total_goals, non_valid = parse_wp_json(wp_json)
        passed = wp_res.returncode == 0 and total_goals > 0 and len(non_valid) == 0
    return {
        "target_file": f"c/{target_file}",
        "target_function": target_function,
        "wp_exit_code": wp_res.returncode,
        "wp_goals_total": total_goals,
        "wp_non_valid_count": len(non_valid),
        "wp_non_valid_goals": non_valid[:5],
        "passed": passed,
        "elapsed_seconds": round(time.monotonic() - t0, 3),
    }


def run_mutant(
    spec: MutantSpec,
    c_dir: pathlib.Path,
    sibling_dirs: dict[str, pathlib.Path],
    fc_bin: str,
    wp_share: pathlib.Path,
) -> dict[str, Any]:
    t0 = time.monotonic()
    cpp_extra = " ".join(f"-I{sibling_dirs[key]}" for key, _, _, _ in SIBLING_SPECS)
    with tempfile.TemporaryDirectory(prefix=f"anssi_x509_{spec.mutant_id}_") as td:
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
            "300",
            "opam",
            "exec",
            "--",
            fc_bin,
            f"-cpp-extra-args={cpp_extra}",
            "-wp",
            "-wp-rte",
            "-wp-no-init-const",
            "-wp-share",
            str(wp_share),
            "-wp-par",
            "8",
            "-wp-fct",
            spec.target_function,
            "-wp-prover",
            WP_MUTANT_PROVERS,
            "-wp-timeout",
            WP_MUTANT_TIMEOUT,
            "-wp-cache",
            "none",
            "-wp-report-json",
            str(wp_json),
            *ANSSI_WP_SOURCES,
        ]
        wp_res = subprocess.run(wp_cmd, cwd=str(work), capture_output=True, text=True, check=False)
        total_goals, non_valid = parse_wp_json(wp_json)
        non_rte_failed, failed_ensures_count, failed_assert_count = classify_non_valid_goals(non_valid)
        # Require non-RTE semantic contract rejection (not a syntax error or RTE-only failure)
        wp_non_rte_rejected = wp_res.returncode == 0 and total_goals > 0 and len(non_rte_failed) > 0
        wp_rejected = wp_non_rte_rejected

        # Compile and run the 12-TU production KAT harness to confirm runtime rejection
        kat_bin = work / "kat_mut"
        inc_flags = [f"-I{work}", *(f"-I{sibling_dirs[key]}" for key, _, _, _ in SIBLING_SPECS)]
        sib_srcs = [str(sibling_dirs[key] / s) for key, _, _, sources in SIBLING_SPECS for s in sources]
        cc_cmd = [
            "gcc",
            "-std=c99",
            "-O2",
            *inc_flags,
            *LOCAL_KAT_C_SOURCES,
            *sib_srcs,
            "-o",
            str(kat_bin),
        ]
        cc_res = subprocess.run(cc_cmd, cwd=str(work), capture_output=True, text=True, check=False)
        kat_compiled = cc_res.returncode == 0 and kat_bin.is_file()
        kat_rc = -1
        kat_stderr = ""
        if kat_compiled:
            run_res = subprocess.run(
                [str(kat_bin)], cwd=str(work), capture_output=True, text=True, timeout=180, check=False
            )
            kat_rc = run_res.returncode
            kat_stderr = (run_res.stderr or "").strip()[:500]
        kat_rejected = kat_compiled and kat_rc != 0 and ("KAT FAILURE:" in kat_stderr)

    elapsed = round(time.monotonic() - t0, 3)
    return {
        "mutant_id": spec.mutant_id,
        "description": spec.description,
        "target_file": f"c/{spec.target_file}",
        "target_function": spec.target_function,
        "wp_exit_code": wp_res.returncode,
        "wp_goals_total": total_goals,
        "wp_non_valid_count": len(non_valid),
        "wp_failed_non_rte_count": len(non_rte_failed),
        "wp_failed_ensures_count": failed_ensures_count,
        "wp_failed_assert_count": failed_assert_count,
        "wp_non_valid_goals": non_valid[:5],
        "wp_non_rte_failed_goals": non_rte_failed[:5],
        "wp_non_rte_rejected": wp_non_rte_rejected,
        "wp_rejected": wp_rejected,
        "kat_compiled": kat_compiled,
        "kat_exit_code": kat_rc,
        "kat_stderr": kat_stderr,
        "kat_rejected": kat_rejected,
        "elapsed_seconds": elapsed,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run 15 adversarial ANSSI x509-parser + PKI bridge single-defect mutants against WP + KAT."
    )
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--mlw-dir", type=pathlib.Path, default=None, help="Canonical proved .mlw directory")
    parser.add_argument("--p384-c-dir", type=pathlib.Path, default=None, help="Path to p384-case-study/c")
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
        anchor_status = check_anchors(c_dir, require_all=True)
        for mid, st in anchor_status.items():
            print(f"[mutants-anchor] {mid}: {st}")
        return 0

    explicit_map: dict[str, pathlib.Path | None] = {
        "p384": args.p384_c_dir,
        "sha3": args.sha3_c_dir,
    }
    sibling_dirs: dict[str, pathlib.Path] = {}
    for key, sib_name, headers, sources in SIBLING_SPECS:
        sibling_dirs[key] = find_sibling_c_dir(case_dir, explicit_map[key], sib_name, (*headers, *sources))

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

    with tempfile.TemporaryDirectory(prefix="anssi_x509_mut_share_") as share_tmp:
        wp_share = pathlib.Path(share_tmp) / "wp"
        overlaid = prepare_wp_share(fc_bin, mlw_dir, wp_share)

        # Unmutated baseline WP check per unique (target_file, target_function)
        seen_targets: list[tuple[str, str]] = []
        for spec in MUTANTS:
            pair = (spec.target_file, spec.target_function)
            if pair not in seen_targets:
                seen_targets.append(pair)

        baseline_checks: list[dict[str, Any]] = []
        for tf, fn in seen_targets:
            bres = run_baseline_wp_check(tf, fn, c_dir, sibling_dirs, fc_bin, wp_share)
            baseline_checks.append(bres)
            print(
                f"[mutants-baseline] {tf}:{fn}: passed={bres['passed']} "
                f"(non_valid={bres['wp_non_valid_count']}/{bres['wp_goals_total']}) "
                f"[{bres['elapsed_seconds']}s]"
            )

        results: list[dict[str, Any]] = []
        for spec in MUTANTS:
            res = run_mutant(spec, c_dir, sibling_dirs, fc_bin, wp_share)
            results.append(res)
            print(
                f"[mutants] {spec.mutant_id} ({spec.target_file}:{spec.target_function}): "
                f"wp_rejected={res['wp_rejected']} "
                f"(non_rte={res['wp_failed_non_rte_count']}, ensures={res['wp_failed_ensures_count']}, "
                f"assert={res['wp_failed_assert_count']}, non_valid={res['wp_non_valid_count']}/{res['wp_goals_total']}), "
                f"kat_rejected={res['kat_rejected']} (compiled={res['kat_compiled']}, rc={res['kat_exit_code']}) "
                f"[{res['elapsed_seconds']}s]"
            )

    baseline_all_passed = all(b["passed"] for b in baseline_checks)
    wp_rejected_count = sum(1 for r in results if r["wp_rejected"])
    wp_non_rte_rejected_count = sum(1 for r in results if r["wp_non_rte_rejected"])
    kat_rejected_count = sum(1 for r in results if r["kat_rejected"])
    all_passed = (
        baseline_all_passed
        and wp_rejected_count == len(MUTANTS)
        and wp_non_rte_rejected_count == len(MUTANTS)
        and kat_rejected_count == len(MUTANTS)
    )

    report = {
        "tool": fc_bin,
        "wp_prover": WP_MUTANT_PROVERS,
        "wp_timeout": int(WP_MUTANT_TIMEOUT),
        "canonical_mlw_overlaid": overlaid,
        "status": "passed" if all_passed else "failed",
        "baseline_all_passed": baseline_all_passed,
        "baseline_checks": baseline_checks,
        "mutants_total": len(MUTANTS),
        "wp_rejected_count": wp_rejected_count,
        "wp_non_rte_rejected_count": wp_non_rte_rejected_count,
        "kat_rejected_count": kat_rejected_count,
        "elapsed_seconds": round(time.monotonic() - t_start, 3),
        "mutants": results,
    }
    out_path.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(
        f"[mutants] Summary: baseline_passed={baseline_all_passed} "
        f"({sum(1 for b in baseline_checks if b['passed'])}/{len(baseline_checks)}), "
        f"WP non-RTE rejected {wp_non_rte_rejected_count}/{len(MUTANTS)}, "
        f"KAT rejected {kat_rejected_count}/{len(MUTANTS)}."
    )
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
