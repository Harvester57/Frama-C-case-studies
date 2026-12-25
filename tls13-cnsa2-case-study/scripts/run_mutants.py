#!/usr/bin/env python3
"""Adversarial 15-mutant fail-closed rejection suite for tls13-cnsa2-case-study.

First runs an unmutated WP baseline check per unique (target_file, target_function)
using the exact same -wp-prover (alt-ergo,cvc5) and -wp-timeout to ensure slow
valid proofs can never masquerade as mutant rejections. Then applies 15 isolated
single-defect mutations to temporary copies of the TLS 1.3 CNSA 2.0 ISO C99
sources (never modifying the source tree) and asserts that:
  1. Frama-C WP + RTE (with all 12 canonical proved .mlw theories overlaid,
     all 6 sibling -I include paths, alt-ergo,cvc5 only, and -wp-cache none)
     parses cleanly and rejects the mutated function's semantic contract
     obligation (wp_goals_total > 0 and wp_non_valid_count > 0).
  2. The 26-TU production TLS 1.3 CNSA 2.0 KAT harness (linked with all 6
     verified read-only sibling C libraries) compiles cleanly and rejects the
     mutated binary at runtime (exit_code != 0 and "KAT FAILURE:" in stderr).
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
        mutant_id="mut_downgrade_skip_tls12",
        description="Skips RFC 8446 Section 4.1.3 TLS 1.2 DOWNGRD\\x01 sentinel check in tls13_check_server_random",
        target_file="tls13_wire.c",
        target_function="tls13_check_server_random",
        old_snippet=(
            "  if (aes256_ct_memeq(server_random + 24, k_downgrade_tls12,\n"
            "                      TLS13_DOWNGRADE_SENTINEL_LEN) == 1) {\n"
            "    return TLS13_ERR_DOWNGRADE;\n"
            "  }"
        ),
        new_snippet=("  (void)k_downgrade_tls12;\n  if (0) {\n    return TLS13_ERR_DOWNGRADE;\n  }"),
    ),
    MutantSpec(
        mutant_id="mut_cv_context_prefix",
        description="Uses server CV context for both server and client in tls13_build_cv_input",
        target_file="tls13_wire.c",
        target_function="tls13_build_cv_input",
        old_snippet="  ctx = (is_server != 0U) ? k_server_ctx : k_client_ctx;",
        new_snippet="  (void)k_client_ctx;\n  ctx = k_server_ctx;",
    ),
    MutantSpec(
        mutant_id="mut_cv_sig_alg_skip",
        description="Skips ML-DSA-87 0x0906 SignatureScheme check in tls13_decode_certificate_verify",
        target_file="tls13_wire.c",
        target_function="tls13_decode_certificate_verify",
        old_snippet=(
            "  if (tls13_load_be16(msg + 4) != (uint16_t)TLS13_SIG_ALG_MLDSA87) {\n"
            "    return TLS13_ERR_UNSUPPORTED_SIGALG;\n"
            "  }"
        ),
        new_snippet=("  if (0) {\n    return TLS13_ERR_UNSUPPORTED_SIGALG;\n  }"),
    ),
    MutantSpec(
        mutant_id="mut_skip_state_cv_guard",
        description="Allows Finished in TLS13_ST_C_WAIT_CV in tls13_client_hs_msg_allowed",
        target_file="tls13_client.c",
        target_function="tls13_client_hs_msg_allowed",
        old_snippet=(
            "  if (st == TLS13_ST_C_WAIT_CV) {\n    return (msg_type == TLS13_HS_CERTIFICATE_VERIFY) ? 1 : 0;\n  }"
        ),
        new_snippet=(
            "  if (st == TLS13_ST_C_WAIT_CV) {\n"
            "    return (msg_type == TLS13_HS_CERTIFICATE_VERIFY ||\n"
            "            msg_type == TLS13_HS_FINISHED) ? 1 : 0;\n"
            "  }"
        ),
    ),
    MutantSpec(
        mutant_id="mut_finished_skip_ct_memeq",
        description="Skips constant-time Finished verify_data comparison in tls13_client_verify_finished_mac",
        target_file="tls13_client.c",
        target_function="tls13_client_verify_finished_mac",
        old_snippet=(
            "  if (aes256_ct_memeq(received, expected, TLS13_FINISHED_LEN) != 1) {\n"
            "    return TLS13_ERR_BAD_FINISHED;\n"
            "  }"
        ),
        new_snippet=("  if (0) {\n    return TLS13_ERR_BAD_FINISHED;\n  }"),
    ),
    MutantSpec(
        mutant_id="mut_abort_skip_zeroize",
        description="Skips secret scrubbing in tls13_conn_abort",
        target_file="tls13_state.c",
        target_function="tls13_conn_abort",
        old_snippet=(
            "  c->last_alert = alert_desc;\n  c->pending_key_update_tx = 0U;\n  tls13_conn_zeroize_all_secrets(c);"
        ),
        new_snippet=(
            "  c->last_alert = alert_desc;\n"
            "  c->pending_key_update_tx = 0U;\n"
            "  /* mutated: skipped tls13_conn_zeroize_all_secrets(c); */"
        ),
    ),
    MutantSpec(
        mutant_id="mut_connected_skip_hs_scrub",
        description="Skips handshake key scrubbing on transition to CONNECTED in client_finalize_connected",
        target_file="tls13_client.c",
        target_function="client_finalize_connected",
        old_snippet=("static void client_finalize_connected(tls13_conn_t *c) {\n  tls13_conn_zeroize_hs_keys(c);"),
        new_snippet=(
            "static void client_finalize_connected(tls13_conn_t *c) {\n"
            "  /* mutated: skipped tls13_conn_zeroize_hs_keys(c); */"
        ),
    ),
    MutantSpec(
        mutant_id="mut_key_update_skip_seq_reset",
        description="Skips resetting app_tx_aead.seq to 0 in tls13_key_update_tx",
        target_file="tls13_state.c",
        target_function="tls13_key_update_tx",
        old_snippet=("  c->app_tx_aead.seq = 0ULL;\n  c->key_updates_tx = (uint8_t)(c->key_updates_tx + 1U);"),
        new_snippet=(
            "  /* mutated: skipped c->app_tx_aead.seq = 0ULL; */\n"
            "  c->key_updates_tx = (uint8_t)(c->key_updates_tx + 1U);"
        ),
    ),
    MutantSpec(
        mutant_id="mut_key_update_allow_flag_2",
        description="Accepts invalid KeyUpdate request_update == 2 in tls13_decode_key_update",
        target_file="tls13_wire.c",
        target_function="tls13_decode_key_update",
        old_snippet=(
            "  if (msg[4] != TLS13_KEY_UPDATE_NOT_REQUESTED &&\n"
            "      msg[4] != TLS13_KEY_UPDATE_REQUESTED) {\n"
            "    *request_update_out = 0U;\n"
            "    return TLS13_ERR_DECODE;\n"
            "  }"
        ),
        new_snippet=(
            "  if (msg[4] != TLS13_KEY_UPDATE_NOT_REQUESTED &&\n"
            "      msg[4] != TLS13_KEY_UPDATE_REQUESTED &&\n"
            "      msg[4] != 2U) {\n"
            "    *request_update_out = 0U;\n"
            "    return TLS13_ERR_DECODE;\n"
            "  }"
        ),
    ),
    MutantSpec(
        mutant_id="mut_app_send_before_connected",
        description="Skips CONNECTED state guard in tls13_app_send",
        target_file="tls13_server.c",
        target_function="tls13_app_send",
        old_snippet=(
            "  *enc_len_out = 0U;\n\n"
            "  if (c->state != TLS13_ST_CONNECTED ||\n"
            "      c->app_keys_active == 0U ||\n"
            "      c->pending_key_update_tx != 0U) {\n"
            "    return TLS13_ERR_STATE;\n"
            "  }\n"
            "  if (pt_len > TLS13_MAX_APP_PAYLOAD_LEN) {"
        ),
        new_snippet=(
            "  *enc_len_out = 0U;\n\n"
            "  if (0) {\n"
            "    return TLS13_ERR_STATE;\n"
            "  }\n"
            "  if (pt_len > TLS13_MAX_APP_PAYLOAD_LEN) {"
        ),
    ),
    MutantSpec(
        mutant_id="mut_peer_pk_pin_bypass",
        description="Bypasses mandatory peer public-key pinning check in client_handle_cert",
        target_file="tls13_client.c",
        target_function="client_handle_cert",
        old_snippet=(
            "  if (c->peer_pk_pinned == 0U ||\n"
            "      aes256_ct_memeq(pk_buf, c->expected_peer_pk, MLDSA_PK_BYTES) != 1) {\n"
            "    client_zero_preserving(c, pk_buf, MLDSA_PK_BYTES);\n"
            "    client_abort(c, TLS13_ALERT_DECRYPT_ERROR);\n"
            "    return TLS13_ERR_PEER_PK_MISMATCH;\n"
            "  }"
        ),
        new_snippet=(
            "  if (0) {\n"
            "    client_zero_preserving(c, pk_buf, MLDSA_PK_BYTES);\n"
            "    client_abort(c, TLS13_ALERT_DECRYPT_ERROR);\n"
            "    return TLS13_ERR_PEER_PK_MISMATCH;\n"
            "  }"
        ),
    ),
    MutantSpec(
        mutant_id="mut_server_mtls_skip_cv_guard",
        description="Allows Finished in TLS13_ST_S_WAIT_CLIENT_CV in tls13_server_hs_msg_allowed",
        target_file="tls13_server.c",
        target_function="tls13_server_hs_msg_allowed",
        old_snippet=(
            "  if (st == TLS13_ST_S_WAIT_CLIENT_CV) {\n"
            "    return (msg_type == TLS13_HS_CERTIFICATE_VERIFY) ? 1 : 0;\n"
            "  }"
        ),
        new_snippet=(
            "  if (st == TLS13_ST_S_WAIT_CLIENT_CV) {\n"
            "    return (msg_type == TLS13_HS_CERTIFICATE_VERIFY ||\n"
            "            msg_type == TLS13_HS_FINISHED) ? 1 : 0;\n"
            "  }"
        ),
    ),
    MutantSpec(
        mutant_id="mut_app_recv_ku_fail_open",
        description="Removes fail-closed server_abort on malformed post-handshake KeyUpdate in server_app_recv_key_update",
        target_file="tls13_server.c",
        target_function="server_app_recv_key_update",
        old_snippet=(
            "  if (rc != TLS13_OK) {\n"
            "    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);\n"
            "    return TLS13_ERR_DECODE;\n"
            "  }"
        ),
        new_snippet=(
            "  if (rc != TLS13_OK) {\n"
            "    /* mutated: skipped server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER); */\n"
            "    return TLS13_ERR_DECODE;\n"
            "  }"
        ),
    ),
    MutantSpec(
        mutant_id="mut_hrr_rejection_bypass",
        description="Skips RFC 8446 Section 4.1.3 HelloRetryRequest magic random rejection in tls13_check_server_random",
        target_file="tls13_wire.c",
        target_function="tls13_check_server_random",
        old_snippet=(
            "  if (aes256_ct_memeq(server_random, k_hrr_random, TLS13_RANDOM_LEN) == 1) {\n"
            "    return TLS13_ERR_HRR_REJECTED;\n"
            "  }"
        ),
        new_snippet=("  (void)k_hrr_random;\n  if (0) {\n    return TLS13_ERR_HRR_REJECTED;\n  }"),
    ),
    MutantSpec(
        mutant_id="mut_connected_skip_ms_scrub",
        description="Skips master_secret scrubbing on transition to CONNECTED in client_finalize_connected",
        target_file="tls13_client.c",
        target_function="client_finalize_connected",
        old_snippet=(
            "  tls13_conn_zeroize_hs_keys(c);\n  aes256_secure_zero(c->master_secret, TLS13_SHA384_HASH_LEN);"
        ),
        new_snippet=(
            "  tls13_conn_zeroize_hs_keys(c);\n"
            "  /* mutated: skipped aes256_secure_zero(c->master_secret, TLS13_SHA384_HASH_LEN); */"
        ),
    ),
)

WP_MUTANT_PROVERS = "alt-ergo,cvc5"
WP_MUTANT_TIMEOUT = "15"

LOCAL_KAT_C_SOURCES: tuple[str, ...] = (
    "tls13_wire.c",
    "tls13_state.c",
    "tls13_client.c",
    "tls13_server.c",
    "tls13_cnsa2_kat_harness.c",
)

SIBLING_SPECS: tuple[tuple[str, str, tuple[str, ...], tuple[str, ...]], ...] = (
    ("p384", "p384-case-study", ("p384_curve_spec.h",), ("p384_field.c", "p384_scalar.c", "p384_curve.c")),
    ("sha3", "sha3-kdf-case-study", ("hmac_hkdf_spec.h",), ("sha3_keccak.c", "sha384_core.c", "hmac_hkdf.c")),
    (
        "mlkem",
        "mlkem1024-case-study",
        ("mlkem1024_kem_spec.h",),
        ("mlkem1024_ntt.c", "mlkem1024_codec.c", "mlkem1024_pke.c", "mlkem1024_kem.c"),
    ),
    (
        "hybrid",
        "secp384r1-mlkem1024-case-study",
        ("tls13_hkdf_sha384_spec.h",),
        ("p384_ecdh.c", "secp384r1_mlkem1024.c", "tls13_hkdf_sha384.c"),
    ),
    (
        "aes",
        "aes256-gcm-case-study",
        ("tls13_record_aead_spec.h",),
        ("aes256_block.c", "ghash_gf128.c", "aes256_gcm.c", "tls13_record_aead.c"),
    ),
    (
        "mldsa",
        "mldsa87-case-study",
        ("mldsa87_sign_spec.h",),
        ("mldsa87_ntt.c", "mldsa87_codec.c", "mldsa87_keygen.c", "mldsa87_sign.c"),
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
    with tempfile.TemporaryDirectory(prefix=f"tls13_cnsa2_base_{target_function}_") as td:
        work = pathlib.Path(td)
        for src in sorted(c_dir.iterdir()):
            if src.is_file() and src.suffix in (".h", ".c"):
                shutil.copy2(src, work / src.name)
        wp_json = work / "wp.json"
        wp_cmd = [
            "timeout",
            "-k",
            "10",
            "240",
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
            target_function,
            "-wp-prover",
            WP_MUTANT_PROVERS,
            "-wp-timeout",
            WP_MUTANT_TIMEOUT,
            "-wp-cache",
            "none",
            "-wp-report-json",
            str(wp_json),
            target_file,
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
    with tempfile.TemporaryDirectory(prefix=f"tls13_cnsa2_{spec.mutant_id}_") as td:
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
            "240",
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
            WP_MUTANT_PROVERS,
            "-wp-timeout",
            WP_MUTANT_TIMEOUT,
            "-wp-cache",
            "none",
            "-wp-report-json",
            str(wp_json),
            spec.target_file,
        ]
        wp_res = subprocess.run(wp_cmd, cwd=str(work), capture_output=True, text=True, check=False)
        total_goals, non_valid = parse_wp_json(wp_json)
        # Require semantic contract rejection (actual WP goals generated & >=1 non-valid), not a syntax/parse error
        wp_rejected = wp_res.returncode == 0 and total_goals > 0 and len(non_valid) > 0

        # Compile and run the 26-TU KAT harness to confirm runtime rejection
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
        "wp_non_valid_goals": non_valid[:5],
        "wp_rejected": wp_rejected,
        "kat_compiled": kat_compiled,
        "kat_exit_code": kat_rc,
        "kat_stderr": kat_stderr,
        "kat_rejected": kat_rejected,
        "elapsed_seconds": elapsed,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run 15 adversarial TLS 1.3 CNSA 2.0 single-defect mutants against WP + KAT."
    )
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--mlw-dir", type=pathlib.Path, default=None, help="Canonical proved .mlw directory")
    parser.add_argument("--p384-c-dir", type=pathlib.Path, default=None, help="Path to p384-case-study/c")
    parser.add_argument("--sha3-c-dir", type=pathlib.Path, default=None, help="Path to sha3-kdf-case-study/c")
    parser.add_argument("--mlkem-c-dir", type=pathlib.Path, default=None, help="Path to mlkem1024-case-study/c")
    parser.add_argument(
        "--hybrid-c-dir", type=pathlib.Path, default=None, help="Path to secp384r1-mlkem1024-case-study/c"
    )
    parser.add_argument("--aes-c-dir", type=pathlib.Path, default=None, help="Path to aes256-gcm-case-study/c")
    parser.add_argument("--mldsa-c-dir", type=pathlib.Path, default=None, help="Path to mldsa87-case-study/c")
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
        "mlkem": args.mlkem_c_dir,
        "hybrid": args.hybrid_c_dir,
        "aes": args.aes_c_dir,
        "mldsa": args.mldsa_c_dir,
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

    with tempfile.TemporaryDirectory(prefix="tls13_cnsa2_mut_share_") as share_tmp:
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
                f"wp_rejected={res['wp_rejected']} (non_valid={res['wp_non_valid_count']}/{res['wp_goals_total']}), "
                f"kat_rejected={res['kat_rejected']} (compiled={res['kat_compiled']}, rc={res['kat_exit_code']}) "
                f"[{res['elapsed_seconds']}s]"
            )

    baseline_all_passed = all(b["passed"] for b in baseline_checks)
    wp_rejected_count = sum(1 for r in results if r["wp_rejected"])
    kat_rejected_count = sum(1 for r in results if r["kat_rejected"])
    all_passed = baseline_all_passed and wp_rejected_count == len(MUTANTS) and kat_rejected_count == len(MUTANTS)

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
        "kat_rejected_count": kat_rejected_count,
        "elapsed_seconds": round(time.monotonic() - t_start, 3),
        "mutants": results,
    }
    out_path.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(
        f"[mutants] Summary: baseline_passed={baseline_all_passed} "
        f"({sum(1 for b in baseline_checks if b['passed'])}/{len(baseline_checks)}), "
        f"WP rejected {wp_rejected_count}/{len(MUTANTS)}, "
        f"KAT rejected {kat_rejected_count}/{len(MUTANTS)}."
    )
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
