#!/usr/bin/env python3
"""Adversarial 13-mutant fail-closed rejection suite for aes256-gcm-case-study.

Applies 13 isolated single-defect mutations to temporary copies of the 4 verified
ISO C99 TUs (never modifying the source tree) and asserts that:
  1. Frama-C WP + RTE (with all 12 canonical proved .mlw theories overlaid)
     rejects the mutated function's contract obligation (non-valid > 0).
  2. The standalone AES-256 / AES-256-GCM / TLS 1.3 0x1302 KAT harness rejects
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
    use_strategy: bool = False
    regex_pattern: str | None = None
    regex_replacement: str | None = None


MUTANTS: tuple[MutantSpec, ...] = (
    MutantSpec(
        mutant_id="mut_aes256_subword_i4",
        description="Drops SubWord on odd AES-256 key-schedule step (i % 8 == 4) in aes256_key_step_odd_ct",
        target_file="aes256_block.c",
        target_function="aes256_key_step_odd_ct",
        old_snippet="  aes256_word_t t = aes256_sub_word_ct(cur_even.c3);",
        new_snippet="  aes256_word_t t = cur_even.c3;",
    ),
    MutantSpec(
        mutant_id="mut_aes256_sbox_ct_affine",
        description="Corrupts affine constant (0x63 -> 0x62) in aes256_sbox_ct",
        target_file="aes256_block.c",
        target_function="aes256_sbox_ct",
        old_snippet="  return (uint8_t)((y ^ r1 ^ r2 ^ r3 ^ r4 ^ 0x63U) & 0xFFU);",
        new_snippet="  return (uint8_t)((y ^ r1 ^ r2 ^ r3 ^ r4 ^ 0x62U) & 0xFFU);",
        use_strategy=True,
    ),
    MutantSpec(
        mutant_id="mut_gf128_r_const",
        description="Corrupts GF(2^128) reduction constant GCM_GF128_R_HI (0xE1.. -> 0xE0..) in gf128_step_v_ct",
        target_file="ghash_gf128.c",
        target_function="gf128_step_v_ct",
        old_snippet="  out.hi = (v.hi >> 1U) ^ (GCM_GF128_R_HI & rm);",
        new_snippet="  out.hi = (v.hi >> 1U) ^ (0xE000000000000000ULL & rm);",
    ),
    MutantSpec(
        mutant_id="mut_gcm_inc32_carry",
        description="Allows inc32 counter wraparound to carry into upper 96-bit IV byte out[11] in gcm_inc32",
        target_file="ghash_gf128.c",
        target_function="gcm_inc32",
        old_snippet="  out[11] = p11;",
        new_snippet="  out[11] = (uint8_t)(p11 + ((ctr == 0xFFFFFFFFU) ? 1U : 0U));",
    ),
    MutantSpec(
        mutant_id="mut_ghash_len_bytes",
        description="Uses byte lengths instead of bit lengths (* 8ULL) in GHASH final length block in ghash_compute",
        target_file="ghash_gf128.c",
        target_function="ghash_compute",
        old_snippet="  len_val.hi = (uint64_t)aad_len * 8ULL;\n  len_val.lo = (uint64_t)ct_len  * 8ULL;",
        new_snippet="  len_val.hi = (uint64_t)aad_len;\n  len_val.lo = (uint64_t)ct_len;",
    ),
    MutantSpec(
        mutant_id="mut_gcm_open_leak_pt",
        description="Omits fail-closed plaintext zeroization on authentication tag mismatch in aes256_gcm_open",
        target_file="aes256_gcm.c",
        target_function="aes256_gcm_open",
        old_snippet="    if (ct_len > 0U) {\n      aes256_secure_zero(pt, (size_t)ct_len);\n    }\n    return -1;",
        new_snippet=(
            "    if (ct_len > 0U) {\n"
            "      /* MUTANT: omitted fail-closed PT zeroization on tag mismatch */\n"
            "    }\n"
            "    return -1;"
        ),
    ),
    MutantSpec(
        mutant_id="mut_gcm_open_skip_tag_check",
        description="Skips authentication tag verification in aes256_gcm_open (accepts forged tags)",
        target_file="aes256_gcm.c",
        target_function="aes256_gcm_open",
        old_snippet="  tag_ok = aes256_ct_memeq(expected_tag, tag, (size_t)GCM_TAG_BYTES);",
        new_snippet="  tag_ok = 1; /* MUTANT: skipped tag verification */",
    ),
    MutantSpec(
        mutant_id="mut_gcm_gctr_passthrough",
        description="Omits AES-256 keystream XOR (plaintext passthrough) in aes256_gcm_gctr",
        target_file="aes256_gcm.c",
        target_function="aes256_gcm_gctr",
        old_snippet="      out[offset + i] = (uint8_t)(in[offset + i] ^ ks_bytes[i]);",
        new_snippet="      out[offset + i] = in[offset + i]; /* MUTANT: plaintext passthrough */",
    ),
    MutantSpec(
        mutant_id="mut_gcm_derive_j0_skip_ghash",
        description="Skips ghash_compute for non-96-bit IVs in aes256_gcm_derive_j0",
        target_file="aes256_gcm.c",
        target_function="aes256_gcm_derive_j0",
        old_snippet="  ghash_compute(h, iv, 0U, iv, iv_len, j0);",
        new_snippet="  aes256_secure_zero(j0, (size_t)AES256_BLOCK_BYTES); /* MUTANT: skipped GHASH for non-96-bit IV */",
    ),
    MutantSpec(
        mutant_id="mut_tls13_nonce_offset",
        description="XORs sequence number into iv[0..7] instead of iv[4..11] in tls13_build_record_nonce",
        target_file="tls13_record_aead.c",
        target_function="tls13_build_record_nonce",
        old_snippet=(
            "  nonce[0]  = iv[0];\n"
            "  nonce[1]  = iv[1];\n"
            "  nonce[2]  = iv[2];\n"
            "  nonce[3]  = iv[3];\n"
            "  nonce[4]  = (uint8_t)(iv[4]  ^ (uint8_t)((seq >> 56U) & 0xFFULL));\n"
            "  nonce[5]  = (uint8_t)(iv[5]  ^ (uint8_t)((seq >> 48U) & 0xFFULL));\n"
            "  nonce[6]  = (uint8_t)(iv[6]  ^ (uint8_t)((seq >> 40U) & 0xFFULL));\n"
            "  nonce[7]  = (uint8_t)(iv[7]  ^ (uint8_t)((seq >> 32U) & 0xFFULL));\n"
            "  nonce[8]  = (uint8_t)(iv[8]  ^ (uint8_t)((seq >> 24U) & 0xFFULL));\n"
            "  nonce[9]  = (uint8_t)(iv[9]  ^ (uint8_t)((seq >> 16U) & 0xFFULL));\n"
            "  nonce[10] = (uint8_t)(iv[10] ^ (uint8_t)((seq >>  8U) & 0xFFULL));\n"
            "  nonce[11] = (uint8_t)(iv[11] ^ (uint8_t)( seq         & 0xFFULL));"
        ),
        new_snippet=(
            "  nonce[0]  = (uint8_t)(iv[0]  ^ (uint8_t)((seq >> 56U) & 0xFFULL));\n"
            "  nonce[1]  = (uint8_t)(iv[1]  ^ (uint8_t)((seq >> 48U) & 0xFFULL));\n"
            "  nonce[2]  = (uint8_t)(iv[2]  ^ (uint8_t)((seq >> 40U) & 0xFFULL));\n"
            "  nonce[3]  = (uint8_t)(iv[3]  ^ (uint8_t)((seq >> 32U) & 0xFFULL));\n"
            "  nonce[4]  = (uint8_t)(iv[4]  ^ (uint8_t)((seq >> 24U) & 0xFFULL));\n"
            "  nonce[5]  = (uint8_t)(iv[5]  ^ (uint8_t)((seq >> 16U) & 0xFFULL));\n"
            "  nonce[6]  = (uint8_t)(iv[6]  ^ (uint8_t)((seq >>  8U) & 0xFFULL));\n"
            "  nonce[7]  = (uint8_t)(iv[7]  ^ (uint8_t)( seq         & 0xFFULL));\n"
            "  nonce[8]  = iv[8];\n"
            "  nonce[9]  = iv[9];\n"
            "  nonce[10] = iv[10];\n"
            "  nonce[11] = iv[11];"
        ),
    ),
    MutantSpec(
        mutant_id="mut_tls13_aad_version",
        description="Corrupts legacy TLS 1.3 record version (0x03, 0x03 -> 0x03, 0x04) in tls13_build_record_aad",
        target_file="tls13_record_aead.c",
        target_function="tls13_build_record_aad",
        old_snippet="  aad[1] = TLS13_LEGACY_VER_HI;\n  aad[2] = TLS13_LEGACY_VER_LO;",
        new_snippet="  aad[1] = TLS13_LEGACY_VER_HI;\n  aad[2] = 0x04U;",
    ),
    MutantSpec(
        mutant_id="mut_tls13_unprotect_skip_aad_check",
        description="Skips 5-byte TLSCiphertext AAD verification in tls13_record_unprotect",
        target_file="tls13_record_aead.c",
        target_function="tls13_record_unprotect",
        old_snippet="  if (aes256_ct_memeq(aad, expected_aad, (size_t)TLS13_RECORD_AAD_BYTES) != 1) {",
        new_snippet="  if (0) { /* MUTANT: skipped TLS 1.3 AAD verification */",
    ),
    MutantSpec(
        mutant_id="mut_tls13_unprotect_skip_gcm_auth",
        description="Skips AES-256-GCM authentication and decryption in tls13_record_unprotect",
        target_file="tls13_record_aead.c",
        target_function="tls13_record_unprotect",
        old_snippet="  rc = tls13_open_record_core(ctx->key, ctx->iv, ctx->seq, aad, enc_in, inner_len, inner);",
        new_snippet=(
            "  { uint32_t m_i; for (m_i = 0U; m_i < inner_len; m_i++) { inner[m_i] = enc_in[m_i]; } rc = 0; }"
            " /* MUTANT: skipped GCM auth/decryption */"
        ),
    ),
)

KAT_C_SOURCES: tuple[str, ...] = (
    "aes256_block.c",
    "ghash_gf128.c",
    "aes256_gcm.c",
    "tls13_record_aead.c",
    "aes256_gcm_kat_harness.c",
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
    with tempfile.TemporaryDirectory(prefix=f"aes256gcm_{spec.mutant_id}_") as td:
        work = pathlib.Path(td)
        for src in sorted(c_dir.iterdir()):
            if src.is_file() and src.suffix in (".h", ".c"):
                shutil.copy2(src, work / src.name)

        src_path = work / spec.target_file
        original = src_path.read_text(encoding="utf-8")
        mutated = apply_mutation_text(original, spec)
        src_path.write_text(mutated, encoding="utf-8")

        wp_json = work / "wp.json"
        if spec.use_strategy:
            # Mandatory 2-stage strategy handling: never mix tip + SMT in one invocation
            sess_dir = work / "sess"
            sess_dir.mkdir()
            stage1_cmd = [
                "timeout",
                "-k",
                "10",
                "90",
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
                "-wp-script",
                "update",
                "-wp-fct",
                spec.target_function,
                "-wp-prover",
                "tip",
                "-wp-cache",
                "none",
                "-wp-report-json",
                str(wp_json),
                spec.target_file,
            ]
            wp_res = subprocess.run(stage1_cmd, cwd=str(work), capture_output=True, text=True, check=False)
            total_goals, non_valid = parse_wp_json(wp_json)
            if len(non_valid) == 0 and wp_res.returncode == 0:
                stage2_cmd = [
                    "timeout",
                    "-k",
                    "10",
                    "90",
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
                    "-wp-script",
                    "batch",
                    "-wp-fct",
                    spec.target_function,
                    "-wp-prover",
                    "script,alt-ergo,z3,cvc5",
                    "-wp-timeout",
                    "5",
                    "-wp-cache",
                    "none",
                    "-wp-report-json",
                    str(wp_json),
                    spec.target_file,
                ]
                wp_res = subprocess.run(stage2_cmd, cwd=str(work), capture_output=True, text=True, check=False)
                total_goals, non_valid = parse_wp_json(wp_json)
        else:
            wp_cmd = [
                "timeout",
                "-k",
                "10",
                "300",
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
                "4",
                "-wp-cache",
                "none",
                "-wp-report-json",
                str(wp_json),
                spec.target_file,
            ]
            wp_res = subprocess.run(wp_cmd, cwd=str(work), capture_output=True, text=True, check=False)
            total_goals, non_valid = parse_wp_json(wp_json)

        wp_rejected = len(non_valid) > 0 or wp_res.returncode != 0

        # Also verify the standalone AES-256-GCM / TLS 1.3 KAT harness fails closed on the mutant
        kat_bin = work / "kat_mut"
        cc_cmd = [
            "gcc",
            "-std=c99",
            "-O2",
            *KAT_C_SOURCES,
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
        description="Run 13 adversarial AES-256 / AES-256-GCM / TLS 1.3 single-defect mutants against WP + KAT."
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
            case_dir.parent.parent / "Frama-C-Verification" / "wp-why3-proofcheck" / "mlw_sync" / "canonical_mlw",
        ):
            if cand.is_dir():
                mlw_dir = cand
                break

    fc_bin = find_framac_bin()
    t_start = time.monotonic()

    with tempfile.TemporaryDirectory(prefix="aes256gcm_mut_share_") as share_tmp:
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
