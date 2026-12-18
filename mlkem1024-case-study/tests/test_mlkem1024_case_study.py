"""Host verification, 4-way sync, Rocq/ACSL/C99 hygiene, and report-audit tests for mlkem1024-case-study."""

from __future__ import annotations

import importlib.util
import json
import pathlib
import re
import sys
from types import ModuleType

import pytest

CASE_DIR = pathlib.Path(__file__).resolve().parent.parent
SCRIPTS_DIR = CASE_DIR / "scripts"
REPORTS_DIR = CASE_DIR / "reports"


def _load_script(name: str) -> ModuleType:
    """Load a script of this case study under a unique module name."""
    spec = importlib.util.spec_from_file_location(
        f"{CASE_DIR.name.replace('-', '_')}_{name}", SCRIPTS_DIR / f"{name}.py"
    )
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


check_spec_sync = _load_script("check_spec_sync")
run_mutants = _load_script("run_mutants")

EMOJI_RE = re.compile(
    "[\U0001f300-\U0001f9ff\U0001fa00-\U0001faff\U00002600-\U000027bf]",
    flags=re.UNICODE,
)


def strip_rocq_comments(src: str) -> str:
    out: list[str] = []
    i, depth, n = 0, 0, len(src)
    while i < n:
        if i + 1 < n and src[i] == "(" and src[i + 1] == "*":
            depth += 1
            i += 2
        elif i + 1 < n and src[i] == "*" and src[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def strip_c_comments(src: str) -> str:
    no_block = re.sub(r"/\*.*?\*/", "", src, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", "", no_block)


@pytest.mark.unit
def test_acvp_manifest_and_linked_sha3_kdf() -> None:
    acvp = check_spec_sync.verify_acvp_manifest(CASE_DIR)
    assert acvp["upstream_repo"] == "usnistgov/ACVP-Server"
    assert acvp["upstream_commit"] == "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
    assert acvp["parameter_set"] == "ML-KEM-1024"
    assert acvp["source_files_pinned"] == 4
    assert acvp["linked_sha3_kdf_files_verified"] == 4
    assert acvp["vectors_total"] == 20
    assert acvp["breakdown"] == {
        "keyGen": 4,
        "encap": 4,
        "decap_valid": 4,
        "decap_implicit_reject": 4,
        "ek_check_fail": 2,
        "dk_check_fail": 2,
    }
    assert acvp["c_kat_harness_synced"] is True
    assert acvp["c_kat_arrays_verified"] == 60


@pytest.mark.unit
def test_four_way_fips203_acsl_c_rocq_sync() -> None:
    sync = check_spec_sync.audit_four_way_sync(CASE_DIR)
    assert sync["status"] == "passed"
    assert sync["params_matched"] == {
        "Q": 3329,
        "N": 256,
        "K": 4,
        "ETA1": 2,
        "ETA2": 2,
        "DU": 11,
        "DV": 5,
        "ZETA": 17,
    }
    assert sync["sizes_matched"] == {
        "EK_BYTES": 1568,
        "DK_PKE_BYTES": 1536,
        "DK_BYTES": 3168,
        "CT_BYTES": 1568,
        "SS_BYTES": 32,
        "SEED_BYTES": 32,
    }
    assert sync["arith_constants_matched"] == {
        "QINV_UINT16": 62209,
        "QINV_INT16": -3327,
        "BARRETT_V": 20159,
        "BARRETT_SHIFT": 26,
        "MONT_R_MOD_Q": 2285,
        "MONT_R2_MOD_Q": 1353,
        "F_INVNTT_STD": 3303,
        "F_INVNTT_MONT_STD": 512,
        "F_INVNTT_MONT_R2": 1441,
        "COMPRESS_HALF_Q": 1664,
        "COMPRESS_MUL": 2580335,
        "COMPRESS_SHIFT": 33,
    }
    assert sync["zetas_std_matched"] == 128
    assert sync["zetas_mont_matched"] == 128
    assert sync["acsl_zetas_mont_matched"] == 128


@pytest.mark.unit
def test_python_fips203_evaluator_and_exhaustive_bounds() -> None:
    acvp = check_spec_sync.verify_acvp_manifest(CASE_DIR)
    ev = check_spec_sync.eval_fips203_against_manifest(acvp["_manifest"])
    assert ev["keyGen_passed"] == 4
    assert ev["encap_passed"] == 4
    assert ev["decap_valid_passed"] == 4
    assert ev["decap_implicit_reject_passed"] == 4
    assert ev["ek_check_fail_passed"] == 2
    assert ev["dk_check_fail_passed"] == 2
    assert ev["total_vectors_passed"] == 20
    assert ev["roundtrip_and_tamper_verified"] is True
    assert ev["montgomery_ntt_parity_verified"] is True

    bounds = check_spec_sync.verify_exhaustive_arith_bounds()
    assert bounds["compress_mul"] == 2580335
    assert bounds["compress_shift"] == 33
    assert bounds["compress_half_q"] == 1664
    for key in ("d1", "d5", "d11"):
        cd = bounds["compress_decompress"][key]
        assert cd["points_verified"] == 3329
        assert cd["decompress_max_mod_error"] <= cd["decompress_fips203_bound"]
    assert bounds["barrett_points_verified"] == 65536
    assert bounds["barrett_output_range"] == [-1664, 1664]
    assert bounds["zetas_count"] == 128
    assert bounds["zetas_mont_centered_verified"] is True


@pytest.mark.unit
def test_rocq_source_hygiene() -> None:
    rocq_dir = CASE_DIR / "rocq"
    v_files = sorted(rocq_dir.glob("*.v"))
    assert len(v_files) == 6

    dune_text = (rocq_dir / "dune").read_text(encoding="utf-8")
    assert "-w +deprecated,-deprecated-transitive-library-file" in dune_text
    assert "(theories Stdlib Flocq compcert Sha3KdfVerified)" in dune_text

    audit_text = (rocq_dir / "Audit.v").read_text(encoding="utf-8")
    audited_theorems = re.findall(r"^\s*Print Assumptions\s+\S+\.", audit_text, re.MULTILINE)
    assert len(audited_theorems) >= 40

    for ext in (".lia.cache", ".nia.cache", ".nra.cache"):
        assert list(CASE_DIR.rglob(f"*{ext}")) == []

    always_forbidden = re.compile(r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures)\b")
    sec_stmt = re.compile(r"\b(Section|End|Variable|Variables|Hypothesis|Hypotheses)\b")

    for vf in v_files:
        raw = vf.read_bytes()
        assert b"\r\n" not in raw, f"CRLF detected in {vf.name}"
        stripped = strip_rocq_comments(raw.decode("utf-8"))
        m = always_forbidden.search(stripped)
        assert m is None, f"Forbidden Rocq declaration '{m.group(1)}' in {vf.name}"
        sec_depth = 0
        for tok in sec_stmt.finditer(stripped):
            word = tok.group(1)
            if word == "Section":
                sec_depth += 1
            elif word == "End":
                sec_depth -= 1
                assert sec_depth >= 0, f"Unmatched End in {vf.name}"
            else:
                assert sec_depth > 0, f"Top-level axiom-like '{word}' outside Section in {vf.name}"
        assert sec_depth == 0, f"Unclosed Section in {vf.name}"


@pytest.mark.unit
def test_authored_files_lf_and_no_emojis() -> None:
    authored_globs = [
        "README.md",
        "c/*.h",
        "c/*.c",
        "rocq/dune-project",
        "rocq/dune",
        "rocq/*.v",
        "rocq/verify.sh",
        "wp_scripts/README.md",
        "scripts/*.sh",
        "scripts/*.py",
        "tests/*.py",
        "reference/NIST_FIPS203_ACVP_MANIFEST.json",
    ]
    checked = 0
    for pat in authored_globs:
        for p in sorted(CASE_DIR.glob(pat)):
            if not p.is_file():
                continue
            raw = p.read_bytes()
            assert b"\r\n" not in raw, f"CRLF line ending in {p.relative_to(CASE_DIR)}"
            text = raw.decode("utf-8")
            assert EMOJI_RE.search(text) is None, f"Emoji detected in {p.relative_to(CASE_DIR)}"
            checked += 1
    assert checked >= 22


@pytest.mark.unit
def test_markdown_relative_links() -> None:
    md_files = [CASE_DIR / "README.md", CASE_DIR / "wp_scripts" / "README.md"]
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    for md in md_files:
        assert md.is_file(), f"Missing {md}"
        text = md.read_text(encoding="utf-8")
        for target in link_re.findall(text):
            if target.startswith(("http://", "https://", "#", "mailto:")):
                continue
            assert target.startswith(("./", "../")), f"Non-explicit relative link '{target}' in {md.name}"
            path_part = target.split("#", 1)[0]
            resolved = (md.parent / path_part).resolve()
            assert resolved.exists(), f"Broken relative link '{target}' in {md.name} (resolved {resolved})"


@pytest.mark.unit
def test_acsl_specs_no_axioms_and_c_no_uint128() -> None:
    acsl_block_re = re.compile(r"/\*@(.*?)\*/", re.DOTALL)
    spec_headers = (
        "mlkem1024_ntt_spec.h",
        "mlkem1024_codec_spec.h",
        "mlkem1024_pke_spec.h",
        "mlkem1024_kem_spec.h",
    )
    for header in sorted((CASE_DIR / "c").glob("*.h")):
        spec_text = header.read_text(encoding="utf-8")
        blocks = acsl_block_re.findall(spec_text)
        if header.name in spec_headers:
            assert len(blocks) > 0, f"No ACSL annotation blocks found in {header.name}"
        for blk in blocks:
            assert "/*" not in blk, f"Nested C comment inside ACSL block in {header.name}"
            no_line_comments = re.sub(r"//[^\n]*", "", blk)
            assert re.search(r"\baxiom\b", no_line_comments) is None, f"ACSL axiom found in {header.name}"
            assert re.search(r"\baxiomatic\b", no_line_comments) is None, f"ACSL axiomatic block found in {header.name}"

    for c_path in sorted((CASE_DIR / "c").glob("*.[ch]")):
        code_only = strip_c_comments(c_path.read_text(encoding="utf-8"))
        assert "__uint128_t" not in code_only, f"Forbidden __uint128_t in {c_path.name}"
        assert "__int128" not in code_only, f"Forbidden __int128 in {c_path.name}"


@pytest.mark.unit
def test_mutant_anchors_unique() -> None:
    statuses = run_mutants.check_anchors(CASE_DIR / "c", require_all=True)
    assert len(statuses) == 8
    assert all(st == "matched" for st in statuses.values())


@pytest.mark.unit
def test_wp_replay_script_hardening_gates() -> None:
    script = (SCRIPTS_DIR / "run_wp_replay.sh").read_text(encoding="utf-8")
    for token in (
        "WP_UNSOUND_RE",
        "might be unsound",
        "Missing RTE guards",
        "Memory model hypotheses for function",
        "-wp-smoke-tests",
        "Failed smoke-test",
    ):
        assert token in script, f"Missing WP hardening token {token!r} in run_wp_replay.sh"


@pytest.mark.unit
def test_offline_reports_and_cross_replay_verdicts() -> None:
    spec_sync = json.loads((REPORTS_DIR / "spec_sync_report.json").read_text(encoding="utf-8"))
    assert spec_sync["status"] == "passed"
    assert spec_sync["acvp_manifest"]["linked_sha3_kdf_files_verified"] == 4
    assert spec_sync["acvp_manifest"]["vectors_total"] == 20
    assert spec_sync["acvp_manifest"]["c_kat_harness_synced"] is True
    assert spec_sync["acvp_manifest"]["c_kat_arrays_verified"] == 60
    assert spec_sync["python_fips203_evaluator"]["total_vectors_passed"] == 20
    assert spec_sync["four_way_sync"]["status"] == "passed"

    rocq = json.loads((REPORTS_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert rocq["status"] == "passed"
    assert rocq["admitted_count"] == 0
    assert rocq["custom_axiom_count"] == 0
    assert rocq["all_closed_under_global_context"] is True
    assert rocq["negative_witness_count"] >= 8
    assert rocq["theorems_audited"] >= 40

    wp = json.loads((REPORTS_DIR / "wp_replay_report.json").read_text(encoding="utf-8"))
    assert wp["status"] == "passed"
    assert wp["canonical_mlw_overlaid"] == 12
    assert wp["translation_units_total"] == 4
    assert wp["translation_units_passed"] == 4
    assert wp["goals_total_json"] > 0
    assert wp["goals_valid_json"] == wp["goals_total_json"]
    assert wp["goals_non_valid_json"] == 0
    assert wp["log_proved"] == wp["log_total"]
    assert wp["unsound_diagnostic_count"] == 0
    assert wp["unsound_diagnostics"] == []
    assert wp["smoke_tests"]["enabled"] is True
    assert wp["smoke_tests"]["status"] == "passed"
    assert wp["smoke_tests"]["smoke_goals_total"] > 0
    assert wp["smoke_tests"]["smoke_goals_failed"] == 0
    assert wp["smoke_tests"]["smoke_goals_passed"] == wp["smoke_tests"]["smoke_goals_total"]
    assert wp["hardening_audit"]["strict_mode"] is True
    assert wp["hardening_audit"]["diagnostics_clean"] is True
    assert wp["hardening_audit"]["smoke_clean"] is True
    for tu in wp["translation_units"]:
        assert tu["unsound_diagnostic_count"] == 0
        assert tu["smoke_tests"]["enabled"] is True
        assert tu["smoke_tests"]["status"] == "passed"
        assert tu["smoke_tests"]["smoke_goals_failed"] == 0

    wp_up = json.loads((REPORTS_DIR / "wp_upstream_cross_replay_report.json").read_text(encoding="utf-8"))
    assert wp_up["status"] == "passed"
    assert wp_up["canonical_mlw_overlaid"] == 12
    assert wp_up["translation_units_total"] == 4
    assert wp_up["translation_units_passed"] == 4
    assert wp_up["goals_non_valid_json"] == 0
    assert wp_up["goals_total_json"] == wp["goals_total_json"]
    assert wp_up["goals_valid_json"] == wp["goals_valid_json"]
    assert wp_up["log_proved"] == wp["log_proved"]
    assert wp_up["log_total"] == wp["log_total"]
    assert wp_up["unsound_diagnostic_count"] == 0
    assert wp_up["unsound_diagnostics"] == []
    assert wp_up["smoke_tests"]["enabled"] is True
    assert wp_up["smoke_tests"]["status"] == "passed"
    assert wp_up["smoke_tests"]["smoke_goals_total"] == wp["smoke_tests"]["smoke_goals_total"]
    assert wp_up["smoke_tests"]["smoke_goals_passed"] == wp["smoke_tests"]["smoke_goals_passed"]
    assert wp_up["smoke_tests"]["smoke_goals_failed"] == 0
    assert wp_up["hardening_audit"]["strict_mode"] is True
    assert wp_up["hardening_audit"]["diagnostics_clean"] is True
    assert wp_up["hardening_audit"]["smoke_clean"] is True

    mut = json.loads((REPORTS_DIR / "mutants_report.json").read_text(encoding="utf-8"))
    assert mut["status"] == "passed"
    assert mut["canonical_mlw_overlaid"] == 12
    assert mut["mutants_total"] == 8
    assert mut["wp_rejected_count"] == 8
    assert mut["kat_rejected_count"] == 8

    cc = json.loads((REPORTS_DIR / "compcert_cert_report.json").read_text(encoding="utf-8"))
    assert cc["status"] == "passed"
    assert cc["kat_matrix_total"] == 7
    assert cc["kat_matrix_passed"] == 7
    assert cc["kat_digest_parity"] is True
    assert cc["kat_reference_digest"] is not None
    assert len(cc["kat_reference_digest"]) == 64
    assert cc["fc_certc_total"] == 3
    assert cc["fc_certc_passed"] == 3
    assert cc["fc_certc_parity"] is True
    for run in cc["fc_certc_runs"]:
        assert run["status"] == "certified"
        assert run["bridge_status"] == "ok"
        assert (CASE_DIR / run["cert_json"]).is_file()
        assert (CASE_DIR / run["cert_html"]).is_file()
        assert run["functions_checked"] > 0
        assert run["passed"] is True

    master = json.loads((REPORTS_DIR / "mlkem1024_case_study_report.json").read_text(encoding="utf-8"))
    assert master["status"] == "passed"
    for pillar in ("spec_sync", "rocq", "wp_replay", "mutants", "compcert_cert"):
        assert master["pillars"][pillar]["status"] == "passed"

    sums = check_spec_sync.verify_sha256sums(CASE_DIR)
    assert sums["status"] == "passed"
    assert sums["verified_files"] >= 30
