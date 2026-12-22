"""Host verification, sync, hygiene, and report-audit tests for ccsds-rs255-case-study."""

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
    """Load a script of this case study under an isolated module name."""
    spec = importlib.util.spec_from_file_location(
        f"{CASE_DIR.name.replace('-', '_')}_{name}", SCRIPTS_DIR / f"{name}.py"
    )
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


check_spec_sync = _load_script("check_spec_sync")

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


@pytest.mark.unit
def test_manifest_and_differential_oracle_parity() -> None:
    info = check_spec_sync.verify_manifest_and_vectors(CASE_DIR)
    assert info["manifest_version"] == "1.0"
    assert info["libfec_commit"] == "7c6706fb969c3f8fe6ec7778b2472762e0d88acc"
    assert info["cfe_commit"] == "d69c5adb21b55c78f8e307f5b62dfff61ed4d877"
    assert info["differential_cases_tested"] >= 100
    assert info["differential_mismatches"] == 0
    assert info["vectors_passed"] == 24


@pytest.mark.unit
def test_four_way_ccsds_c_acsl_rocq_sync() -> None:
    types_info = check_spec_sync.verify_types_header_sync(CASE_DIR)
    assert types_info["macros_verified"] >= 25
    sync = check_spec_sync.audit_four_way_sync(CASE_DIR)
    assert sync["tal_entries_matched"] == 8
    assert sync["tal1_entries_matched"] == 8
    assert sync["gen_poly_entries_matched"] == 33
    assert sync["gen_leaves_entries_matched"] == 17
    assert sync["certc_tables_verified"] is True


@pytest.mark.unit
def test_python_ccsds_algebraic_evaluator() -> None:
    alg = check_spec_sync.verify_algebraic_properties()
    assert alg["gf_mul_pairs_checked"] == 256 * 256
    assert alg["gf_inv_checked"] == 256
    assert alg["trace_orthogonality_pairs_checked"] == 64
    assert alg["dual_basis_bijection_checked"] == 256
    assert alg["gen_poly_roots_checked"] == 32
    assert alg["gen_poly_palindromic"] is True
    assert alg["crc16_check_value"] == "0x29B1"
    assert alg["prng_first8_hex"] == "FF480EC09A0D70BC"
    assert alg["prng_period"] == 255


@pytest.mark.unit
def test_rocq_source_hygiene() -> None:
    rocq_dir = CASE_DIR / "rocq"
    v_files = sorted(rocq_dir.glob("*.v"))
    assert len(v_files) == 6

    for ext in (".lia.cache", ".nia.cache", ".nra.cache"):
        assert list(CASE_DIR.rglob(f"*{ext}")) == []

    forbidden = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures|Variable|Variables|Hypothesis|Hypotheses)\b"
    )
    for vf in v_files:
        raw = vf.read_bytes()
        assert b"\r\n" not in raw, f"CRLF detected in {vf.name}"
        stripped = strip_rocq_comments(raw.decode("utf-8"))
        m = forbidden.search(stripped)
        assert m is None, f"Forbidden Rocq declaration '{m.group(1)}' in {vf.name}"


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
        "reference/CCSDS_131_133_MANIFEST.json",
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
    assert checked >= 25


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


def extract_acsl_code(src: str) -> str:
    """Return all ACSL annotation text with internal // comments stripped."""
    parts: list[str] = []
    for m in re.finditer(r"/\*@(.*?)\*/", src, flags=re.DOTALL):
        body = re.sub(r"//[^\n]*", "", m.group(1))
        parts.append(body)
    for m in re.finditer(r"//@([^\n]*)", src):
        parts.append(m.group(1))
    return "\n".join(parts)


@pytest.mark.unit
def test_acsl_specs_have_no_axioms() -> None:
    spec_files = sorted((CASE_DIR / "c").glob("*_spec.h"))
    assert len(spec_files) == 4
    for sf in spec_files:
        acsl_text = extract_acsl_code(sf.read_text(encoding="utf-8"))
        assert len(acsl_text.strip()) > 0, f"No ACSL annotations found in {sf.name}"
        assert re.search(r"\baxiom\b", acsl_text) is None, f"Forbidden axiom in {sf.name}"
        assert re.search(r"\baxiomatic\b", acsl_text) is None, f"Forbidden axiomatic block in {sf.name}"


@pytest.mark.unit
def test_offline_reports_and_cross_replay_verdicts() -> None:
    rocq = json.loads((REPORTS_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert rocq["status"] == "passed"
    assert rocq["admitted_count"] == 0
    assert rocq["custom_axiom_count"] == 0
    assert rocq["all_closed_under_global_context"] is True
    assert rocq["theorems_audited"] >= 57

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

    wp_up = json.loads((REPORTS_DIR / "wp_upstream_cross_replay_report.json").read_text(encoding="utf-8"))
    assert wp_up["status"] == "passed"
    assert wp_up["canonical_mlw_overlaid"] == 12
    assert wp_up["goals_non_valid_json"] == 0
    assert wp_up["goals_total_json"] == wp["goals_total_json"]
    assert wp_up["goals_valid_json"] == wp["goals_valid_json"]
    assert wp_up["unsound_diagnostic_count"] == 0
    assert wp_up["smoke_tests"]["status"] == "passed"
    assert wp_up["smoke_tests"]["smoke_goals_failed"] == 0

    mut = json.loads((REPORTS_DIR / "mutants_report.json").read_text(encoding="utf-8"))
    assert mut["status"] == "passed"
    assert mut["canonical_mlw_overlaid"] == 12
    assert mut["mutants_total"] >= 12
    assert mut["wp_rejected_count"] == mut["mutants_total"]
    assert mut["kat_rejected_count"] == mut["mutants_total"]

    cc = json.loads((REPORTS_DIR / "compcert_cert_report.json").read_text(encoding="utf-8"))
    assert cc["status"] == "passed"
    assert cc["kat_matrix_total"] == 7
    assert cc["kat_matrix_passed"] == 7
    assert cc["kat_digest_parity"] is True
    assert cc["kat_reference_digest"] is not None
    assert cc["fc_certc_total"] == 3
    assert cc["fc_certc_passed"] == 3
    assert cc["fc_certc_parity"] is True
    for run in cc["fc_certc_runs"]:
        assert (CASE_DIR / run["cert_json"]).is_file()
        assert (CASE_DIR / run["cert_html"]).is_file()

    spec_sync = json.loads((REPORTS_DIR / "spec_sync_report.json").read_text(encoding="utf-8"))
    assert spec_sync["status"] == "passed"
    assert spec_sync["sha256sums_verified"] is not None
    assert spec_sync["sha256sums_verified"]["status"] == "passed"

    master = json.loads((REPORTS_DIR / "ccsds_rs255_case_study_report.json").read_text(encoding="utf-8"))
    assert master["status"] == "passed"

    sums = check_spec_sync.verify_sha256sums(CASE_DIR)
    assert sums["status"] == "passed"
    assert sums["verified_files"] >= 30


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
        "-wp-cache none",
    ):
        assert token in script, f"Missing WP hardening token {token!r} in run_wp_replay.sh"
