"""Host verification, sync, hygiene, and report-audit tests for aes128-case-study."""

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
    """Load a script of this case study under a name of its own.

    Another case study ships scripts with the same file names. Imported by bare name from `sys.path`,
    whichever is imported first in a test process would be used by both test files.
    """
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
def test_foundation_manifest_and_retained_files() -> None:
    info = check_spec_sync.verify_foundation_manifest(CASE_DIR)
    assert info["commit_sha"] == "502c5b393ad70b2116eefef75a6d201e5c4b0fcb"
    assert info["tag"] == "spark-v1.0"
    assert info["total_snapshot_files"] >= 500
    assert info["retained_files_verified"] >= 13


@pytest.mark.unit
def test_four_way_cryptol_c_acsl_rocq_sync() -> None:
    sync = check_spec_sync.audit_four_way_sync(CASE_DIR)
    assert sync["sbox_entries_matched"] == 256
    assert sync["inv_sbox_entries_matched"] == 256
    assert sync["rcon_entries_matched"] == 10
    assert sync["gfinv_entries_parsed"] == 256


@pytest.mark.unit
def test_python_acsl_fips197_evaluator() -> None:
    sync = check_spec_sync.audit_four_way_sync(CASE_DIR)
    ev = check_spec_sync.eval_acsl_against_kats(
        sync["acsl_sbox"],
        sync["acsl_inv_sbox"],
        sync["acsl_gfinv"],
    )
    assert ev["algebraic_sbox_checked"] == 256
    assert ev["algebraic_inv_sbox_checked"] == 256
    assert ev["key_expansion_rk10_verified"] is True
    assert ev["official_kats_passed"] == 8
    assert ev["prng_roundtrips_passed"] == 64


@pytest.mark.unit
def test_rocq_source_hygiene() -> None:
    rocq_dir = CASE_DIR / "rocq"
    v_files = sorted(rocq_dir.glob("*.v"))
    assert len(v_files) == 5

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
        "reference/FOUNDATION_MANIFEST.json",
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
    assert checked >= 15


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
def test_acsl_spec_has_no_axioms() -> None:
    spec_text = (CASE_DIR / "c" / "aes128_spec.h").read_text(encoding="utf-8")
    assert re.search(r"\baxiom\b", spec_text) is None
    assert re.search(r"\baxiomatic\b", spec_text) is None


@pytest.mark.unit
def test_offline_reports_and_cross_replay_verdicts() -> None:
    rocq = json.loads((REPORTS_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert rocq["status"] == "passed"
    assert rocq["admitted_count"] == 0
    assert rocq["custom_axiom_count"] == 0
    assert rocq["all_closed_under_global_context"] is True
    assert rocq["theorems_audited"] >= 34

    wp = json.loads((REPORTS_DIR / "wp_replay_report.json").read_text(encoding="utf-8"))
    assert wp["status"] == "passed"
    assert wp["canonical_mlw_overlaid"] == 12
    assert wp["goals_total_json"] > 700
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
    assert wp_up["goals_non_valid_json"] == 0
    assert wp_up["goals_total_json"] == wp["goals_total_json"]
    assert wp_up["goals_valid_json"] == wp["goals_valid_json"]
    assert wp_up["unsound_diagnostic_count"] == 0
    assert wp_up["smoke_tests"]["status"] == "passed"
    assert wp_up["smoke_tests"]["smoke_goals_failed"] == 0

    mut = json.loads((REPORTS_DIR / "mutants_report.json").read_text(encoding="utf-8"))
    assert mut["status"] == "passed"
    assert mut["mutants_total"] == 7
    assert mut["wp_rejected_count"] == 7
    assert mut["kat_rejected_count"] == 7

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

    master = json.loads((REPORTS_DIR / "aes128_case_study_report.json").read_text(encoding="utf-8"))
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
    ):
        assert token in script, f"Missing WP hardening token {token!r} in run_wp_replay.sh"
