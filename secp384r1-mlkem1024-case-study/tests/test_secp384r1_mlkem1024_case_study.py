"""Host verification, 4-way sync, Rocq/ACSL/C99 hygiene, and report-audit tests for secp384r1-mlkem1024-case-study."""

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
def test_provenance_manifest_and_linked_siblings() -> None:
    prov = check_spec_sync.verify_provenance_manifest(CASE_DIR)
    assert prov["foundation_commit"] == "470fd9bf109e5d6efe4d721bc1da618d67642bc9"
    assert prov["galois_commit"] == "8b74f5fc2b77fc7bbb587ba2217990b1963e9d6c"
    assert prov["galois_files_verified"] == 5
    assert prov["galois_mlkem1024_params_verified"] == {
        "n": 256,
        "q": 3329,
        "zeta": 17,
        "k": 4,
        "eta_1": 2,
        "eta_2": 2,
        "d_u": 11,
        "d_v": 5,
    }
    assert prov["acvp_commit"] == "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
    assert prov["acvp_raw_source_files_pinned"] == 12
    assert prov["linked_sibling_files_verified"] == 37


@pytest.mark.unit
def test_python_evaluator_p384_hybrid_tls13() -> None:
    prov = check_spec_sync.verify_provenance_manifest(CASE_DIR)
    ev = check_spec_sync.eval_all_vectors(prov["_manifest"], prov["_acvp_p384"])
    assert ev["p384_valid_cdh_passed"] == 5
    assert ev["p384_invalid_points_rejected"] == 4
    assert ev["p384_scalar_boundaries_rejected"] is True
    assert ev["hybrid_rfc10024_golden_passed"] is True
    assert ev["hybrid_tampered_ct_implicit_reject_passed"] is True
    assert ev["tls13_rfc8446_golden_passed"] is True
    assert ev["acvp_tls13_sha384_vectors_passed"] == 2


@pytest.mark.unit
def test_four_way_spec_sync() -> None:
    prov = check_spec_sync.verify_provenance_manifest(CASE_DIR)
    sync = check_spec_sync.audit_four_way_sync(CASE_DIR, prov["_manifest"], prov["_acvp_p384"])
    assert sync["status"] == "passed"
    assert sync["c_macros_matched"] == {
        "SECP384R1_MLKEM1024_GROUP_ID": 0x11ED,
        "TLS13_CIPHER_SUITE_ID": 0x1302,
        "P384_COORD_BYTES": 48,
        "P384_SCALAR_BYTES": 48,
        "P384_UNCOMPRESSED_TAG": 4,
        "P384_UNCOMPRESSED_BYTES": 97,
        "P384_ECDH_SS_BYTES": 48,
        "HYBRID_CLIENT_SHARE_BYTES": 1665,
        "HYBRID_SERVER_SHARE_BYTES": 1665,
        "HYBRID_SS_BYTES": 80,
        "TLS13_SHA384_HASH_LEN": 48,
        "TLS13_AES256_GCM_KEY_LEN": 32,
        "TLS13_AES256_GCM_IV_LEN": 12,
        "TLS13_LABEL_PREFIX_LEN": 6,
        "TLS13_MAX_LABEL_LEN": 249,
        "TLS13_MAX_CONTEXT_LEN": 255,
        "TLS13_HKDF_LABEL_MAX_BYTES": 520,
    }
    assert len(sync["rocq_scalars_matched"]) == 18
    assert sync["p384_p_be_matched"] == 48
    assert sync["p384_n_be_matched"] == 48
    assert sync["tls13_label_prefix_matched"] == 6
    assert sync["tls13_empty_sha384_matched"] == 48
    assert sync["tls13_labels_matched"] == [
        "derived",
        "c hs traffic",
        "s hs traffic",
        "c ap traffic",
        "s ap traffic",
        "key",
        "iv",
    ]
    assert sync["c_kat_harness_synced"] is True
    assert sync["c_kat_arrays_verified"] == 78


@pytest.mark.unit
def test_rocq_source_hygiene() -> None:
    rocq_dir = CASE_DIR / "rocq"
    v_files = sorted(rocq_dir.glob("*.v"))
    assert len(v_files) == 5

    dune_text = (rocq_dir / "dune").read_text(encoding="utf-8")
    assert "-w +deprecated,-deprecated-transitive-library-file" in dune_text
    assert "(theories Stdlib Flocq compcert P384Verified Sha3KdfVerified Mlkem1024Verified)" in dune_text

    audit_text = (rocq_dir / "Audit.v").read_text(encoding="utf-8")
    audited_theorems = re.findall(r"^\s*Print Assumptions\s+\S+\.", audit_text, re.MULTILINE)
    assert len(audited_theorems) >= 30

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
        "scripts/*.sh",
        "scripts/*.py",
        "tests/*.py",
        "reference/PROVENANCE_MANIFEST.json",
        "reference/acvp_kas_ecc_p384.json",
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
    assert checked >= 24


@pytest.mark.unit
def test_markdown_relative_links() -> None:
    md_files = [CASE_DIR / "README.md"]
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
        "p384_ecdh_spec.h",
        "secp384r1_mlkem1024_spec.h",
        "tls13_hkdf_sha384_spec.h",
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
        "-wp-cache none",
    ):
        assert token in script, f"Missing WP hardening token {token!r} in run_wp_replay.sh"


@pytest.mark.unit
def test_offline_reports_and_cross_replay_verdicts() -> None:
    spec_sync = json.loads((REPORTS_DIR / "spec_sync_report.json").read_text(encoding="utf-8"))
    assert spec_sync["status"] == "passed"
    assert spec_sync["provenance_manifest"]["galois_files_verified"] == 5
    assert spec_sync["provenance_manifest"]["acvp_raw_source_files_pinned"] == 12
    assert spec_sync["provenance_manifest"]["linked_sibling_files_verified"] == 37
    assert spec_sync["python_evaluator"]["p384_valid_cdh_passed"] == 5
    assert spec_sync["python_evaluator"]["p384_invalid_points_rejected"] == 4
    assert spec_sync["python_evaluator"]["hybrid_rfc10024_golden_passed"] is True
    assert spec_sync["python_evaluator"]["hybrid_tampered_ct_implicit_reject_passed"] is True
    assert spec_sync["python_evaluator"]["tls13_rfc8446_golden_passed"] is True
    assert spec_sync["python_evaluator"]["acvp_tls13_sha384_vectors_passed"] == 2
    assert spec_sync["four_way_sync"]["status"] == "passed"
    assert spec_sync["four_way_sync"]["c_kat_harness_synced"] is True
    assert spec_sync["four_way_sync"]["c_kat_arrays_verified"] == 78

    rocq = json.loads((REPORTS_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert rocq["status"] == "passed"
    assert rocq["admitted_count"] == 0
    assert rocq["custom_axiom_count"] == 0
    assert rocq["all_closed_under_global_context"] is True
    assert rocq["negative_witness_count"] >= 8
    assert rocq["theorems_audited"] >= 30

    wp = json.loads((REPORTS_DIR / "wp_replay_report.json").read_text(encoding="utf-8"))
    assert wp["status"] == "passed"
    assert wp["canonical_mlw_overlaid"] == 12
    assert wp["translation_units_total"] == 3
    assert wp["translation_units_passed"] == 3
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
    assert wp_up["translation_units_total"] == 3
    assert wp_up["translation_units_passed"] == 3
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

    master = json.loads((REPORTS_DIR / "secp384r1_mlkem1024_case_study_report.json").read_text(encoding="utf-8"))
    assert master["status"] == "passed"
    for pillar in ("spec_sync", "rocq", "wp_replay", "mutants", "compcert_cert"):
        assert master["pillars"][pillar]["status"] == "passed"

    sums = check_spec_sync.verify_sha256sums(CASE_DIR)
    assert sums["status"] == "passed"
    assert sums["verified_files"] >= 42
