"""Host verification, 4-way sync, Rocq hygiene, and report-audit tests for ecgdsa-case-study."""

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


@pytest.mark.unit
def test_manifest_and_primality_certificates() -> None:
    info, _parsed = check_spec_sync.verify_manifest(CASE_DIR)
    assert info["manifest_path"] == "reference/TR03111_RFC5639_MANIFEST.json"
    assert info["curve"] == "brainpoolP256r1 (RFC 5639 Section 3.4)"
    assert info["p_mod_4"] == 3
    assert info["sqrt_exp_bits"] == 254
    assert info["kat_count"] == 3
    assert info["montgomery_verified"]["p_m0inv"] == "0xcefd89b9"
    assert info["montgomery_verified"]["n_m0inv"] == "0xcbb40ee9"
    assert info["montgomery_verified"]["bezout_identities_verified"] == 4
    assert info["no_2_torsion_certificate"]["verified"] is True
    assert info["primality_certificates"]["BP256_P"]["verified"] is True
    assert info["primality_certificates"]["BP256_N"]["verified"] is True

    info384, _parsed384 = check_spec_sync.verify_manifest_bp384(CASE_DIR)
    assert info384["manifest_path"] == "reference/TR03111_RFC5639_BP384_MANIFEST.json"
    assert info384["curve"] == "brainpoolP384r1 (RFC 5639 Section 3.6)"
    assert info384["p_mod_4"] == 3
    assert info384["sqrt_exp_bits"] == 382
    assert info384["kat_count"] == 3
    assert info384["montgomery_verified"]["p_m0inv"] == "0xea9ec825"
    assert info384["montgomery_verified"]["n_m0inv"] == "0x5cb5bb93"
    assert info384["montgomery_verified"]["bezout_identities_verified"] == 4
    assert info384["no_2_torsion_certificate"]["verified"] is True
    assert info384["primality_certificates"]["BP384_P"]["verified"] is True
    assert info384["primality_certificates"]["BP384_P"]["ecpp_nodes"] >= 1
    assert info384["primality_certificates"]["BP384_N"]["verified"] is True
    assert info384["primality_certificates"]["BP384_N"]["ecpp_nodes"] >= 1


@pytest.mark.unit
def test_four_way_manifest_acsl_c_rocq_sync() -> None:
    _info, parsed = check_spec_sync.verify_manifest(CASE_DIR)
    sync = check_spec_sync.audit_four_way_sync(CASE_DIR, parsed)
    assert sync["domain_constants_matched"] == [
        "BP256_P",
        "BP256_N",
        "BP256_A",
        "BP256_B",
        "BP256_B3",
        "BP256_GX",
        "BP256_GY",
        "BP256_SQRT_EXP",
    ]
    assert sync["h_no2tor_rocq_synced"] is True
    mont = sync["montgomery_constants_matched"]
    assert mont["p_m0inv"] == "0xcefd89b9"
    assert mont["n_m0inv"] == "0xcbb40ee9"
    assert mont["r2_mod_p_verified"] is True
    assert mont["r2_mod_n_verified"] is True
    assert mont["bezout_witnesses_verified"] == 4
    assert sync["kat1_rocq_synced"] is True
    assert sync["kat1_c_harness_synced"] is True

    _info384, parsed384 = check_spec_sync.verify_manifest_bp384(CASE_DIR)
    sync384 = check_spec_sync.audit_four_way_sync_bp384(CASE_DIR, parsed384)
    assert sync384["domain_constants_matched"] == [
        "BP384_P",
        "BP384_N",
        "BP384_A",
        "BP384_B",
        "BP384_B3",
        "BP384_GX",
        "BP384_GY",
        "BP384_SQRT_EXP",
    ]
    assert sync384["h_no2tor_rocq_synced"] is True
    mont384 = sync384["montgomery_constants_matched"]
    assert mont384["p_m0inv"] == "0xea9ec825"
    assert mont384["n_m0inv"] == "0x5cb5bb93"
    assert mont384["r2_mod_p_verified"] is True
    assert mont384["r2_mod_n_verified"] is True
    assert mont384["bezout_witnesses_verified"] == 4
    assert sync384["kat1_rocq_synced"] is True
    assert sync384["kat1_c_harness_synced"] is True


@pytest.mark.unit
def test_python_acsl_bp256_evaluator() -> None:
    _info, parsed = check_spec_sync.verify_manifest(CASE_DIR)
    ev = check_spec_sync.eval_manifest_and_kats(parsed)
    assert ev["generator_on_curve"] is True
    assert ev["generator_order_n_verified"] is True
    assert ev["rcb_alg1_cases_passed"] >= 16
    assert ev["manifest_kats_passed"] == 3
    assert ev["compressed_tags_covered"] == [2, 3]
    assert ev["digest_ge_n_kat_covered"] is True
    assert ev["negative_verify_vectors_rejected"] >= 10
    assert ev["edge_scalar_ct_shamir_parity_passed"] >= 10
    assert ev["compress_decompress_roundtrips_passed"] >= 12
    assert ev["sign_verify_roundtrips_passed"] >= 12


@pytest.mark.unit
def test_python_acsl_bp384_evaluator() -> None:
    _info384, parsed384 = check_spec_sync.verify_manifest_bp384(CASE_DIR)
    ev384 = check_spec_sync.eval_manifest_and_kats_bp384(parsed384)
    assert ev384["generator_on_curve"] is True
    assert ev384["generator_order_n_verified"] is True
    assert ev384["rcb_alg1_cases_passed"] >= 16
    assert ev384["manifest_kats_passed"] == 3
    assert ev384["compressed_tags_covered"] == [2, 3]
    assert ev384["digest_ge_n_kat_covered"] is True
    assert ev384["negative_verify_vectors_rejected"] >= 10
    assert ev384["edge_scalar_ct_shamir_parity_passed"] >= 10
    assert ev384["compress_decompress_roundtrips_passed"] >= 12
    assert ev384["sign_verify_roundtrips_passed"] >= 12


@pytest.mark.unit
def test_rocq_source_hygiene() -> None:
    rocq_dir = CASE_DIR / "rocq"
    v_files = sorted(rocq_dir.glob("*.v"))
    expected_v_files = {
        "Audit.v",
        "BP256EcgdsaProof.v",
        "BP256Field.v",
        "BP256NegativeWitnesses.v",
        "BP256Prime.v",
        "BP384EcgdsaProof.v",
        "BP384Field.v",
        "BP384NegativeWitnesses.v",
        "BP384Prime.v",
        "EcGroupLaw.v",
        "EcJacobian.v",
    }
    assert {vf.name for vf in v_files} == expected_v_files

    dune_text = (rocq_dir / "dune").read_text(encoding="utf-8")
    assert "-w +deprecated,-deprecated-transitive-library-file" in dune_text
    assert "(theories Stdlib Flocq compcert)" in dune_text

    audit_text = (rocq_dir / "Audit.v").read_text(encoding="utf-8")
    audited_theorems = re.findall(r"^\s*Print Assumptions\s+(\S+)\.", audit_text, re.MULTILINE)
    assert len(audited_theorems) > 101
    for key_thm in (
        "bp256_p_prime",
        "bp256_n_prime",
        "bp256_no_2_torsion",
        "bp256_mont_mul_correct",
        "ecgdsa_sign_verify_sound",
        "ecgdsa_sign_ct_verify_sound",
        "ecpp_prime",
        "bp384_p_prime",
        "bp384_n_prime",
        "bp384_no_2_torsion",
        "bp384_mont_mul_correct",
        "n384_mont_mul_correct",
        "ec_mult_naf_384_sound",
        "ec_twin_mult_384_sound",
        "ec_mult_ct_384_sound",
    ):
        assert key_thm in audited_theorems, f"Missing key dual-curve theorem {key_thm!r} in Audit.v"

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
        "reference/TR03111_RFC5639_MANIFEST.json",
        "reference/TR03111_RFC5639_BP384_MANIFEST.json",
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
    assert checked >= 35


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
def test_acsl_specs_have_no_axioms() -> None:
    acsl_block_re = re.compile(r"/\*@(.*?)\*/", re.DOTALL)
    for header in (
        "bp256_field_spec.h",
        "bp256_curve_spec.h",
        "bp256_ecgdsa_spec.h",
        "bp384_field_spec.h",
        "bp384_curve_spec.h",
        "bp384_ecgdsa_spec.h",
    ):
        spec_text = (CASE_DIR / "c" / header).read_text(encoding="utf-8")
        blocks = acsl_block_re.findall(spec_text)
        assert len(blocks) > 0, f"No ACSL annotation blocks found in {header}"
        for blk in blocks:
            assert "/*" not in blk, f"Nested C comment inside ACSL block in {header}"
            no_line_comments = re.sub(r"//[^\n]*", "", blk)
            assert re.search(r"\baxiom\b", no_line_comments) is None, f"ACSL axiom found in {header}"
            assert re.search(r"\baxiomatic\b", no_line_comments) is None, f"ACSL axiomatic block found in {header}"


@pytest.mark.unit
def test_mutant_anchors_unique() -> None:
    statuses = run_mutants.check_anchors(CASE_DIR / "c", require_all=True)
    assert len(statuses) == 16
    assert all(st == "matched" for st in statuses.values())
    bp256_muts = [m for m in run_mutants.MUTANTS if m.curve == "brainpoolP256r1"]
    bp384_muts = [m for m in run_mutants.MUTANTS if m.curve == "brainpoolP384r1"]
    assert len(bp256_muts) == 8
    assert len(bp384_muts) == 8


@pytest.mark.unit
def test_offline_reports_and_cross_replay_verdicts() -> None:
    spec_sync = json.loads((REPORTS_DIR / "spec_sync_report.json").read_text(encoding="utf-8"))
    assert spec_sync["status"] == "passed"
    assert spec_sync["mode"] == "four_way_sync"
    assert spec_sync["manifest"]["kat_count"] == 3
    assert spec_sync["four_way_sync"]["kat1_c_harness_synced"] is True
    assert spec_sync["bp384_manifest"]["kat_count"] == 3
    assert spec_sync["bp384_four_way_sync"]["kat1_c_harness_synced"] is True
    assert spec_sync["bp384_python_acsl_evaluator"]["manifest_kats_passed"] == 3

    rocq = json.loads((REPORTS_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert rocq["status"] == "passed"
    assert rocq["admitted_count"] == 0
    assert rocq["custom_axiom_count"] == 0
    assert rocq["all_closed_under_global_context"] is True
    audit_text = (CASE_DIR / "rocq" / "Audit.v").read_text(encoding="utf-8")
    expected_audited = re.findall(r"^\s*Print Assumptions\s+(\S+)\.", audit_text, re.MULTILINE)
    assert rocq["theorems_audited"] == len(expected_audited)
    assert rocq["theorems_audited"] > 101
    for key_thm in (
        "bp256_p_prime",
        "bp256_n_prime",
        "ecgdsa_sign_verify_sound",
        "ecpp_prime",
        "bp384_p_prime",
        "bp384_n_prime",
        "bp384_no_2_torsion",
        "ec_mult_ct_384_sound",
    ):
        assert key_thm in rocq["theorems"], f"Missing audited theorem {key_thm!r} in rocq_report.json"

    wp = json.loads((REPORTS_DIR / "wp_replay_report.json").read_text(encoding="utf-8"))
    assert wp["status"] == "passed"
    assert wp["canonical_mlw_overlaid"] == 12
    assert wp["translation_units_total"] == 8
    assert wp["translation_units_passed"] == 8
    expected_tus = [
        "c/bp256_field.c",
        "c/bp256_scalar.c",
        "c/bp256_curve.c",
        "c/bp256_ecgdsa.c",
        "c/bp384_field.c",
        "c/bp384_scalar.c",
        "c/bp384_curve.c",
        "c/bp384_ecgdsa.c",
    ]
    assert [tu["file"] for tu in wp["translation_units"]] == expected_tus
    assert wp["goals_total_json"] > 8000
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
    assert wp_up["translation_units_total"] == 8
    assert wp_up["translation_units_passed"] == 8
    assert wp_up["goals_non_valid_json"] == 0
    assert wp_up["goals_total_json"] == wp["goals_total_json"]
    assert wp_up["goals_valid_json"] == wp["goals_valid_json"]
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
    assert mut["mutants_total"] == 16
    assert mut["wp_rejected_count"] == 16
    assert mut["kat_rejected_count"] == 16
    assert mut["both_rejected_count"] == 16
    assert mut["by_curve"]["brainpoolP256r1"]["both_rejected_count"] == 8
    assert mut["by_curve"]["brainpoolP384r1"]["both_rejected_count"] == 8

    cc = json.loads((REPORTS_DIR / "compcert_cert_report.json").read_text(encoding="utf-8"))
    assert cc["status"] == "passed"
    assert cc["total_builds"] == 14
    assert cc["passed_builds"] == 14
    assert cc["kat_matrix_total"] == 14
    assert cc["kat_matrix_passed"] == 14
    assert cc["kat_digest_parity"] is True
    assert cc["kat_reference_digest"] is not None
    assert cc["kat_reference_digests"]["brainpoolP256r1"]
    assert cc["kat_reference_digests"]["brainpoolP384r1"]
    assert cc["total_certs"] == 6
    assert cc["passed_certs"] == 6
    assert cc["fc_certc_total"] == 6
    assert cc["fc_certc_passed"] == 6
    assert cc["fc_certc_parity"] is True
    for curve_name in ("brainpoolP256r1", "brainpoolP384r1"):
        c_rep = cc["curves"][curve_name]
        assert c_rep["kat_matrix_total"] == 7
        assert c_rep["kat_matrix_passed"] == 7
        assert c_rep["kat_digest_parity"] is True
        assert c_rep["kat_digest"]
        assert c_rep["fc_certc_total"] == 3
        assert c_rep["fc_certc_passed"] == 3
        assert c_rep["fc_certc_parity"] is True
        assert c_rep["cert_digest"]
    assert len(cc["fc_certc_runs"]) == 6
    for run in cc["fc_certc_runs"]:
        assert run["passed"] is True
        assert run["status"] == "certified"
        assert run["bridge_status"] == "ok"
        assert run["alarms_total"] == 0
        assert run["functions_checked"] > 0
        assert run["certified_eva_functions"] == run["functions_checked"]
        assert (CASE_DIR / run["cert_json"]).is_file()
        assert (CASE_DIR / run["cert_html"]).is_file()

    master = json.loads((REPORTS_DIR / "ecgdsa_case_study_report.json").read_text(encoding="utf-8"))
    assert master["status"] == "passed"
    assert master["case_study"] == "ecgdsa-case-study"
    assert master["curves"] == ["brainpoolP256r1", "brainpoolP384r1"]
    assert master["reference_provenance"]["manifest_path"] == "reference/TR03111_RFC5639_MANIFEST.json"
    assert master["bp384_reference_provenance"]["manifest_path"] == "reference/TR03111_RFC5639_BP384_MANIFEST.json"

    readme_text = (CASE_DIR / "README.md").read_text(encoding="utf-8")
    for count in (rocq["theorems_audited"], wp["goals_total_json"], wp["smoke_tests"]["smoke_goals_total"]):
        assert any(tok in readme_text for tok in (str(count), f"{count:,}")), (
            f"README.md missing verified count {count}"
        )

    sums = check_spec_sync.verify_sha256sums(CASE_DIR)
    assert sums["status"] == "passed"
    assert sums["verified_files"] >= 50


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
        "bp256_field.c",
        "bp256_scalar.c",
        "bp256_curve.c",
        "bp256_ecgdsa.c",
        "bp384_field.c",
        "bp384_scalar.c",
        "bp384_curve.c",
        "bp384_ecgdsa.c",
    ):
        assert token in script, f"Missing WP hardening token {token!r} in run_wp_replay.sh"
