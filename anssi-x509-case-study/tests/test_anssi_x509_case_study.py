"""Host verification, provenance/spec sync, Rocq/ACSL/C99 hygiene, and report-audit tests for anssi-x509-case-study."""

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
run_compcert_cert = _load_script("run_compcert_cert")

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
    manifest = json.loads((CASE_DIR / "reference" / "ANSSI_X509_MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["case_study"] == "anssi-x509-case-study"
    assert manifest["upstream"]["commit"] == "6f3bae3c52989180df6af46da1acb0329315b82a"
    assert manifest["upstream"]["staged_src_file_count"] == 11
    assert manifest["upstream"]["staged_src_total_lines"] == 19953
    assert manifest["linked_sibling_files_count"] == 19
    assert manifest["total_vectors"] == 33

    info = check_spec_sync.verify_manifest_and_vectors(CASE_DIR)
    assert info["license_verified"] is True
    assert info["upstream_src_files_verified"] == 11
    assert info["upstream_baseline_src_lines"] == 19953
    assert info["sibling_manifests_verified"] == 3
    assert info["linked_sibling_files_verified"] == 19
    assert info["vectors_passed"] == 33
    assert info["vector_counts"] == {
        "der_primitives": 12,
        "x509_certs_valid": 4,
        "x509_certs_invalid": 8,
        "x509_crls": 5,
        "relaxed_stream_and_null": 4,
    }


@pytest.mark.unit
def test_primitives_and_c_oid_constant_sync() -> None:
    prim = check_spec_sync.verify_primitives_selftest()
    assert prim["sha384_empty"] == "ok"
    assert prim["p384_generator"] == "ok"
    assert prim["p256_generator"] == "ok"

    sync = check_spec_sync.verify_c_oid_and_constant_sync(CASE_DIR)
    assert sync["c_enums_verified"] == len(check_spec_sync.LOCKED_C_ENUMS)
    assert sync["der_oids_verified"] == len(check_spec_sync.LOCKED_DER_OIDS)

    hygiene = check_spec_sync.audit_hygiene_and_rocq_sync(CASE_DIR, eval_only=False)
    assert hygiene["rocq_constants_verified"] == len(check_spec_sync.LOCKED_C_ENUMS)
    assert hygiene["rocq_oids_verified"] == len(check_spec_sync.LOCKED_DER_OIDS)
    assert hygiene["rocq_vectors_verified"] == 19
    assert hygiene["c_harness_vectors_verified"] == 23


@pytest.mark.unit
def test_security_invariants_python_reference() -> None:
    # Strict DER length rejections (indefinite 0x80, non-minimal 1b/2b/3b/4b, 5b, overflow)
    assert check_spec_sync.py_get_length(bytes.fromhex("800000"))[0] < 0
    assert check_spec_sync.py_get_length(bytes.fromhex("817f") + b"\x00" * 127)[0] < 0
    assert check_spec_sync.py_get_length(bytes.fromhex("8200ff") + b"\x00" * 255)[0] < 0
    assert check_spec_sync.py_get_length(bytes.fromhex("850100000000"))[0] < 0
    assert check_spec_sync.py_get_length(bytes.fromhex("81800000"))[0] < 0

    # Strict DER INTEGER minimality and non-negative enforcement
    assert check_spec_sync.py_parse_integer(bytes.fromhex("0200"), 0, 2)[0] < 0
    assert check_spec_sync.py_parse_integer(bytes.fromhex("0202007f"), 0, 2)[0] < 0
    assert check_spec_sync.py_parse_integer(bytes.fromhex("0202ff80"), 0, 2)[0] < 0
    assert check_spec_sync.py_parse_integer(bytes.fromhex("020180"), 0, 2, non_negative=True)[0] < 0
    assert check_spec_sync.py_parse_integer(bytes.fromhex("02020080"), 0, 2, non_negative=True)[0] == 0

    # Strict DER BOOLEAN and NULL
    assert check_spec_sync.py_parse_boolean(bytes.fromhex("010100")) == (0, 3)
    assert check_spec_sync.py_parse_boolean(bytes.fromhex("0101ff")) == (0, 3)
    assert check_spec_sync.py_parse_boolean(bytes.fromhex("010101"))[0] < 0
    assert check_spec_sync.py_parse_null(bytes.fromhex("0500")) == (0, 2)
    assert check_spec_sync.py_parse_null(bytes.fromhex("050000"))[0] < 0

    # bufs_differ catches last-byte difference; timestamp u64 strictly monotonic
    assert check_spec_sync.py_bufs_differ(b"\x01\x02\x03\x04", b"\x01\x02\x03\x04", 4) == 0
    assert check_spec_sync.py_bufs_differ(b"\x01\x02\x03\x04", b"\x01\x02\x03\x09", 4) == 1
    t1 = check_spec_sync.py_time_components_to_comparable_u64(2025, 1, 1, 0, 0, 0)
    t2 = check_spec_sync.py_time_components_to_comparable_u64(2025, 1, 1, 0, 0, 1)
    assert t1 < t2

    # NULL / empty defensive rejection
    assert check_spec_sync.py_parse_x509_cert(None)[0] < 0
    assert check_spec_sync.py_parse_x509_cert(b"")[0] < 0
    assert check_spec_sync.py_parse_x509_crl(None)[0] < 0
    assert check_spec_sync.py_parse_x509_crl(b"")[0] < 0
    assert check_spec_sync.py_parse_x509_cert_relaxed(bytes.fromhex("020100"))[0] == 1
    assert check_spec_sync.py_parse_x509_crl_relaxed(bytes.fromhex("020100"))[0] == 1


@pytest.mark.unit
def test_rocq_source_hygiene() -> None:
    rocq_dir = CASE_DIR / "rocq"
    v_files = sorted(rocq_dir.glob("*.v"))
    assert len(v_files) >= 4

    dune_text = (rocq_dir / "dune").read_text(encoding="utf-8")
    assert "AnssiX509Verified" in dune_text

    audit_text = (rocq_dir / "Audit.v").read_text(encoding="utf-8")
    audited_theorems = re.findall(r"^\s*Print Assumptions\s+\S+\.", audit_text, re.MULTILINE)
    assert len(audited_theorems) == 79

    for ext in (".lia.cache", ".nia.cache", ".nra.cache"):
        assert list(CASE_DIR.rglob(f"*{ext}")) == []

    always_forbidden = re.compile(
        r"\b(Admitted|admit|Give_up|Unsafe|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures)\b"
        r"|Type\s+in\s+Type|Declare\s+ML\s+Module"
    )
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
        "wp_scripts/README.md",
        "reference/LICENSE",
        "reference/ANSSI_X509_MANIFEST.json",
        "reference/UPSTREAM_HARDENING_DIFF.md",
        "c/*.h",
        "c/*.c",
        "rocq/dune-project",
        "rocq/dune",
        "rocq/*.v",
        "rocq/verify.sh",
        "scripts/*.sh",
        "scripts/*.py",
        "tests/*.py",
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
    assert checked >= 28


@pytest.mark.unit
def test_markdown_relative_links() -> None:
    md_files = [
        CASE_DIR / "README.md",
        CASE_DIR / "wp_scripts" / "README.md",
    ]
    diff_doc = CASE_DIR / "reference" / "UPSTREAM_HARDENING_DIFF.md"
    if diff_doc.is_file():
        md_files.append(diff_doc)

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
def test_acsl_specs_no_axioms_and_c_cleanroom_c99() -> None:
    acsl_block_re = re.compile(r"/\*@(.*?)\*/", re.DOTALL)
    for c_path in sorted((CASE_DIR / "c").glob("*.[ch]")):
        spec_text = c_path.read_text(encoding="utf-8")
        blocks = acsl_block_re.findall(spec_text)
        for blk in blocks:
            assert "/*" not in blk, f"Nested C comment inside ACSL block in {c_path.name}"
            no_line_comments = re.sub(r"//[^\n]*", "", blk)
            assert re.search(r"\baxiom\b", no_line_comments) is None, f"ACSL axiom found in {c_path.name}"
            assert re.search(r"\baxiomatic\b", no_line_comments) is None, f"ACSL axiomatic block found in {c_path.name}"
            assert re.search(r"\b(?:admit|lemma)\b", no_line_comments) is None, (
                f"ACSL admit/lemma found in {c_path.name}"
            )
        for line_annot in re.findall(r"^\s*//@([^\n]*)", spec_text, flags=re.MULTILINE):
            assert re.search(r"\b(?:axiom|axiomatic|admit|lemma)\b", line_annot) is None, (
                f"ACSL line axiom/axiomatic/admit/lemma found in {c_path.name}"
            )
        code_only = strip_c_comments(spec_text)
        assert "__uint128_t" not in code_only, f"Forbidden __uint128_t in {c_path.name}"
        assert "__int128" not in code_only, f"Forbidden __int128 in {c_path.name}"
        assert re.search(r"\b(?:malloc|calloc|realloc|free)\s*\(", code_only) is None, (
            f"Forbidden dynamic allocation in {c_path.name}"
        )


@pytest.mark.unit
def test_mutant_anchors_unique() -> None:
    statuses = run_mutants.check_anchors(CASE_DIR / "c", require_all=True)
    assert len(statuses) == 15
    assert len(statuses) == len(run_mutants.MUTANTS)
    for required_id in (
        "mut_bufs_differ_skip_last",
        "mut_get_length_allow_indefinite",
        "mut_get_length_allow_nonminimal_1b",
        "mut_get_length_allow_overflow",
        "mut_parse_id_len_skip_tag",
        "mut_parse_integer_nonminimal",
        "mut_cert_skip_trailing_check",
        "mut_cert_skip_sig_alg_match",
        "mut_crl_skip_trailing_check",
        "mut_relaxed_bad_eaten",
        "mut_parse_boolean_allow_0x01",
        "mut_cert_allow_v2_version",
        "mut_cert_skip_validity_order",
        "mut_crl_skip_sig_alg_match",
        "mut_pki_bridge_skip_on_curve",
    ):
        assert required_id in statuses
    assert all(st == "matched" for st in statuses.values())

    # Verify non-RTE goal classification excludes RTE-only goals
    assert run_mutants.is_rte_goal("typed_parse_id_len_assert_rte_mem_access") is True
    assert run_mutants.is_rte_goal("typed_foo_rte_signed_overflow") is True
    assert run_mutants.is_rte_goal("typed_foo_index_bound") is True
    assert run_mutants.is_rte_goal("typed_bufs_differ_ensures_2") is False
    assert run_mutants.is_rte_goal("typed_get_length_assert_6") is False


@pytest.mark.unit
def test_wp_replay_script_hardening_gates() -> None:
    script = (SCRIPTS_DIR / "run_wp_replay.sh").read_text(encoding="utf-8")
    for token in (
        "WP_UNSOUND_RE",
        "unsupported:",
        "pedantic-assigns",
        "might be unsound",
        "not yet supported",
        "Missing RTE guards",
        "annot:missing-spec",
        "interpreted as reads nothing",
        "using unguarded behavior assigns",
        "using complete behaviors assigns",
        "Memory model hypotheses",
        "Missing assigns clause",
        "No goal generated",
        "Missing terminates clause",
        "-wp-no-init-const",
        "-wp-smoke-tests",
        "-wp-no-smoke-dead-code",
        "-wp-smoke-timeout",
        "WP_SMOKE_TIMEOUT:-5",
        "Failed smoke-test",
        "-wp-cache none",
        "-cpp-extra-args",
        "x509-pki-bridge.c",
        "eva_wp_chaining",
        "z3_4133_goals",
        "exact_goal_accounting_ok",
        "zero_acsl_axioms",
        "functions_with_goals_count",
        "all_non_ghost_functions_have_goals",
        "missing_function_goals",
        "full_codebase_vacuity",
        "public_api_full",
    ):
        assert token in script, f"Missing WP hardening token {token!r} in run_wp_replay.sh"


@pytest.mark.unit
def test_offline_reports_and_cross_replay_verdicts() -> None:
    spec_sync = json.loads((REPORTS_DIR / "spec_sync_report.json").read_text(encoding="utf-8"))
    assert spec_sync["status"] == "passed"
    assert spec_sync["eval_only"] is False
    assert spec_sync["manifest_evaluation"]["license_verified"] is True
    assert spec_sync["manifest_evaluation"]["upstream_src_files_verified"] == 11
    assert spec_sync["manifest_evaluation"]["linked_sibling_files_verified"] == 19
    assert spec_sync["manifest_evaluation"]["vectors_passed"] == 33
    assert spec_sync["manifest_evaluation"]["hardening_diff_doc_present"] is True
    assert spec_sync["hygiene_and_rocq_sync"]["zero_acsl_axioms_or_lemmas"] is True
    assert spec_sync["hygiene_and_rocq_sync"]["rocq_constants_verified"] == len(check_spec_sync.LOCKED_C_ENUMS)
    assert spec_sync["hygiene_and_rocq_sync"]["rocq_oids_verified"] == len(check_spec_sync.LOCKED_DER_OIDS)
    assert spec_sync["hygiene_and_rocq_sync"]["rocq_vectors_verified"] == 19
    assert spec_sync["hygiene_and_rocq_sync"]["c_harness_vectors_verified"] == 23
    assert spec_sync["sha256sums_verified"] is not None
    assert spec_sync["sha256sums_verified"]["status"] == "passed"

    rocq = json.loads((REPORTS_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert rocq["status"] == "passed"
    assert rocq["theory"] == "AnssiX509Verified"
    assert rocq["admitted_count"] == 0
    assert rocq["custom_axiom_count"] == 0
    assert rocq["all_closed_under_global_context"] is True
    assert rocq["closed_under_global_context"] is True
    assert rocq["declarations_audited"] == rocq["total_proved_declarations"]
    assert rocq["declarations_audited"] == 79
    assert rocq["theorem_count"] == 55
    assert rocq["lemma_count"] == 24
    assert rocq["universal_theorem_count"] == 31
    assert rocq["ground_kat_count"] == 8
    assert rocq["negative_witness_count"] == 16

    wp = json.loads((REPORTS_DIR / "wp_replay_report.json").read_text(encoding="utf-8"))
    assert wp["status"] == "passed"
    assert wp["canonical_mlw_overlaid"] == 12
    assert wp["eva_wp_chaining"] is False
    assert wp["translation_units_total"] == 6
    assert wp["translation_units_passed"] == 6
    assert "c/x509-pki-bridge.c" in wp["translation_unit_files"]
    assert wp["non_ghost_functions_count"] >= 200
    assert wp["functions_with_goals_count"] >= 200
    assert wp["all_non_ghost_functions_have_goals"] is True
    assert wp["missing_function_goals"] == []
    assert wp["goals_total_json"] > 0
    assert wp["goals_valid_json"] == wp["goals_total_json"]
    assert wp["goals_non_valid_json"] == 0
    assert wp["z3_4133_goals"] == 0
    assert not any("z3" in k.lower() for k in wp["prover_counts"])
    assert wp["acsl_axiom_hits"] == []
    assert wp["exact_goal_accounting_ok"] is True
    assert wp["log_proved"] == wp["log_total"]
    assert wp["unsound_diagnostic_count"] == 0
    assert wp["unsound_diagnostics"] == []
    assert wp["smoke_tests"]["enabled"] is True
    assert wp["smoke_tests"]["status"] == "passed"
    assert wp["smoke_tests"]["smoke_goals_total"] > 0
    assert wp["smoke_tests"]["smoke_goals_failed"] == 0
    assert wp["smoke_tests"]["smoke_goals_passed"] == wp["smoke_tests"]["smoke_goals_total"]
    vac_smoke = wp["smoke_tests"]["full_codebase_vacuity"]
    assert vac_smoke["status"] == "passed"
    assert vac_smoke["functions_checked_count"] >= 200
    assert vac_smoke["smoke_goals_total"] > 0
    assert vac_smoke["smoke_goals_failed"] == 0
    assert vac_smoke["smoke_goals_passed"] == vac_smoke["smoke_goals_total"]
    api_smoke = wp["smoke_tests"]["public_api_full"]
    assert api_smoke["status"] == "passed"
    assert api_smoke["smoke_goals_total"] > 0
    assert api_smoke["smoke_goals_failed"] == 0
    assert api_smoke["smoke_goals_passed"] == api_smoke["smoke_goals_total"]
    assert wp["hardening_audit"]["strict_mode"] is True
    assert wp["hardening_audit"]["eva_wp_chaining"] is False
    assert wp["hardening_audit"]["diagnostics_clean"] is True
    assert wp["hardening_audit"]["smoke_clean"] is True
    assert wp["hardening_audit"]["zero_z3_4133"] is True
    assert wp["hardening_audit"]["zero_acsl_axioms"] is True
    assert wp["hardening_audit"]["all_non_ghost_functions_have_goals"] is True

    wp_up = json.loads((REPORTS_DIR / "wp_upstream_cross_replay_report.json").read_text(encoding="utf-8"))
    assert wp_up["status"] == "passed"
    assert wp_up["canonical_mlw_overlaid"] == 12
    assert wp_up["eva_wp_chaining"] is False
    assert wp_up["translation_units_total"] == wp["translation_units_total"]
    assert wp_up["translation_units_passed"] == wp["translation_units_passed"]
    assert wp_up["functions_with_goals_count"] == wp["functions_with_goals_count"]
    assert wp_up["all_non_ghost_functions_have_goals"] is True
    assert wp_up["missing_function_goals"] == []
    assert wp_up["goals_non_valid_json"] == 0
    assert wp_up["z3_4133_goals"] == 0
    assert not any("z3" in k.lower() for k in wp_up["prover_counts"])
    assert wp_up["acsl_axiom_hits"] == []
    assert wp_up["exact_goal_accounting_ok"] is True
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
    assert wp_up["smoke_tests"]["full_codebase_vacuity"]["status"] == "passed"
    assert (
        wp_up["smoke_tests"]["full_codebase_vacuity"]["smoke_goals_total"]
        == wp["smoke_tests"]["full_codebase_vacuity"]["smoke_goals_total"]
    )
    assert wp_up["smoke_tests"]["public_api_full"]["status"] == "passed"
    assert (
        wp_up["smoke_tests"]["public_api_full"]["smoke_goals_total"]
        == wp["smoke_tests"]["public_api_full"]["smoke_goals_total"]
    )

    mut = json.loads((REPORTS_DIR / "mutants_report.json").read_text(encoding="utf-8"))
    assert mut["status"] == "passed"
    assert mut["canonical_mlw_overlaid"] == 12
    assert mut["baseline_all_passed"] is True
    assert mut["mutants_total"] == 15
    assert mut["wp_rejected_count"] == 15
    assert mut["wp_non_rte_rejected_count"] == 15
    assert mut["kat_rejected_count"] == 15
    for m_entry in mut["mutants"]:
        assert m_entry["wp_rejected"] is True
        assert m_entry["wp_non_rte_rejected"] is True
        assert m_entry["wp_failed_non_rte_count"] > 0
        assert m_entry["kat_rejected"] is True
        assert "KAT FAILURE:" in m_entry["kat_stderr"]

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
    assert isinstance(cc["fc_certc_harness_scope"], str)
    assert "anssi_x509_certc_harness.c" in cc["fc_certc_harness_scope"]
    certc_digests: set[str] = set()
    for run in cc["fc_certc_runs"]:
        assert run["status"] == "certified"
        assert run["bridge_status"] == "ok"
        assert run["alarms_total"] == 0
        assert isinstance(run["acsl_total"], int) and run["acsl_total"] >= run_compcert_cert.MIN_CERTC_ACSL_TOTAL
        assert run["acsl_valid"] == run["acsl_total"]
        assert run["acsl_unproved"] == 0
        assert run["elf_arch_verified"] is True
        assert re.match(r"^CERTC_DIGEST=[0-9a-f]{8}$", run["digest"]) is not None
        certc_digests.add(run["digest"])
        assert (CASE_DIR / run["cert_json"]).is_file()
        assert (CASE_DIR / run["cert_html"]).is_file()
        assert isinstance(run["certified_eva_functions"], int) and run["certified_eva_functions"] >= 26
        assert isinstance(run["functions_checked"], int) and run["functions_checked"] == run["certified_eva_functions"]
        assert run["certified_eva_ratio"] == f"{run['certified_eva_functions']}/{run['functions_checked']}"
        assert run["outside_fragment_functions"] == []
        assert run["required_parser_functions_certified"] is True
        assert run["missing_required_parser_functions"] == []
        for core_fn in run_compcert_cert.REQUIRED_CERTIFIED_PARSER_FUNCTIONS:
            assert core_fn not in run["outside_fragment_functions"]
        assert isinstance(run["harness_scope"], str) and "anssi_x509_certc_harness.c" in run["harness_scope"]
        assert run["passed"] is True
    assert len(certc_digests) == 1

    master = json.loads((REPORTS_DIR / "anssi_x509_case_study_report.json").read_text(encoding="utf-8"))
    assert master["status"] == "passed"
    for pillar in ("spec_sync", "rocq", "wp_replay", "mutants", "compcert_cert"):
        assert master["pillars"][pillar]["status"] == "passed"

    sums = check_spec_sync.verify_sha256sums(CASE_DIR)
    assert sums["status"] == "passed"
    assert sums["verified_files"] == len(check_spec_sync.collect_pin_files(CASE_DIR))
