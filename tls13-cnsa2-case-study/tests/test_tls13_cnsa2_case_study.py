"""Host verification, 4-way sync, Rocq/ACSL/C99 hygiene, and report-audit tests for tls13-cnsa2-case-study."""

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
    manifest = json.loads((CASE_DIR / "reference" / "RFC8446_CNSA2_MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["case_study"] == "tls13-cnsa2-case-study"
    assert manifest["linked_sibling_files_count"] == 69
    assert manifest["protocol_parameters"]["cipher_suite"] == "0x1302"
    assert manifest["protocol_parameters"]["named_group"] == "0x11ED"
    assert manifest["protocol_parameters"]["signature_scheme"] == "0x0906"
    assert manifest["protocol_parameters"]["max_key_updates"] == 16

    info = check_spec_sync.verify_manifest_and_vectors(CASE_DIR)
    assert info["sibling_manifests_verified"] >= 6
    assert info["linked_sibling_files_verified"] == 69
    assert info["vectors_passed"] == 31
    assert info["vector_counts"] == {
        "wire_codecs": 6,
        "downgrade_and_validation": 7,
        "finished_and_key_update": 5,
        "server_auth_handshake": 4,
        "mtls_handshake": 3,
        "state_machine_attacks": 6,
    }


@pytest.mark.unit
def test_primitives_and_types_header_sync() -> None:
    prim = check_spec_sync.verify_primitives_selftest()
    assert prim["sha384_empty"] == "ok"
    assert prim["hrr_magic_sha256"] == "ok"
    assert prim["aes256_gcm_tc13"] == "ok"

    for macro in (
        "TLS13_LEGACY_VERSION",
        "TLS13_VERSION",
        "TLS13_CNSA2_CIPHER_SUITE",
        "TLS13_CNSA2_GROUP_ID",
        "TLS13_SIG_ALG_MLDSA87",
        "TLS13_CV_INPUT_LEN",
        "TLS13_MAX_KEY_UPDATES",
        "TLS13_ST_CONNECTED",
        "TLS13_ST_CLOSED",
        "TLS13_ST_ERROR",
        "TLS13_ERR_DOWNGRADE",
        "TLS13_ERR_HRR_REJECTED",
        "TLS13_ERR_KEY_UPDATE_LIMIT",
        "TLS13_ERR_UNEXPECTED_MSG",
    ):
        assert macro in check_spec_sync.LOCKED_C_MACROS

    types_info = check_spec_sync.verify_types_header_sync(CASE_DIR)
    assert types_info["macros_verified"] == len(check_spec_sync.LOCKED_C_MACROS)
    assert types_info["byte_init_macros_verified"] == len(check_spec_sync.LOCKED_BYTE_INIT_MACROS)
    assert types_info["conn_fields_verified"] == len(check_spec_sync.REQUIRED_CONN_FIELDS)
    assert types_info["macro_collisions"] == 0


@pytest.mark.unit
def test_four_way_spec_sync() -> None:
    sync = check_spec_sync.audit_four_way_sync(CASE_DIR)
    assert sync["acsl_spec_headers_checked"] == 4
    assert sync["c_sources_checked"] == 6
    assert sync["rocq_files_checked"] == 5
    assert sync["rocq_constants_matched"] == len(check_spec_sync.LOCKED_ROCQ_CONSTANTS)
    assert sync["rocq_constants_matched"] == 94
    assert sync["c_files_scanned_for_axioms"] == 11
    assert sync["zero_axioms_verified"] is True
    assert sync["zero_admitted_verified"] is True


@pytest.mark.unit
def test_security_invariants_python_reference() -> None:
    # Downgrade sentinels & HRR magic rejection
    assert check_spec_sync.check_server_random(b"\xaa" * 24 + b"DOWNGRD\x01") == check_spec_sync.TLS13_ERR_DOWNGRADE
    assert check_spec_sync.check_server_random(b"\xbb" * 24 + b"DOWNGRD\x00") == check_spec_sync.TLS13_ERR_DOWNGRADE
    assert check_spec_sync.check_server_random(check_spec_sync.TLS13_HRR_RANDOM) == (
        check_spec_sync.TLS13_ERR_HRR_REJECTED
    )

    # Server vs client CV signing input length and disjointness
    th = b"\x42" * 48
    srv_cv = check_spec_sync.build_cv_input(True, th)
    cli_cv = check_spec_sync.build_cv_input(False, th)
    assert len(srv_cv) == 146 and len(cli_cv) == 146
    assert srv_cv != cli_cv

    # KeyUpdate request_update outside {0, 1} rejected
    assert check_spec_sync.encode_key_update(2)[0] == check_spec_sync.TLS13_ERR_INVALID_ARG
    assert check_spec_sync.decode_key_update(b"\x18\x00\x00\x01\x02")[0] == check_spec_sync.TLS13_ERR_DECODE

    # Pre-CONNECTED app_send / app_recv fail closed
    conn = check_spec_sync.Tls13Cnsa2Conn(check_spec_sync.TLS13_ROLE_CLIENT)
    assert conn.app_send(b"early")[0] == check_spec_sync.TLS13_ERR_STATE
    assert conn.app_recv(b"\x17\x03\x03\x00\x12", b"\x00" * 18)[0] == check_spec_sync.TLS13_ERR_STATE

    # Alert level validation (must be WARNING=1 or FATAL=2)
    assert check_spec_sync.decode_alert(b"\x00\x00")[0] == check_spec_sync.TLS13_ERR_DECODE
    assert check_spec_sync.decode_alert(b"\x03\x00")[0] == check_spec_sync.TLS13_ERR_DECODE
    assert check_spec_sync.decode_alert(b"\x01\x00") == (check_spec_sync.TLS13_OK, 1, 0)

    # pin_peer_pk only permitted in pre-handshake states
    conn.state = check_spec_sync.TLS13_ST_C_WAIT_SH
    assert conn.pin_peer_pk(b"\x00" * check_spec_sync.MLDSA_PK_BYTES) == check_spec_sync.TLS13_ERR_STATE

    # pending_key_update_tx blocks app_send and non-zero KeyUpdate replies
    conn2 = check_spec_sync.Tls13Cnsa2Conn(check_spec_sync.TLS13_ROLE_SERVER)
    conn2.state = check_spec_sync.TLS13_ST_CONNECTED
    conn2.app_keys_active = 1
    conn2.pending_key_update_tx = 1
    assert conn2.app_send(b"blocked")[0] == check_spec_sync.TLS13_ERR_STATE
    assert conn2.send_key_update(check_spec_sync.TLS13_KEY_UPDATE_REQUESTED)[0] == check_spec_sync.TLS13_ERR_INVALID_ARG


@pytest.mark.unit
def test_rocq_source_hygiene() -> None:
    rocq_dir = CASE_DIR / "rocq"
    v_files = sorted(rocq_dir.glob("*.v"))
    assert len(v_files) == 5

    dune_text = (rocq_dir / "dune").read_text(encoding="utf-8")
    for theory in (
        "P384Verified",
        "Sha3KdfVerified",
        "Mlkem1024Verified",
        "SecP384r1Mlkem1024Verified",
        "Aes256GcmVerified",
        "Mldsa87Verified",
    ):
        assert theory in dune_text, f"Missing sibling theory {theory} in rocq/dune"

    audit_text = (rocq_dir / "Audit.v").read_text(encoding="utf-8")
    audited_theorems = re.findall(r"^\s*Print Assumptions\s+\S+\.", audit_text, re.MULTILINE)
    assert len(audited_theorems) >= 110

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
        "c/*.h",
        "c/*.c",
        "rocq/dune-project",
        "rocq/dune",
        "rocq/*.v",
        "rocq/verify.sh",
        "scripts/*.sh",
        "scripts/*.py",
        "tests/*.py",
        "reference/RFC8446_CNSA2_MANIFEST.json",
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
    assert checked >= 26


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
def test_acsl_specs_no_axioms_and_c_cleanroom_c99() -> None:
    acsl_block_re = re.compile(r"/\*@(.*?)\*/", re.DOTALL)
    spec_headers = (
        "tls13_wire_spec.h",
        "tls13_state_spec.h",
        "tls13_client_spec.h",
        "tls13_server_spec.h",
    )
    for c_path in sorted((CASE_DIR / "c").glob("*.[ch]")):
        spec_text = c_path.read_text(encoding="utf-8")
        blocks = acsl_block_re.findall(spec_text)
        if c_path.name in spec_headers:
            assert len(blocks) > 0, f"No ACSL annotation blocks found in {c_path.name}"
        for blk in blocks:
            assert "/*" not in blk, f"Nested C comment inside ACSL block in {c_path.name}"
            no_line_comments = re.sub(r"//[^\n]*", "", blk)
            assert re.search(r"\baxiom\b", no_line_comments) is None, f"ACSL axiom found in {c_path.name}"
            assert re.search(r"\baxiomatic\b", no_line_comments) is None, f"ACSL axiomatic block found in {c_path.name}"
        for line_annot in re.findall(r"^\s*//@([^\n]*)", spec_text, flags=re.MULTILINE):
            assert re.search(r"\b(?:axiom|axiomatic)\b", line_annot) is None, (
                f"ACSL line axiom/axiomatic found in {c_path.name}"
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
        "mut_downgrade_skip_tls12",
        "mut_cv_context_prefix",
        "mut_cv_sig_alg_skip",
        "mut_skip_state_cv_guard",
        "mut_finished_skip_ct_memeq",
        "mut_abort_skip_zeroize",
        "mut_connected_skip_hs_scrub",
        "mut_key_update_skip_seq_reset",
        "mut_key_update_allow_flag_2",
        "mut_app_send_before_connected",
        "mut_peer_pk_pin_bypass",
        "mut_server_mtls_skip_cv_guard",
        "mut_app_recv_ku_fail_open",
        "mut_hrr_rejection_bypass",
        "mut_connected_skip_ms_scrub",
    ):
        assert required_id in statuses
    assert all(st == "matched" for st in statuses.values())


@pytest.mark.unit
def test_wp_replay_script_hardening_gates() -> None:
    script = (SCRIPTS_DIR / "run_wp_replay.sh").read_text(encoding="utf-8")
    for token in (
        "WP_UNSOUND_RE",
        "might be unsound",
        "not yet supported \\(skipped\\)",
        "Missing RTE guards",
        "annot:missing-spec",
        "interpreted as reads nothing",
        "using unguarded behavior assigns",
        "using complete behaviors assigns",
        "Memory model hypotheses for function",
        "Missing assigns clause",
        "No goal generated",
        "Missing terminates clause",
        "-wp-smoke-tests",
        "-wp-smoke-timeout",
        "WP_SMOKE_TIMEOUT:-5",
        "Failed smoke-test",
        "-wp-cache none",
        "z3_4133_goals",
        "exact_goal_accounting_ok",
        "all_non_ghost_functions_have_goals",
        "zero_acsl_axioms",
    ):
        assert token in script, f"Missing WP hardening token {token!r} in run_wp_replay.sh"


@pytest.mark.unit
def test_offline_reports_and_cross_replay_verdicts() -> None:
    spec_sync = json.loads((REPORTS_DIR / "spec_sync_report.json").read_text(encoding="utf-8"))
    assert spec_sync["status"] == "passed"
    assert spec_sync["eval_only"] is False
    assert spec_sync["manifest_evaluation"]["linked_sibling_files_verified"] == 69
    assert spec_sync["manifest_evaluation"]["vectors_passed"] == 31
    assert spec_sync["four_way_sync"]["zero_axioms_verified"] is True
    assert spec_sync["four_way_sync"]["zero_admitted_verified"] is True
    assert spec_sync["sha256sums_verified"] is not None
    assert spec_sync["sha256sums_verified"]["status"] == "passed"

    rocq = json.loads((REPORTS_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert rocq["status"] == "passed"
    assert rocq["admitted_count"] == 0
    assert rocq["custom_axiom_count"] == 0
    assert rocq["all_closed_under_global_context"] is True
    assert rocq["universal_theorem_count"] >= 34
    assert rocq["ground_kat_count"] >= 8
    assert rocq["negative_witness_count"] >= 15
    assert rocq["declarations_audited"] == rocq["total_proved_declarations"]
    assert rocq["declarations_audited"] >= 110

    wp = json.loads((REPORTS_DIR / "wp_replay_report.json").read_text(encoding="utf-8"))
    assert wp["status"] == "passed"
    assert wp["canonical_mlw_overlaid"] == 12
    assert wp["translation_units_total"] == 4
    assert wp["translation_units_passed"] == 4
    assert wp["goals_total_json"] > 0
    assert wp["goals_valid_json"] == wp["goals_total_json"]
    assert wp["goals_non_valid_json"] == 0
    assert wp["z3_4133_goals"] == 0
    assert not any("z3" in k.lower() for k in wp["prover_counts"])
    assert wp["acsl_axiom_hits"] == []
    assert wp["missing_function_goals"] == []
    assert wp["exact_goal_accounting_ok"] is True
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
    assert wp["hardening_audit"]["zero_z3_4133"] is True
    assert wp["hardening_audit"]["zero_acsl_axioms"] is True
    assert wp["hardening_audit"]["all_non_ghost_functions_have_goals"] is True
    for tu in wp["translation_units"]:
        assert tu["unsound_diagnostic_count"] == 0
        assert tu["z3_4133_goals"] == 0
        assert not any("z3" in k.lower() for k in tu["prover_counts"])
        assert tu["exact_goal_accounting_ok"] is True
        assert tu["non_ghost_functions_count"] > 0
        assert tu["missing_function_goals"] == []
        assert tu["smoke_tests"]["enabled"] is True
        assert tu["smoke_tests"]["status"] == "passed"
        assert tu["smoke_tests"]["smoke_goals_failed"] == 0

    wp_up = json.loads((REPORTS_DIR / "wp_upstream_cross_replay_report.json").read_text(encoding="utf-8"))
    assert wp_up["status"] == "passed"
    assert wp_up["canonical_mlw_overlaid"] == 12
    assert wp_up["translation_units_total"] == 4
    assert wp_up["translation_units_passed"] == 4
    assert wp_up["goals_non_valid_json"] == 0
    assert wp_up["z3_4133_goals"] == 0
    assert not any("z3" in k.lower() for k in wp_up["prover_counts"])
    assert wp_up["acsl_axiom_hits"] == []
    assert wp_up["missing_function_goals"] == []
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
    assert wp_up["hardening_audit"]["strict_mode"] is True
    assert wp_up["hardening_audit"]["diagnostics_clean"] is True
    assert wp_up["hardening_audit"]["smoke_clean"] is True
    assert wp_up["hardening_audit"]["zero_z3_4133"] is True
    assert wp_up["hardening_audit"]["zero_acsl_axioms"] is True
    assert wp_up["hardening_audit"]["all_non_ghost_functions_have_goals"] is True

    mut = json.loads((REPORTS_DIR / "mutants_report.json").read_text(encoding="utf-8"))
    assert mut["status"] == "passed"
    assert mut["canonical_mlw_overlaid"] == 12
    assert mut["baseline_all_passed"] is True
    assert mut["mutants_total"] == 15
    assert mut["wp_rejected_count"] == 15
    assert mut["kat_rejected_count"] == 15
    for m_entry in mut["mutants"]:
        assert m_entry["wp_rejected"] is True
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
    assert "tls13_cnsa2_certc_harness.c" in cc["fc_certc_harness_scope"]
    certc_digests: set[str] = set()
    for run in cc["fc_certc_runs"]:
        assert run["status"] == "certified"
        assert run["bridge_status"] == "ok"
        assert run["alarms_total"] == 0
        assert run["elf_arch_verified"] is True
        assert re.match(r"^CERTC_DIGEST=[0-9a-f]{8}$", run["digest"]) is not None
        certc_digests.add(run["digest"])
        assert (CASE_DIR / run["cert_json"]).is_file()
        assert (CASE_DIR / run["cert_html"]).is_file()
        assert isinstance(run["certified_eva_functions"], int) and run["certified_eva_functions"] > 0
        assert isinstance(run["functions_checked"], int) and run["functions_checked"] >= run["certified_eva_functions"]
        assert run["certified_eva_ratio"] == f"{run['certified_eva_functions']}/{run['functions_checked']}"
        assert isinstance(run["outside_fragment_functions"], list)
        assert len(run["outside_fragment_functions"]) == run["functions_checked"] - run["certified_eva_functions"]
        assert isinstance(run["harness_scope"], str) and "tls13_cnsa2_certc_harness.c" in run["harness_scope"]
        assert run["passed"] is True
    assert len(certc_digests) == 1

    master = json.loads((REPORTS_DIR / "tls13_cnsa2_case_study_report.json").read_text(encoding="utf-8"))
    assert master["status"] == "passed"
    for pillar in ("spec_sync", "rocq", "wp_replay", "mutants", "compcert_cert"):
        assert master["pillars"][pillar]["status"] == "passed"

    sums = check_spec_sync.verify_sha256sums(CASE_DIR)
    assert sums["status"] == "passed"
    assert sums["verified_files"] == len(check_spec_sync.collect_pin_files(CASE_DIR))
