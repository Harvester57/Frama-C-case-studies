"""Host verification, 4-way sync, Rocq/ACSL/C99 hygiene, and report-audit tests for ccsds-sdls-ep-case-study."""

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
    manifest = json.loads((CASE_DIR / "reference" / "CCSDS_355_CRYPTOLIB_MANIFEST.json").read_text(encoding="utf-8"))
    desc = manifest["description"]
    assert "CCSDS 355.0-B-2" in desc
    assert "profile" in desc
    assert "self-generated" in desc
    assert "SDLS_MAX_KEYS = 32" in desc

    info = check_spec_sync.verify_manifest_and_vectors(CASE_DIR)
    assert info["cryptolib_commit"] == "32a1f536267adff22cf107b346f2b8a87c6bd06c"
    assert info["cryptolib_files_pinned"] == 18
    assert info["cryptolib_fixtures_verified"] == {
        "otar_keys_verified": 3,
        "keyv_blocks_verified": 2,
    }
    assert info["linked_sibling_files_verified"] == 40
    assert info["vectors_passed"] == 37
    assert info["vector_counts"] == {
        "tc_apply_process": 7,
        "tm_apply_process": 7,
        "cve_regressions": 6,
        "sdls_ep_key_mgmt": 8,
        "sdls_ep_sa_mc": 5,
        "e2e_protected_link": 4,
    }


@pytest.mark.unit
def test_primitives_and_types_header_sync() -> None:
    prim = check_spec_sync.verify_primitives_selftest()
    assert prim["aes256_gcm_tc13"] == "ok"
    assert prim["crc16_ccitt"] == "0x29B1"
    assert prim["ccsds_prng_first8"] == "FF480EC09A0D70BC"

    # F-12: verify all 9 EIDs, new error codes, and KeyV IV prefix bytes are locked
    for macro in (
        "SDLS_EID_FECF_ERR",
        "SDLS_EID_MKID_INVALID",
        "SDLS_EID_MKID_STATE_ERR",
        "SDLS_EID_KEY_TRANSITION_ERR",
        "SDLS_EID_SPI_INVALID",
        "SDLS_EID_REPLAY_ERR",
        "SDLS_EID_OTAR_MK_ERR",
        "SDLS_EID_AUTH_ERR",
        "SDLS_EID_SA_STATE_ERR",
        "SDLS_ERR_ARSN_EXHAUSTED",
        "SDLS_ERR_KEYV_EXHAUSTED",
        "SDLS_ERR_DUPLICATE_IV",
        "SDLS_KEYV_IV_PREFIX_B0",
        "SDLS_KEYV_IV_PREFIX_B1",
        "SDLS_KEYV_IV_PREFIX_B7",
    ):
        assert macro in check_spec_sync.LOCKED_C_MACROS

    types_info = check_spec_sync.verify_types_header_sync(CASE_DIR)
    assert types_info["macros_verified"] == len(check_spec_sync.LOCKED_C_MACROS)
    assert types_info["typedefs_verified"] == len(check_spec_sync.REQUIRED_C_TYPEDEFS)


@pytest.mark.unit
def test_four_way_spec_sync() -> None:
    sync = check_spec_sync.audit_four_way_sync(CASE_DIR)
    assert sync["acsl_spec_headers_checked"] == 4
    assert sync["c_sources_checked"] == 6
    assert sync["rocq_files_checked"] == 6
    assert sync["rocq_constants_matched"] == len(check_spec_sync.LOCKED_ROCQ_CONSTANTS)
    assert sync["rocq_constants_matched"] >= 100
    assert sync["zero_axioms_verified"] is True
    assert sync["zero_admitted_verified"] is True


@pytest.mark.unit
def test_security_invariants_python_reference() -> None:
    # F-01: KeyVerification monotonic verify_ctr, distinct IVs, KEY_PREACTIVE-only, exhaustion
    ctx = check_spec_sync.SdlsContext()
    key4 = bytes(range(0x10, 0x30))
    ctx.install_key(4, key4, check_spec_sync.KEY_TYPE_SESSION, check_spec_sync.KEY_PREACTIVE)
    chal = bytes.fromhex("71fc3ad5b1c36ad56bd5a5432315cdab")
    kv_data = (4).to_bytes(2, "big") + chal
    kv_pdu = (
        check_spec_sync.ep_pack_hdr(
            check_spec_sync.SDLS_PDU_TYPE_CMD,
            check_spec_sync.SDLS_PDU_USER_CCSDS,
            check_spec_sync.SG_KEY_MGMT,
            check_spec_sync.PID_KEY_VERIFICATION,
            len(kv_data),
        )
        + kv_data
    )
    rc1, rpl1 = ctx.ep_dispatch(kv_pdu, control_spi=0)
    rc2, rpl2 = ctx.ep_dispatch(kv_pdu, control_spi=0)
    assert rc1 == check_spec_sync.SDLS_OK and rc2 == check_spec_sync.SDLS_OK
    assert ctx.verify_ctr == 2
    assert rpl1[6:14] == check_spec_sync.SDLS_KEYV_IV_PREFIX_BYTES
    assert rpl1[6:18] != rpl2[6:18]

    ctx.verify_ctr = 0xFFFFFFFF
    rc_exh, rpl_exh = ctx.ep_dispatch(kv_pdu, control_spi=0)
    assert rc_exh == check_spec_sync.SDLS_ERR_KEYV_EXHAUSTED and rpl_exh == b""
    assert ctx.verify_ctr == 0xFFFFFFFF

    # Active key must be rejected by KeyVerification
    ctx.verify_ctr = 2
    ctx.keys[4]["key_state"] = check_spec_sync.KEY_ACTIVE
    rc_act, _ = ctx.ep_dispatch(kv_pdu, control_spi=0)
    assert rc_act == check_spec_sync.SDLS_ERR_KEY_STATE and ctx.verify_ctr == 2

    # F-02: SA_Rekey rejects reserved KeyV prefix and colliding (ekid, iv_prefix)
    ctx.sas[1].update(
        {
            "sa_state": check_spec_sync.SA_OPERATIONAL,
            "service_type": check_spec_sync.SDLS_SVC_AEAD,
            "ekid": 4,
            "iv_prefix": b"\x01\x02\x03\x04\x05\x06\x07\x08",
            "arsn": 0xFFFFFFFF,
            "arsnw": 5,
            "gvcid": {"dir": check_spec_sync.SDLS_DIR_TC, "tfvn": 0, "scid": 3, "vcid": 1},
        }
    )
    ctx.sas[2].update(
        {
            "sa_state": check_spec_sync.SA_UNKEYED,
            "service_type": check_spec_sync.SDLS_SVC_AEAD,
            "gvcid": {"dir": check_spec_sync.SDLS_DIR_TC, "tfvn": 0, "scid": 3, "vcid": 2},
        }
    )
    for bad_iv in (check_spec_sync.SDLS_KEYV_IV_PREFIX_BYTES, b"\x01\x02\x03\x04\x05\x06\x07\x08"):
        rk_data = (2).to_bytes(2, "big") + (4).to_bytes(2, "big") + bad_iv + (0).to_bytes(4, "big")
        rk_pdu = (
            check_spec_sync.ep_pack_hdr(
                check_spec_sync.SDLS_PDU_TYPE_CMD,
                check_spec_sync.SDLS_PDU_USER_CCSDS,
                check_spec_sync.SG_SA_MGMT,
                check_spec_sync.PID_REKEY_SA,
                len(rk_data),
            )
            + rk_data
        )
        rc_rk, _ = ctx.ep_dispatch(rk_pdu, control_spi=0)
        assert rc_rk == check_spec_sync.SDLS_ERR_DUPLICATE_IV
        assert ctx.sas[2]["sa_state"] == check_spec_sync.SA_UNKEYED

    # F-02: TX ARSN exhaustion at UINT32_MAX
    plain_tc = bytes.fromhex("0003041401cafebabe0102030405060708090a0b0c")
    rc_tc, out_tc = ctx.tc_apply_security(plain_tc)
    assert rc_tc == check_spec_sync.SDLS_ERR_ARSN_EXHAUSTED and out_tc == b""
    assert ctx.sas[1]["arsn"] == 0xFFFFFFFF


@pytest.mark.unit
def test_rocq_source_hygiene() -> None:
    rocq_dir = CASE_DIR / "rocq"
    v_files = sorted(rocq_dir.glob("*.v"))
    assert len(v_files) == 6

    dune_text = (rocq_dir / "dune").read_text(encoding="utf-8")
    assert "Aes256GcmVerified" in dune_text
    assert "CcsdsRs255Verified" in dune_text

    audit_text = (rocq_dir / "Audit.v").read_text(encoding="utf-8")
    audited_theorems = re.findall(r"^\s*Print Assumptions\s+\S+\.", audit_text, re.MULTILINE)
    assert len(audited_theorems) >= 20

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
        "reference/CCSDS_355_CRYPTOLIB_MANIFEST.json",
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
        "sdls_sa_spec.h",
        "sdls_frame_spec.h",
        "sdls_ep_spec.h",
        "sdls_link_spec.h",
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
        assert re.search(r"\b(?:malloc|calloc|realloc|free)\s*\(", code_only) is None, (
            f"Forbidden dynamic allocation in {c_path.name}"
        )


@pytest.mark.unit
def test_mutant_anchors_unique() -> None:
    statuses = run_mutants.check_anchors(CASE_DIR / "c", require_all=True)
    assert len(statuses) >= 11
    assert len(statuses) == len(run_mutants.MUTANTS)
    for required_id in ("mut_otar_inactive_mkid", "mut_tm_skip_fecf_verify", "mut_tc_skip_crypto_verify"):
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
        "-wp-smoke-tests",
        "Failed smoke-test",
        "-wp-cache none",
    ):
        assert token in script, f"Missing WP hardening token {token!r} in run_wp_replay.sh"


@pytest.mark.unit
def test_offline_reports_and_cross_replay_verdicts() -> None:
    spec_sync = json.loads((REPORTS_DIR / "spec_sync_report.json").read_text(encoding="utf-8"))
    assert spec_sync["status"] == "passed"
    assert spec_sync["eval_only"] is False
    assert spec_sync["manifest_evaluation"]["cryptolib_commit"] == "32a1f536267adff22cf107b346f2b8a87c6bd06c"
    assert spec_sync["manifest_evaluation"]["cryptolib_files_pinned"] == 18
    assert spec_sync["manifest_evaluation"]["linked_sibling_files_verified"] == 40
    assert spec_sync["manifest_evaluation"]["vectors_passed"] == 37
    assert spec_sync["four_way_sync"]["zero_axioms_verified"] is True
    assert spec_sync["four_way_sync"]["zero_admitted_verified"] is True
    assert spec_sync["sha256sums_verified"] is not None
    assert spec_sync["sha256sums_verified"]["status"] == "passed"

    rocq = json.loads((REPORTS_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert rocq["status"] == "passed"
    assert rocq["admitted_count"] == 0
    assert rocq["custom_axiom_count"] == 0
    assert rocq["all_closed_under_global_context"] is True
    assert rocq["negative_witness_count"] >= 18
    assert rocq["theorems_audited"] >= 74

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
    assert mut["mutants_total"] >= 11
    assert mut["wp_rejected_count"] == mut["mutants_total"]
    assert mut["kat_rejected_count"] == mut["mutants_total"]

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
    assert "sdls_ep_certc_harness.c" in cc["fc_certc_harness_scope"]
    for run in cc["fc_certc_runs"]:
        assert run["status"] == "certified"
        assert run["bridge_status"] == "ok"
        assert (CASE_DIR / run["cert_json"]).is_file()
        assert (CASE_DIR / run["cert_html"]).is_file()
        assert isinstance(run["certified_eva_functions"], int) and run["certified_eva_functions"] > 0
        assert isinstance(run["functions_checked"], int) and run["functions_checked"] >= run["certified_eva_functions"]
        assert run["certified_eva_ratio"] == f"{run['certified_eva_functions']}/{run['functions_checked']}"
        assert isinstance(run["outside_fragment_functions"], list)
        assert len(run["outside_fragment_functions"]) == run["functions_checked"] - run["certified_eva_functions"]
        assert isinstance(run["harness_scope"], str) and "sdls_ep_certc_harness.c" in run["harness_scope"]
        assert run["passed"] is True

    master = json.loads((REPORTS_DIR / "ccsds_sdls_ep_case_study_report.json").read_text(encoding="utf-8"))
    assert master["status"] == "passed"
    for pillar in ("spec_sync", "rocq", "wp_replay", "mutants", "compcert_cert"):
        assert master["pillars"][pillar]["status"] == "passed"

    sums = check_spec_sync.verify_sha256sums(CASE_DIR)
    assert sums["status"] == "passed"
    assert sums["verified_files"] >= 30
