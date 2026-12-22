"""Host verification, 4-way sync, Rocq/ACSL/C99 hygiene, and report-audit tests for aes256-gcm-case-study."""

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
def test_manifest_provenance_and_sibling_pins() -> None:
    manifest, info = check_spec_sync.verify_manifest(CASE_DIR)
    assert info["acvp_commit"] == "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
    assert info["acvp_raw_source_files_pinned"] == 7
    assert info["sibling_manifests_verified"] == 2
    assert info["tls13_cs6_keys_verified"] is True
    assert info["vector_counts"] == {
        "aes256_block_vectors": 8,
        "gcm_seal_vectors": 13,
        "gcm_open_vectors": 7,
        "tls13_record_vectors": 6,
        "total": 34,
    }
    assert manifest["case_study"] == "aes256-gcm-case-study"


@pytest.mark.unit
def test_python_evaluator_aes256_gf128_gcm_tls13() -> None:
    sbox = check_spec_sync.verify_sbox_algebraic()
    assert sbox["sbox_algebraic_matched"] == 256
    assert sbox["inv_sbox_algebraic_matched"] == 256
    assert sbox["gfinv_checked"] == 256
    assert sbox["bijection_verified"] is True

    gf128 = check_spec_sync.verify_gf128_equivalence()
    assert gf128["special_pairs_checked"] == 121
    assert gf128["prng_triples_checked"] == 64
    assert gf128["total_gf128_mul_checks"] == 185
    assert gf128["algebraic_laws_verified"] == [
        "identity",
        "zero",
        "commutativity",
        "associativity",
        "distributivity",
    ]

    manifest, _ = check_spec_sync.verify_manifest(CASE_DIR)
    ev = check_spec_sync.eval_manifest_vectors(manifest)
    assert ev["aes256_block_vectors_passed"] == 8
    assert ev["gcm_seal_vectors_passed"] == 13
    assert ev["gcm_non96_iv_vectors_passed"] == 4
    assert ev["gcm_inc32_wraparound_verified"] is True
    assert ev["gcm_open_valid_passed"] == 3
    assert ev["gcm_open_rejections_passed"] == 4
    assert ev["tls13_valid_records_passed"] == 4
    assert ev["tls13_rejections_passed"] == 2


@pytest.mark.unit
def test_four_way_spec_sync() -> None:
    sync = check_spec_sync.audit_four_way_sync(CASE_DIR, allow_partial=False)
    assert sync["status"] == "passed"
    assert sync["types_header_macros_matched"] == {
        "AES256_KEY_BYTES": 32,
        "AES256_BLOCK_BYTES": 16,
        "AES256_ROUNDS": 14,
        "AES256_RK_WORDS": 60,
        "GCM_IV96_BYTES": 12,
        "GCM_TAG_BYTES": 16,
        "GCM_MAX_AAD_BYTES": 16385,
        "GCM_MAX_PT_BYTES": 16385,
        "GCM_MAX_IV_BYTES": 1024,
        "GCM_GF128_R_HI": 0xE100000000000000,
        "TLS13_RECORD_AAD_BYTES": 5,
        "TLS13_CONTENT_TYPE_APPDATA": 0x17,
        "TLS13_LEGACY_VER_HI": 0x03,
        "TLS13_LEGACY_VER_LO": 0x03,
        "TLS13_CIPHER_AES_256_GCM_SHA384": 0x1302,
        "TLS13_MAX_PLAINTEXT_BYTES": 16384,
        "TLS13_MAX_INNER_PLAINTEXT_BYTES": 16385,
        "TLS13_MAX_CIPHERTEXT_BYTES": 16640,
    }
    assert sync["rocq_tls13_limits_verified"] is True
    assert sync["harness_vectors_synced"]["kat_harness_arrays_verified"] >= 193
    assert sync["harness_vectors_synced"]["certc_harness_arrays_verified"] == 17
    assert len(sync["c_sbox_synced"]) >= 1
    assert len(sync["c_invsbox_synced"]) >= 1
    assert len(sync["c_rcon_synced"]) >= 1
    assert len(sync["c_gf128_r_synced"]) >= 1
    assert len(sync["acsl_sbox_synced"]) >= 1
    assert len(sync["acsl_gf128_r_synced"]) >= 1
    assert len(sync["rocq_sbox_synced"]) >= 1
    assert len(sync["rocq_gf128_r_synced"]) >= 1
    assert sync["zero_uint128_verified"] is True
    assert sync["zero_acsl_axioms_verified"] is True
    assert sync["zero_rocq_admitted_or_axioms_verified"] is True
    assert sync["zero_solver_caches_verified"] is True


@pytest.mark.unit
def test_rocq_source_hygiene() -> None:
    rocq_dir = CASE_DIR / "rocq"
    v_files = sorted(rocq_dir.glob("*.v"))
    assert len(v_files) == 6

    dune_text = (rocq_dir / "dune").read_text(encoding="utf-8")
    assert "(name Aes256GcmVerified)" in dune_text
    assert "(theories Stdlib)" in dune_text

    audit_text = (rocq_dir / "Audit.v").read_text(encoding="utf-8")
    audited_theorems = re.findall(r"^\s*Print Assumptions\s+\S+\.", audit_text, re.MULTILINE)
    assert len(audited_theorems) >= 73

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
        "reference/NIST_SP800_38D_ACVP_MANIFEST.json",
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
    assert checked >= 20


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
    acsl_line_re = re.compile(r"//@([^\n]*)")
    acsl_forbidden_re = re.compile(r"\b(?:axiom|axiomatic|admit)\b")
    spec_headers = (
        "aes256_block_spec.h",
        "ghash_gf128_spec.h",
        "aes256_gcm_spec.h",
        "tls13_record_aead_spec.h",
    )
    for c_path in sorted((CASE_DIR / "c").glob("*.[ch]")):
        src_text = c_path.read_text(encoding="utf-8")
        blocks = acsl_block_re.findall(src_text)
        if c_path.name in spec_headers:
            assert len(blocks) > 0, f"No ACSL annotation blocks found in {c_path.name}"
        for blk in blocks:
            assert "/*" not in blk, f"Nested C comment inside ACSL block in {c_path.name}"
            no_line_comments = re.sub(r"//[^\n]*", "", blk)
            m_bad = acsl_forbidden_re.search(no_line_comments)
            assert m_bad is None, f"Forbidden ACSL '{m_bad.group(0)}' found in {c_path.name}"
        for line_acsl in acsl_line_re.findall(src_text):
            m_bad = acsl_forbidden_re.search(line_acsl)
            assert m_bad is None, f"Forbidden single-line ACSL '{m_bad.group(0)}' found in {c_path.name}"
        code_only = strip_c_comments(src_text)
        assert "__uint128_t" not in code_only, f"Forbidden __uint128_t in {c_path.name}"
        assert "__int128" not in code_only, f"Forbidden __int128 in {c_path.name}"


@pytest.mark.unit
def test_mutant_anchors_unique() -> None:
    run_mutants = _load_script("run_mutants")
    statuses = run_mutants.check_anchors(CASE_DIR / "c", require_all=True)
    assert len(statuses) == 13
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
    assert spec_sync["allow_partial"] is False
    assert spec_sync["sbox_algebraic"]["sbox_algebraic_matched"] == 256
    assert spec_sync["gf128_equivalence"]["total_gf128_mul_checks"] == 185
    assert spec_sync["manifest_provenance"]["acvp_raw_source_files_pinned"] == 7
    assert spec_sync["manifest_provenance"]["sibling_manifests_verified"] == 2
    assert spec_sync["manifest_provenance"]["tls13_cs6_keys_verified"] is True
    assert spec_sync["python_evaluator"]["aes256_block_vectors_passed"] == 8
    assert spec_sync["python_evaluator"]["gcm_seal_vectors_passed"] == 13
    assert spec_sync["python_evaluator"]["gcm_inc32_wraparound_verified"] is True
    assert spec_sync["python_evaluator"]["gcm_open_valid_passed"] == 3
    assert spec_sync["python_evaluator"]["gcm_open_rejections_passed"] == 4
    assert spec_sync["python_evaluator"]["tls13_valid_records_passed"] == 4
    assert spec_sync["python_evaluator"]["tls13_rejections_passed"] == 2
    assert spec_sync["four_way_sync"]["status"] == "passed"

    rocq = json.loads((REPORTS_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert rocq["status"] == "passed"
    assert rocq["admitted_count"] == 0
    assert rocq["custom_axiom_count"] == 0
    assert rocq["all_closed_under_global_context"] is True
    assert rocq["theorems_audited"] == 73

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
    assert mut["mutants_total"] == 13
    assert mut["wp_rejected_count"] == 13
    assert mut["kat_rejected_count"] == 13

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
        assert run["status"] == "certified"
        assert run["bridge_status"] == "ok"
        assert (CASE_DIR / run["cert_json"]).is_file()
        assert (CASE_DIR / run["cert_html"]).is_file()
        assert run["alarms_total"] == 0
        assert run["alarms_valid"] == 0
        assert run["alarms_unproved"] == 0
        assert isinstance(run["certified_eva_functions"], int)
        assert run["certified_eva_functions"] > 0
        assert run["functions_checked"] > 0
        assert run["passed"] is True

    master = json.loads((REPORTS_DIR / "aes256_gcm_case_study_report.json").read_text(encoding="utf-8"))
    assert master["status"] == "passed"
    for pillar in ("spec_sync", "rocq", "wp_replay", "mutants", "compcert_cert"):
        assert master["pillars"][pillar]["status"] == "passed"

    sums = check_spec_sync.verify_sha256sums(CASE_DIR)
    assert sums["status"] == "passed"
    assert sums["verified_files"] >= 25
