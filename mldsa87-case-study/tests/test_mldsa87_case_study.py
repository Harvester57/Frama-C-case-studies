"""Host verification, 4-way sync, Rocq/ACSL/C99 hygiene, and report-audit tests for mldsa87-case-study."""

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

EXPECTED_KAT_BUILD_IDS = {
    "x86_64_ccomp",
    "x86_64_gcc",
    "x86_64_clang",
    "aarch64_ccomp",
    "aarch64_gcc",
    "riscv64_ccomp",
    "riscv64_gcc",
}

EXPECTED_MUTANT_IDS = {
    "mut_mont_qinv",
    "mut_zeta_table",
    "mut_decompose_corner",
    "mut_hint_drop_set",
    "mut_eta2_strict_bypass",
    "mut_mat_vec_mul_drop_term",
    "mut_z_norm_bound",
    "mut_verify_bypass_hint",
}

EXPECTED_WP_TUS = [
    "c/mldsa87_ntt.c",
    "c/mldsa87_codec.c",
    "c/mldsa87_keygen.c",
    "c/mldsa87_sign.c",
]


def strip_rocq_comments(src: str) -> str:
    """Strip nested Rocq (* ... *) comments while respecting string literals."""
    out: list[str] = []
    i, depth, in_str, n = 0, 0, False, len(src)
    while i < n:
        ch = src[i]
        if depth == 0 and ch == '"':
            if in_str and i + 1 < n and src[i + 1] == '"':
                out.append('""')
                i += 2
                continue
            in_str = not in_str
            out.append(ch)
            i += 1
        elif not in_str and i + 1 < n and ch == "(" and src[i + 1] == "*":
            depth += 1
            i += 2
        elif not in_str and i + 1 < n and ch == "*" and src[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(ch)
            i += 1
    return "".join(out)


def strip_c_comments(src: str) -> str:
    no_block = re.sub(r"/\*.*?\*/", "", src, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", "", no_block)


@pytest.mark.unit
def test_acvp_manifest_linked_sha3_kdf_and_galois() -> None:
    acvp = check_spec_sync.verify_acvp_manifest(CASE_DIR)
    assert acvp["upstream_repo"] == "usnistgov/ACVP-Server"
    assert acvp["upstream_commit"] == "3adf0837732eab0f801b387692b2db2166687208"
    assert acvp["parameter_set"] == "ML-DSA-87"
    assert acvp["source_files_pinned"] == 6
    assert acvp["linked_sha3_kdf_files_verified"] == 4
    assert acvp["galois_cryptol_files_verified"] == 5
    assert acvp["vectors_total"] == 24
    assert acvp["breakdown"] == {
        "keyGen": 4,
        "sigGen_det": 4,
        "sigGen_hedged": 2,
        "sigGen_external_mu": 2,
        "sigVer_valid": 4,
        "sigVer_invalid": 8,
    }


@pytest.mark.unit
def test_four_way_fips204_acsl_c_rocq_sync() -> None:
    sync = check_spec_sync.audit_four_way_sync(CASE_DIR)
    assert sync["status"] == "passed"
    assert sync["c_macros_matched"] == 48
    assert sync["rocq_scalars_matched"] == 26
    assert sync["zetas_std_matched"] == 256
    assert sync["zetas_mont_matched"] == 256
    assert sync["acsl_zetas_mont_matched"] == 256
    assert sync["certc_zetas_mont_matched"] == 256
    assert sync["kat_harness_vectors_matched"] == 24


@pytest.mark.unit
def test_python_fips204_evaluator_and_arith_bounds() -> None:
    acvp = check_spec_sync.verify_acvp_manifest(CASE_DIR)
    ev = check_spec_sync.eval_fips204_against_manifest(acvp["_manifest"])
    assert ev["keyGen_passed"] == 4
    assert ev["sigGen_det_passed"] == 4
    assert ev["sigGen_hedged_passed"] == 2
    assert ev["sigGen_external_mu_passed"] == 2
    assert ev["sigVer_valid_passed"] == 4
    assert ev["sigVer_invalid_passed"] == 8
    assert ev["total_vectors_passed"] == 24
    assert ev["max_kappa_sigGen_det"] > 0
    assert ev["roundtrip_and_strict_reject_verified"] is True
    assert ev["montgomery_ntt_parity_verified"] is True

    bounds = check_spec_sync.verify_arith_bounds()
    assert bounds["power2round_exhaustive_points"] == 8380417
    assert bounds["decompose_exhaustive_points"] == 8380417
    assert bounds["reduce32_samples_verified"] > 0
    assert bounds["montgomery_qinv_u32"] == 58728449
    assert bounds["montgomery_r_mod_q"] == 4193792
    assert bounds["montgomery_r_centered"] == -4186625
    assert bounds["montgomery_r2_mod_q"] == 2365951
    assert bounds["f_invntt_std"] == 8347681
    assert bounds["f_invntt_mont"] == 16382
    assert bounds["f_invntt_r2"] == 41978
    assert bounds["zetas_count"] == 256
    assert bounds["zetas_mont_centered_verified"] is True
    assert bounds["make_use_hint_identities_verified"] is True


@pytest.mark.unit
def test_rocq_source_hygiene() -> None:
    rocq_dir = CASE_DIR / "rocq"
    v_files = sorted(rocq_dir.glob("*.v"))
    assert len(v_files) == 6

    dune_text = (rocq_dir / "dune").read_text(encoding="utf-8")
    assert "-w +deprecated,-deprecated-transitive-library-file" in dune_text
    assert "(theories Stdlib Flocq compcert Sha3KdfVerified)" in dune_text
    for bad_flag in ("-type-in-type", "-impredicative-set", "-indices-matter", "-nois", "-bypass-qed"):
        assert bad_flag not in dune_text

    audit_stripped = strip_rocq_comments((rocq_dir / "Audit.v").read_text(encoding="utf-8"))
    audited_theorems = re.findall(r"\bPrint\s+Assumptions\s+([A-Za-z0-9_'.]+)\s*\.", audit_stripped)
    assert len(audited_theorems) == 68
    assert len(set(audited_theorems)) == len(audited_theorems), "Duplicate Print Assumptions in Audit.v"

    for ext in (".lia.cache", ".nia.cache", ".nra.cache"):
        assert list(CASE_DIR.rglob(f"*{ext}")) == []

    always_forbidden = re.compile(
        r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures|admit|Abort|Admit\s+Obligations|bypass_check)\b"
    )
    unset_checking_re = re.compile(r"\bUnset\s+[A-Za-z0-9_\s]*Checking\b")
    sec_stmt = re.compile(r"\b(Section|End|Variable|Variables|Hypothesis|Hypotheses)\b")

    declared_theorems: list[str] = []
    for vf in v_files:
        raw = vf.read_bytes()
        assert b"\r\n" not in raw, f"CRLF detected in {vf.name}"
        stripped = strip_rocq_comments(raw.decode("utf-8"))
        m = always_forbidden.search(stripped)
        assert m is None, f"Forbidden Rocq declaration '{m.group(1)}' in {vf.name}"
        assert unset_checking_re.search(stripped) is None, f"Forbidden Unset *Checking in {vf.name}"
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
        if vf.name != "Audit.v":
            for tm in re.finditer(r"^\s*Theorem\s+([A-Za-z0-9_']+)\b", stripped, re.MULTILINE):
                declared_theorems.append(tm.group(1))

    assert set(declared_theorems) == set(audited_theorems)


@pytest.mark.unit
def test_authored_and_report_files_lf_and_no_emojis() -> None:
    tracked_globs = [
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
        "reference/NIST_FIPS204_ACVP_MANIFEST.json",
        "reference/galois_mldsa_cryptol/*",
        "reports/*.json",
        "reports/certs/*",
    ]
    checked = 0
    for pat in tracked_globs:
        for p in sorted(CASE_DIR.glob(pat)):
            if not p.is_file():
                continue
            raw = p.read_bytes()
            assert b"\r\n" not in raw, f"CRLF line ending in {p.relative_to(CASE_DIR)}"
            text = raw.decode("utf-8")
            assert EMOJI_RE.search(text) is None, f"Emoji detected in {p.relative_to(CASE_DIR)}"
            checked += 1
    assert checked >= 40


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
        "mldsa87_ntt_spec.h",
        "mldsa87_codec_spec.h",
        "mldsa87_keygen_spec.h",
        "mldsa87_sign_spec.h",
    )
    forbidden_acsl = re.compile(r"\b(axiom|axiomatic|admit|lemma)\b")

    for c_path in sorted((CASE_DIR / "c").glob("*.[ch]")):
        src_text = c_path.read_text(encoding="utf-8")
        blocks = acsl_block_re.findall(src_text)
        if c_path.name in spec_headers:
            assert len(blocks) > 0, f"No ACSL annotation blocks found in {c_path.name}"
        for blk in blocks:
            assert "/*" not in blk, f"Nested C comment inside ACSL block in {c_path.name}"
            no_line_comments = re.sub(r"//[^\n]*", "", blk)
            m = forbidden_acsl.search(no_line_comments)
            assert m is None, f"Forbidden ACSL keyword '{m.group(1)}' found in {c_path.name}"

        code_only = strip_c_comments(src_text)
        assert "__uint128_t" not in code_only, f"Forbidden __uint128_t in {c_path.name}"
        assert "__int128" not in code_only, f"Forbidden __int128 in {c_path.name}"


@pytest.mark.unit
def test_mutant_anchors_unique() -> None:
    statuses = run_mutants.check_anchors(CASE_DIR / "c", require_all=True)
    assert len(statuses) == 8
    assert set(statuses.keys()) == EXPECTED_MUTANT_IDS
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
        "smoke_log_text",
        "Terminating",
        "Unreachable",
    ):
        assert token in script, f"Missing WP hardening token {token!r} in run_wp_replay.sh"


@pytest.mark.unit
def test_offline_reports_and_cross_replay_verdicts() -> None:
    spec_sync = json.loads((REPORTS_DIR / "spec_sync_report.json").read_text(encoding="utf-8"))
    assert spec_sync["status"] == "passed"
    assert "sha256sums_verified" not in spec_sync
    assert spec_sync["acvp_manifest"]["source_files_pinned"] == 6
    assert spec_sync["acvp_manifest"]["linked_sha3_kdf_files_verified"] == 4
    assert spec_sync["acvp_manifest"]["galois_cryptol_files_verified"] == 5
    assert spec_sync["acvp_manifest"]["vectors_total"] == 24
    assert spec_sync["python_fips204_evaluator"]["total_vectors_passed"] == 24
    assert spec_sync["four_way_sync"]["status"] == "passed"
    assert spec_sync["four_way_sync"]["c_macros_matched"] == 48
    assert spec_sync["four_way_sync"]["rocq_scalars_matched"] == 26
    assert spec_sync["four_way_sync"]["certc_zetas_mont_matched"] == 256
    assert spec_sync["four_way_sync"]["kat_harness_vectors_matched"] == 24

    rocq = json.loads((REPORTS_DIR / "rocq_report.json").read_text(encoding="utf-8"))
    assert rocq["status"] == "passed"
    assert rocq["admitted_count"] == 0
    assert rocq["custom_axiom_count"] == 0
    assert rocq["all_closed_under_global_context"] is True
    assert rocq["negative_witness_count"] == 10
    assert rocq["theorems_audited"] == 68

    wp = json.loads((REPORTS_DIR / "wp_replay_report.json").read_text(encoding="utf-8"))
    assert wp["status"] == "passed"
    assert wp["tool"] == "frama-c-verified"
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
    assert [tu["file"] for tu in wp["translation_units"]] == EXPECTED_WP_TUS

    wp_up = json.loads((REPORTS_DIR / "wp_upstream_cross_replay_report.json").read_text(encoding="utf-8"))
    assert wp_up["status"] == "passed"
    assert wp_up["tool"] == "frama-c"
    assert wp_up["tool"] != wp["tool"]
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
    assert [tu["file"] for tu in wp_up["translation_units"]] == EXPECTED_WP_TUS

    for tu, tu_up in zip(wp["translation_units"], wp_up["translation_units"], strict=True):
        assert tu["file"] == tu_up["file"]
        for cur in (tu, tu_up):
            assert cur["status"] == "passed"
            assert cur["unsound_diagnostic_count"] == 0
            assert cur["smoke_tests"]["enabled"] is True
            assert cur["smoke_tests"]["status"] == "passed"
            assert cur["smoke_tests"]["smoke_goals_failed"] == 0
            pc = cur["prover_counts"]
            assert sum(pc.values()) == cur["log_total"]
            assert cur["log_total"] - cur["goals_total_json"] == pc.get("Terminating", 0) + pc.get("Unreachable", 0)
        assert tu["goals_total_json"] == tu_up["goals_total_json"]
        assert tu["goals_valid_json"] == tu_up["goals_valid_json"]
        assert tu["log_proved"] == tu_up["log_proved"]
        assert tu["log_total"] == tu_up["log_total"]
        assert tu["smoke_tests"]["smoke_goals_total"] == tu_up["smoke_tests"]["smoke_goals_total"]
        assert tu["smoke_tests"]["smoke_goals_passed"] == tu_up["smoke_tests"]["smoke_goals_passed"]

    mut = json.loads((REPORTS_DIR / "mutants_report.json").read_text(encoding="utf-8"))
    assert mut["status"] == "passed"
    assert mut["canonical_mlw_overlaid"] == 12
    assert mut["mutants_total"] == 8
    assert mut["wp_rejected_count"] == 8
    assert mut["kat_rejected_count"] == 8
    assert {m["mutant_id"] for m in mut["mutants"]} == EXPECTED_MUTANT_IDS
    for m in mut["mutants"]:
        assert m["wp_baseline_passed"] is True
        assert m["wp_clean_invocation"] is True
        assert m["wp_goals_total"] > 0
        assert m["wp_non_valid_count"] > 0
        assert m["wp_rejected"] is True
        assert m["kat_compiled"] is True
        assert m["kat_rejected"] is True

    cc = json.loads((REPORTS_DIR / "compcert_cert_report.json").read_text(encoding="utf-8"))
    assert cc["status"] == "passed"
    assert cc["kat_matrix_total"] == 7
    assert cc["kat_matrix_passed"] == 7
    assert cc["kat_digest_parity"] is True
    assert cc["kat_reference_digest"] is not None
    assert len(cc["kat_reference_digest"]) == 64
    assert {b["id"] for b in cc["kat_builds"]} == EXPECTED_KAT_BUILD_IDS
    assert {b["target"] for b in cc["kat_builds"]} == {"x86_64-linux", "aarch64-linux", "riscv64-linux"}
    for b in cc["kat_builds"]:
        assert b["compiled"] is True
        assert b["elf_verified"] is True
        assert b["exit_code"] == 0
        assert b["passed"] is True
        assert b["kat_digest"] == cc["kat_reference_digest"]

    assert cc["fc_certc_total"] == 3
    assert cc["fc_certc_passed"] == 3
    assert cc["fc_certc_parity"] is True
    expected_harness_sha = check_spec_sync.sha256_file(CASE_DIR / "c" / "mldsa87_certc_harness.c")
    cert_digests: set[str] = set()
    cert_targets: set[str] = set()
    for run in cc["fc_certc_runs"]:
        assert run["status"] == "certified"
        assert run["bridge_status"] == "ok"
        assert run["ub_and_spec_gate_passed"] is True
        assert run["alarms_total"] == 0
        assert run["alarms_valid"] == 0
        assert run["alarms_unproved"] == 0
        assert run["elf_arch_verified"] is True
        assert run["functions_checked"] > 0
        assert run["passed"] is True
        cert_json_path = CASE_DIR / run["cert_json"]
        cert_html_path = CASE_DIR / run["cert_html"]
        assert cert_json_path.is_file()
        assert cert_html_path.is_file()

        cert_doc = json.loads(cert_json_path.read_text(encoding="utf-8"))
        assert cert_doc["status"] == "certified"
        assert cert_doc["source"]["sha256"] == expected_harness_sha
        ub_gate = cert_doc["framac_verification"]["ub_and_spec_gate"]
        assert ub_gate["gate_passed"] is True
        assert ub_gate["alarms_total"] == 0
        assert ub_gate["alarms_valid"] == 0
        assert ub_gate["alarms_unproved"] == 0
        assert ub_gate["acsl_unproved"] == 0
        assert ub_gate["wp_proofcheck_ok"] is True
        assert cert_doc["bridge_validation"]["status"] == "ok"
        assert cert_doc["compcert_compilation"]["elf_arch_verified"] is True
        cert_targets.add(run["target"])
        cert_digests.add(run["digest"])
    assert cert_targets == {"x86_64-linux", "aarch64-linux", "riscv64-linux"}
    assert len(cert_digests) == 1

    master = json.loads((REPORTS_DIR / "mldsa87_case_study_report.json").read_text(encoding="utf-8"))
    assert master["status"] == "passed"
    standalone = {
        "spec_sync": spec_sync,
        "rocq": rocq,
        "wp_replay": wp,
        "mutants": mut,
        "compcert_cert": cc,
    }
    for pillar, standalone_doc in standalone.items():
        assert master["pillars"][pillar] == standalone_doc

    sums_data = json.loads((REPORTS_DIR / "SHA256SUMS.json").read_text(encoding="utf-8"))
    assert sums_data["file_count"] == len(sums_data["files"])
    for must_pin in (
        "README.md",
        "tests/test_mldsa87_case_study.py",
        "reports/wp_upstream_cross_replay_report.json",
        "reports/mldsa87_case_study_report.json",
        "reports/certs/mldsa87_certc_x86_64_linux.cert.json",
        "reports/certs/mldsa87_certc_aarch64_linux.cert.json",
        "reports/certs/mldsa87_certc_riscv64_linux.cert.json",
    ):
        assert must_pin in sums_data["files"], f"{must_pin} missing from SHA256SUMS.json"

    sums = check_spec_sync.verify_sha256sums(CASE_DIR)
    assert sums["status"] == "passed"
    assert sums["verified_files"] == sums_data["file_count"]
