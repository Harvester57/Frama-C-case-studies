"""Verification, manifest integrity, helper, hygiene, and report-audit tests for Wycheproof & ACVP HKDF conformance."""

from __future__ import annotations

import importlib.util
import json
import pathlib
import re
import sys
from types import ModuleType
from typing import Any

import pytest

CONFORMANCE_DIR = pathlib.Path(__file__).resolve().parent.parent
REPO_ROOT = CONFORMANCE_DIR.parent
SCRIPTS_DIR = CONFORMANCE_DIR / "scripts"
REPORTS_DIR = CONFORMANCE_DIR / "reports"
CACHE_DIR = CONFORMANCE_DIR / "corpus_cache"
MANIFEST_PATH = CONFORMANCE_DIR / "WYCHEPROOF_HKDF_MANIFEST.json"
REPORT_PATH = REPORTS_DIR / "wycheproof_hkdf_report.json"

EMOJI_RE = re.compile(
    "[\U0001f300-\U0001f9ff\U0001fa00-\U0001faff\U00002600-\U000027bf]",
    flags=re.UNICODE,
)


def _load_script(name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"wycheproof_hkdf_{name}", SCRIPTS_DIR / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


run_wp = _load_script("run_wycheproof_hkdf")
run_docker_wp = _load_script("run_docker_wycheproof_hkdf")


@pytest.mark.unit
def test_wycheproof_hkdf_manifest_schema_and_fail_closed(tmp_path: pathlib.Path) -> None:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    assert manifest["schema_version"] == "1.0"
    assert manifest["upstream_wycheproof"]["repo"] == "C2SP/wycheproof"
    assert manifest["upstream_wycheproof"]["commit_sha"] == "cb2308fa39a7451e03405ef4796d62dc9924d82d"
    assert manifest["upstream_acvp_server"]["repo"] == "usnistgov/ACVP-Server"
    assert manifest["upstream_acvp_server"]["tag"] == "v1.1.0.44"
    assert manifest["upstream_acvp_server"]["commit_sha"] == "c719d09ba78c58c8a2083f0967c23fafb2e088bc"

    assert len(manifest["wycheproof_suites"]) == 12
    assert sum(s["test_cases"] for s in manifest["wycheproof_suites"]) == 2153
    for s in manifest["wycheproof_suites"]:
        assert isinstance(s["bytes"], int) and s["bytes"] > 0
        assert re.fullmatch(r"[0-9a-f]{64}", s["sha256"]) is not None

    assert len(manifest["acvp_hkdf_suites"]) == 3
    assert sum(s["test_cases"] for s in manifest["acvp_hkdf_suites"]) == 3250
    for s in manifest["acvp_hkdf_suites"]:
        assert set(s["files"].keys()) == {"prompt.json", "expectedResults.json"}
        for fmeta in s["files"].values():
            assert isinstance(fmeta["bytes"], int) and fmeta["bytes"] > 0
            assert re.fullmatch(r"[0-9a-f]{64}", fmeta["sha256"]) is not None

    # Always test fail-closed verification + tamper rejection on a clean CI clone via tmp_path
    syn_cache = tmp_path / "cache"
    wp_file = syn_cache / "wycheproof" / "syn_wp.json"
    p_file = syn_cache / "acvp_hkdf" / "SYN-HKDF" / "prompt.json"
    e_file = syn_cache / "acvp_hkdf" / "SYN-HKDF" / "expectedResults.json"
    wp_file.parent.mkdir(parents=True, exist_ok=True)
    p_file.parent.mkdir(parents=True, exist_ok=True)
    wp_bytes = b'{"numberOfTests":0,"testGroups":[]}\n'
    p_bytes = b'{"testGroups":[]}\n'
    e_bytes = b'{"testGroups":[]}\n'
    wp_file.write_bytes(wp_bytes)
    p_file.write_bytes(p_bytes)
    e_file.write_bytes(e_bytes)

    syn_manifest: dict[str, Any] = {
        "schema_version": "1.0",
        "wycheproof_suites": [
            {
                "suite_id": "SYN-WP",
                "filename": "syn_wp.json",
                "bytes": len(wp_bytes),
                "sha256": run_wp.sha256_file(wp_file),
            }
        ],
        "acvp_hkdf_suites": [
            {
                "suite_id": "SYN-HKDF",
                "files": {
                    "prompt.json": {"bytes": len(p_bytes), "sha256": run_wp.sha256_file(p_file)},
                    "expectedResults.json": {"bytes": len(e_bytes), "sha256": run_wp.sha256_file(e_file)},
                },
            }
        ],
    }
    syn_mpath = tmp_path / "manifest.json"
    syn_mpath.write_text(json.dumps(syn_manifest), encoding="utf-8")
    _, syn_sha, syn_info = run_wp.verify_manifest_fail_closed(syn_mpath, syn_cache)
    assert syn_info["status"] == "passed"
    assert len(syn_sha) == 64
    assert syn_info["verified_wycheproof_files"] == 1
    assert syn_info["verified_acvp_hkdf_files"] == 2

    syn_manifest["wycheproof_suites"][0]["sha256"] = "0" * 64
    tampered_wp = tmp_path / "tampered_wp.json"
    tampered_wp.write_text(json.dumps(syn_manifest), encoding="utf-8")
    with pytest.raises(RuntimeError, match="Fail-closed manifest integrity mismatch"):
        run_wp.verify_manifest_fail_closed(tampered_wp, syn_cache)

    # When local corpus_cache is populated, verify all 18 pinned upstream files fail-closed
    if (CACHE_DIR / "wycheproof").is_dir() and (CACHE_DIR / "acvp_hkdf").is_dir():
        _, real_sha, real_info = run_wp.verify_manifest_fail_closed(MANIFEST_PATH, CACHE_DIR)
        assert real_info["status"] == "passed"
        assert len(real_sha) == 64
        assert real_info["verified_wycheproof_files"] == 12
        assert real_info["verified_acvp_hkdf_files"] == 6


@pytest.mark.unit
def test_kdf_framing_helpers_and_suite_recorder() -> None:
    fi = run_wp.build_sp800_56c_fixed_info(
        pattern="uPartyInfo||vPartyInfo||l",
        encoding="concatenation",
        party_u={"partyId": "aa11", "ephemeralData": "bb22"},
        party_v={"partyId": "cc33"},
        l_bits=1024,
        kdf_param={},
    )
    assert fi == bytes.fromhex("aa11bb22cc3300000400")

    label_hex = run_wp.build_tls13_hkdf_label(48, "derived", "ab" * 48)
    expected_prefix = "0030" + "0d" + b"tls13 derived".hex() + "30" + ("ab" * 48)
    assert label_hex == expected_prefix

    rec = run_wp.SuiteRecorder(
        suite_id="UNIT-WP-SUITE",
        source="unit",
        family="unit",
        case_study="unit",
        runner="unit",
        total_upstream_groups=1,
        total_upstream_vectors=3,
    )
    rec.record_pass(0, 1, "ok")
    rec.record_skip("out_of_scope", 1)
    with pytest.raises(AssertionError, match="ZERO-UNACCOUNTED-VECTORS VIOLATION"):
        rec.finalize()

    rec.record_fail(
        0,
        3,
        expected="OK 1",
        actual="OK 0",
        detail="synthetic failure",
        flags=["FlagA"],
        comment="synthetic comment",
    )
    out = rec.finalize()
    assert out["unaccounted_vectors"] == 0
    assert out["executed_passed"] == 1
    assert out["executed_failed"] == 1
    assert out["skipped_total"] == 1
    assert len(out["failures"]) == 1
    assert out["failures"][0]["suite"] == "UNIT-WP-SUITE"
    assert out["failures"][0]["flags"] == ["FlagA"]
    assert out["failures"][0]["comment"] == "synthetic comment"


@pytest.mark.unit
def test_docker_orchestrator_hygiene_no_bind_mounts_and_network_none(tmp_path: pathlib.Path) -> None:
    src = (SCRIPTS_DIR / "run_docker_wycheproof_hkdf.py").read_text(encoding="utf-8")
    assert "--network=none" in src
    assert "timeout" in src
    assert "-k" in src
    assert "docker" in src and "cp" in src
    assert "acvp-wp-hkdf-" in src
    assert re.search(r'["\']-v["\']|--volume', src) is None

    # Validate iter_files_to_stage on a synthetic repo layout (CI-safe without corpus_cache/)
    for rel in run_docker_wp.COPY_SUBPATHS:
        target = tmp_path / rel
        if rel.endswith((".json", ".py")):
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text("{}\n", encoding="utf-8")
        else:
            target.mkdir(parents=True, exist_ok=True)
            (target / "placeholder.txt").write_text("ok\n", encoding="utf-8")
    staged = run_docker_wp.iter_files_to_stage(tmp_path)
    arcnames = {arc for _, arc in staged}
    assert "work/acvp-conformance/WYCHEPROOF_HKDF_MANIFEST.json" in arcnames
    assert "work/acvp-conformance/scripts/run_wycheproof_hkdf.py" in arcnames


@pytest.mark.unit
def test_wycheproof_hkdf_files_lf_and_no_emojis() -> None:
    files = [
        MANIFEST_PATH,
        CONFORMANCE_DIR / "c" / "acvp_runner_sha3_kdf.c",
        CONFORMANCE_DIR / "c" / "acvp_runner_p384.c",
        CONFORMANCE_DIR / "c" / "acvp_runner_mldsa87.c",
        SCRIPTS_DIR / "fetch_wycheproof_hkdf_corpus.py",
        SCRIPTS_DIR / "run_wycheproof_hkdf.py",
        SCRIPTS_DIR / "run_docker_wycheproof_hkdf.py",
        CONFORMANCE_DIR / "tests" / "test_wycheproof_hkdf.py",
        REPORT_PATH,
    ]
    for p in files:
        assert p.is_file(), f"Missing expected file: {p}"
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF line ending in {p.relative_to(CONFORMANCE_DIR)}"
        text = raw.decode("utf-8")
        assert EMOJI_RE.search(text) is None, f"Emoji detected in {p.relative_to(CONFORMANCE_DIR)}"


@pytest.mark.unit
def test_wycheproof_hkdf_report_zero_failures_and_compcert_parity() -> None:
    assert REPORT_PATH.is_file(), f"Missing generated Wycheproof/HKDF report: {REPORT_PATH}"
    report: dict[str, Any] = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))

    assert report["status"] == "passed"
    assert report["manifest_verification"]["status"] == "passed"
    assert report["manifest_verification"]["verified_wycheproof_files"] == 12
    assert report["manifest_verification"]["verified_acvp_hkdf_files"] == 6
    assert report["manifest_verification"]["manifest_sha256"] == run_wp.sha256_file(MANIFEST_PATH)

    assert report["upstream_provenance"]["wycheproof"]["commit_sha"] == "cb2308fa39a7451e03405ef4796d62dc9924d82d"
    assert report["upstream_provenance"]["acvp_server"]["tag"] == "v1.1.0.44"

    summary = report["summary"]
    assert summary["total_suites"] == 15
    assert summary["wycheproof_suites"] == 12
    assert summary["acvp_hkdf_suites"] == 3
    assert summary["total_failed"] == 0
    assert summary["total_unaccounted"] == 0
    assert summary["total_executed"] == summary["total_passed"]
    assert summary["total_executed"] + summary["total_skipped"] == summary["total_upstream_vectors"]
    assert summary["all_toolchains_bit_exact_parity"] is True

    expected_manifest_vectors = sum(s["test_cases"] for s in manifest["wycheproof_suites"]) + sum(
        s["test_cases"] for s in manifest["acvp_hkdf_suites"]
    )
    assert summary["total_upstream_vectors"] == expected_manifest_vectors == 5403
    assert summary["total_executed"] == 2367
    assert summary["total_passed"] == 2367
    assert summary["total_skipped"] == 3036

    # Verify honest compiler metadata and 5/5 ELF verification for both toolchains
    toolchains = report["environment"]["toolchains"]
    for tid in ("gcc_asan_ubsan", "compcert_x86_64"):
        tc = toolchains[tid]
        assert tc["compiler_version"]
        assert len(tc["binaries"]) == 5
        for binfo in tc["binaries"].values():
            assert binfo["elf_verified"] is True
            assert len(binfo["binary_sha256"]) == 64
    assert "gcc" in toolchains["gcc_asan_ubsan"]["compiler_version"].lower()
    assert "compcert" in toolchains["compcert_x86_64"]["compiler_version"].lower()

    # Verify bit-exact GCC-ASan/UBSan vs CompCert parity across all 15 suites
    parity = report["compcert_parity"]
    assert parity["reference_toolchain"] == "gcc_asan_ubsan"
    assert parity["target_toolchain"] == "compcert_x86_64"
    assert parity["suites_compared"] == 15
    assert parity["suites_bit_exact"] == 15
    assert parity["all_bit_exact"] is True
    assert parity["reference_overall_verdict_digest"] == parity["target_overall_verdict_digest"]
    assert parity["reference_overall_verdict_digest"] == summary["overall_verdict_digest"]
    for entry in parity["per_suite"]:
        assert entry["executed_passed_match"] is True
        assert entry["executed_failed_match"] is True
        assert entry["skipped_by_reason_match"] is True
        assert entry["verdict_digest_match"] is True
        assert entry["bit_exact"] is True

    # Per-suite exact zero-failure, zero-unaccounted, and coverage checks
    suites_by_id = {s["suite_id"]: s for s in report["suites"]}
    assert len(suites_by_id) == 15
    for s in report["suites"]:
        assert s["executed_failed"] == 0, f"Unexpected failure in {s['suite_id']}: {s['failures']}"
        assert s["failures"] == []
        assert s["unaccounted_vectors"] == 0
        assert (
            s["executed_passed"] + s["executed_failed"] + sum(s["skipped_by_reason"].values())
            == s["total_upstream_vectors"]
        )
        assert len(s["verdict_digest"]) == 64
        assert s["compcert_x86_64_parity"]["bit_exact"] is True
        assert s["compcert_x86_64_parity"]["verdict_digest"] == s["verdict_digest"]

    expected_executed = {
        "Wycheproof-AES-GCM": 105,
        "Wycheproof-HKDF-SHA-384": 83,
        "Wycheproof-HMAC-SHA-384": 174,
        "Wycheproof-ECDSA-P384-SHA384-P1363": 280,
        "Wycheproof-ECDSA-P384-SHAKE256-P1363": 314,
        "Wycheproof-ML-KEM-1024": 202,
        "Wycheproof-ML-KEM-1024-KeyGen-Seed": 100,
        "Wycheproof-ML-KEM-1024-Encaps": 269,
        "Wycheproof-ML-KEM-1024-SemiExpanded-Decaps": 9,
        "Wycheproof-ML-DSA-87-Verify": 241,
        "Wycheproof-ML-DSA-87-Sign-Seed": 96,
        "Wycheproof-ML-DSA-87-Sign-NoSeed": 69,
        "KDA-HKDF-Sp800-56Cr1": 100,
        "KDA-HKDF-Sp800-56Cr2": 200,
        "TLS-v1.3-KDF-RFC8446": 125,
    }
    for sid, cnt in expected_executed.items():
        assert suites_by_id[sid]["executed_passed"] == cnt, f"Unexpected count for {sid}"
    assert suites_by_id["Wycheproof-AES-GCM"]["skipped_by_reason"] == {
        "keylen_out_of_scope_128": 108,
        "keylen_out_of_scope_192": 103,
    }
    assert suites_by_id["TLS-v1.3-KDF-RFC8446"]["skipped_by_reason"] == {
        "hmac_alg_out_of_scope_SHA2-256": 125,
    }
