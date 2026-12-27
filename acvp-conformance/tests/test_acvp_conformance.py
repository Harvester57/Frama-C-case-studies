"""Verification, manifest integrity, parser, hygiene, and report-audit tests for acvp-conformance."""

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
MANIFEST_PATH = CONFORMANCE_DIR / "ACVP_MANIFEST.json"

EMOJI_RE = re.compile(
    "[\U0001f300-\U0001f9ff\U0001fa00-\U0001faff\U00002600-\U000027bf]",
    flags=re.UNICODE,
)


def _load_script(name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"acvp_conformance_{name}", SCRIPTS_DIR / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


run_acvp = _load_script("run_acvp_conformance")
run_docker = _load_script("run_docker_conformance")


@pytest.mark.unit
def test_manifest_schema_and_fail_closed_verification(tmp_path: pathlib.Path) -> None:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    assert manifest["schema_version"] == "1.0"
    assert manifest["upstream_acvp_server"]["repo"] == "usnistgov/ACVP-Server"
    assert manifest["upstream_acvp_server"]["tag"] == "v1.1.0.44"
    assert manifest["upstream_acvp_server"]["commit_sha"] == "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
    assert len(manifest["acvp_suites"]) == 23
    acvp_file_count = 0
    for suite in manifest["acvp_suites"]:
        assert set(suite["files"].keys()) == {"prompt.json", "expectedResults.json"}
        for fmeta in suite["files"].values():
            assert isinstance(fmeta["bytes"], int) and fmeta["bytes"] > 0
            assert re.fullmatch(r"[0-9a-f]{64}", fmeta["sha256"]) is not None
            acvp_file_count += 1
    assert acvp_file_count == 46
    cavp = manifest["upstream_cavp_gcm"]
    assert re.fullmatch(r"[0-9a-f]{64}", cavp["archive_sha256"]) is not None
    assert set(cavp["files"].keys()) == {"gcmEncryptExtIV256.rsp", "gcmDecrypt256.rsp"}

    # Always test fail-closed verification + tamper rejection on a clean CI clone via tmp_path
    syn_cache = tmp_path / "cache"
    p_path = syn_cache / "acvp" / "SYN-SUITE" / "prompt.json"
    e_path = syn_cache / "acvp" / "SYN-SUITE" / "expectedResults.json"
    c_path = syn_cache / "cavp_gcm" / "syn.rsp"
    p_path.parent.mkdir(parents=True, exist_ok=True)
    c_path.parent.mkdir(parents=True, exist_ok=True)
    p_bytes = b'{"testGroups":[]}\n'
    e_bytes = b'{"testGroups":[]}\n'
    c_bytes = b"# syn\n"
    p_path.write_bytes(p_bytes)
    e_path.write_bytes(e_bytes)
    c_path.write_bytes(c_bytes)
    syn_manifest: dict[str, Any] = {
        "schema_version": "1.0",
        "acvp_suites": [
            {
                "suite_id": "SYN-SUITE",
                "files": {
                    "prompt.json": {"bytes": len(p_bytes), "sha256": run_acvp.sha256_file(p_path)},
                    "expectedResults.json": {"bytes": len(e_bytes), "sha256": run_acvp.sha256_file(e_path)},
                },
            }
        ],
        "upstream_cavp_gcm": {
            "files": {
                "syn.rsp": {"bytes": len(c_bytes), "sha256": run_acvp.sha256_file(c_path)},
            }
        },
    }
    syn_mpath = tmp_path / "manifest.json"
    syn_mpath.write_text(json.dumps(syn_manifest), encoding="utf-8")
    _, syn_sha, syn_info = run_acvp.verify_manifest_fail_closed(syn_mpath, syn_cache)
    assert syn_info["status"] == "passed"
    assert len(syn_sha) == 64

    syn_manifest["acvp_suites"][0]["files"]["prompt.json"]["sha256"] = "0" * 64
    tampered = tmp_path / "tampered_manifest.json"
    tampered.write_text(json.dumps(syn_manifest), encoding="utf-8")
    with pytest.raises(RuntimeError, match="Fail-closed manifest integrity mismatch"):
        run_acvp.verify_manifest_fail_closed(tampered, syn_cache)

    # When local corpus_cache is populated, verify all 48 real pinned upstream files fail-closed
    if (CACHE_DIR / "acvp").is_dir() and (CACHE_DIR / "cavp_gcm").is_dir():
        _, real_sha, real_info = run_acvp.verify_manifest_fail_closed(MANIFEST_PATH, CACHE_DIR)
        assert real_info["status"] == "passed"
        assert len(real_sha) == 64
        assert real_info["verified_acvp_files"] == 46
        assert real_info["verified_cavp_files"] == 2


@pytest.mark.unit
def test_cavp_rsp_parser_exact_counts(tmp_path: pathlib.Path) -> None:
    # Always validate parser semantics against a synthetic fixture (works on clean CI checkout)
    syn_enc = tmp_path / "enc.rsp"
    syn_enc.write_text(
        "[Keylen = 256]\n[IVlen = 96]\n[PTlen = 128]\n[AADlen = 0]\n[Taglen = 128]\n\n"
        "Count = 0\nKey = " + ("00" * 32) + "\nIV = " + ("00" * 12) + "\n"
        "PT = " + ("00" * 16) + "\nAAD = \nCT = " + ("aa" * 16) + "\nTag = " + ("bb" * 16) + "\n",
        encoding="utf-8",
    )
    sg, sv = run_acvp.parse_cavp_gcm_rsp(syn_enc, decrypt=False)
    assert sg == 1 and len(sv) == 1
    assert sv[0].key_len == 256 and sv[0].tag_len == 128 and not sv[0].expect_fail

    syn_dec = tmp_path / "dec.rsp"
    syn_dec.write_text(
        "[Keylen = 256]\n[IVlen = 96]\n[PTlen = 128]\n[AADlen = 0]\n[Taglen = 128]\n\n"
        "Count = 0\nKey = " + ("00" * 32) + "\nIV = " + ("00" * 12) + "\n"
        "CT = " + ("aa" * 16) + "\nAAD = \nTag = " + ("bb" * 16) + "\nFAIL\n",
        encoding="utf-8",
    )
    dg, dv = run_acvp.parse_cavp_gcm_rsp(syn_dec, decrypt=True)
    assert dg == 1 and len(dv) == 1 and dv[0].expect_fail is True

    # When local corpus_cache is populated, verify exact counts of both official NIST CAVP RSP files
    enc_rsp = CACHE_DIR / "cavp_gcm" / "gcmEncryptExtIV256.rsp"
    dec_rsp = CACHE_DIR / "cavp_gcm" / "gcmDecrypt256.rsp"
    if enc_rsp.is_file() and dec_rsp.is_file():
        enc_groups, enc_vecs = run_acvp.parse_cavp_gcm_rsp(enc_rsp, decrypt=False)
        assert enc_groups == 525
        assert len(enc_vecs) == 7875
        assert all(v.key_len == 256 for v in enc_vecs)
        assert all(not v.expect_fail for v in enc_vecs)

        dec_groups, dec_vecs = run_acvp.parse_cavp_gcm_rsp(dec_rsp, decrypt=True)
        assert dec_groups == 525
        assert len(dec_vecs) == 7875
        tag128 = [v for v in dec_vecs if v.tag_len == 128]
        tag_lt128 = [v for v in dec_vecs if v.tag_len < 128]
        assert len(tag128) == 1125
        assert len(tag_lt128) == 6750
        assert any(v.expect_fail for v in tag128)
        assert any(not v.expect_fail for v in tag128)


@pytest.mark.unit
def test_suite_recorder_enforces_zero_unaccounted() -> None:
    rec = run_acvp.SuiteRecorder(
        suite_id="UNIT-TEST-SUITE",
        source="unit",
        family="unit",
        case_study="unit",
        runner="unit",
        total_upstream_groups=1,
        total_upstream_vectors=3,
    )
    rec.record_pass(1, 1, "aa")
    rec.record_skip("reason_a", 1)
    with pytest.raises(AssertionError, match="ZERO-UNACCOUNTED-VECTORS VIOLATION"):
        rec.finalize()

    rec.record_fail(1, 3, "AFT", "bb", "cc", "mismatch")
    out = rec.finalize()
    assert out["unaccounted_vectors"] == 0
    assert out["executed_passed"] == 1
    assert out["executed_failed"] == 1
    assert out["skipped_total"] == 1
    assert len(out["failures"]) == 1


@pytest.mark.unit
def test_docker_orchestrator_uses_no_bind_mounts_and_network_none() -> None:
    src = (SCRIPTS_DIR / "run_docker_conformance.py").read_text(encoding="utf-8")
    assert "--network=none" in src
    assert "timeout" in src
    assert "-k" in src
    assert "docker" in src and "cp" in src
    # Never invoke docker with -v or --volume host bind mounts
    assert re.search(r'["\']-v["\']|--volume', src) is None
    assert "acvp-conformance/ACVP_MANIFEST.json" in run_docker.COPY_SUBPATHS
    assert "acvp-conformance/scripts" in run_docker.COPY_SUBPATHS
    assert "acvp-conformance/c" in run_docker.COPY_SUBPATHS
    if CACHE_DIR.is_dir():
        staged = run_docker.iter_files_to_stage(REPO_ROOT)
        arcnames = {arc for _, arc in staged}
        assert "work/acvp-conformance/ACVP_MANIFEST.json" in arcnames
        assert "work/acvp-conformance/scripts/run_acvp_conformance.py" in arcnames
        for runner_name in (
            "acvp_runner_aes_gcm.c",
            "acvp_runner_sha3_kdf.c",
            "acvp_runner_p384.c",
            "acvp_runner_mlkem1024.c",
            "acvp_runner_mldsa87.c",
        ):
            assert f"work/acvp-conformance/c/{runner_name}" in arcnames
    else:
        with pytest.raises(FileNotFoundError, match="corpus_cache"):
            run_docker.iter_files_to_stage(REPO_ROOT)


@pytest.mark.unit
def test_authored_files_lf_and_no_emojis() -> None:
    globs = [
        "README.md",
        "ACVP_MANIFEST.json",
        "c/*.h",
        "c/*.c",
        "scripts/*.py",
        "tests/*.py",
        "reports/*.json",
    ]
    checked = 0
    for pat in globs:
        for p in sorted(CONFORMANCE_DIR.glob(pat)):
            if not p.is_file():
                continue
            raw = p.read_bytes()
            assert b"\r\n" not in raw, f"CRLF line ending in {p.relative_to(CONFORMANCE_DIR)}"
            text = raw.decode("utf-8")
            assert EMOJI_RE.search(text) is None, f"Emoji detected in {p.relative_to(CONFORMANCE_DIR)}"
            checked += 1
    assert checked >= 12


@pytest.mark.unit
def test_readme_explicit_relative_links() -> None:
    readme = CONFORMANCE_DIR / "README.md"
    assert readme.is_file(), f"Missing {readme}"
    text = readme.read_text(encoding="utf-8")
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    links = link_re.findall(text)
    assert len(links) >= 5
    for target in links:
        if target.startswith(("http://", "https://", "#", "mailto:")):
            continue
        assert target.startswith(("./", "../")), f"Non-explicit relative link '{target}' in README.md"
        path_part = target.split("#", 1)[0]
        resolved = (readme.parent / path_part).resolve()
        assert resolved.exists(), f"Broken relative link '{target}' in README.md (resolved {resolved})"


@pytest.mark.unit
def test_conformance_report_zero_failures_and_zero_unaccounted() -> None:
    conf_path = REPORTS_DIR / "acvp_conformance_report.json"
    assert conf_path.is_file(), f"Missing generated conformance report: {conf_path}"
    report: dict[str, Any] = json.loads(conf_path.read_text(encoding="utf-8"))
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))

    assert report["status"] == "passed"
    assert report["manifest_verification"]["status"] == "passed"
    assert report["manifest_verification"]["verified_acvp_files"] == 46
    assert report["manifest_verification"]["verified_cavp_files"] == 2
    assert report["manifest_verification"]["manifest_sha256"] == run_acvp.sha256_file(MANIFEST_PATH)

    summary = report["summary"]
    assert summary["total_suites"] == 25
    assert summary["acvp_suites"] == 23
    assert summary["cavp_suites"] == 2
    assert summary["total_failed"] == 0
    assert summary["total_unaccounted"] == 0
    assert summary["total_executed"] == summary["total_passed"]
    assert summary["total_executed"] + summary["total_skipped"] == summary["total_upstream_vectors"]
    assert summary["all_toolchains_bit_exact_parity"] is True

    expected_manifest_vectors = sum(s["test_cases"] for s in manifest["acvp_suites"]) + sum(
        f["test_cases"] for f in manifest["upstream_cavp_gcm"]["files"].values()
    )
    assert summary["total_upstream_vectors"] == expected_manifest_vectors

    suites_by_id = {s["suite_id"]: s for s in report["suites"]}
    assert len(suites_by_id) == 25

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

    # Suite-specific coverage assertions
    assert suites_by_id["ACVP-AES-GCM-1.0"]["skipped_by_reason"] == {"keylen_out_of_scope_128": 60}
    assert suites_by_id["ACVP-AES-ECB-1.0"]["executed_passed"] == 1422
    assert suites_by_id["ACVP-AES-ECB-1.0"]["skipped_by_reason"] == {"keylen_out_of_scope_192": 722}
    assert suites_by_id["CAVP-AES-256-GCM-Encrypt"]["executed_passed"] == 7875
    assert suites_by_id["CAVP-AES-256-GCM-Encrypt"]["skipped_total"] == 0
    assert suites_by_id["CAVP-AES-256-GCM-Decrypt"]["executed_passed"] == 1125
    assert suites_by_id["CAVP-AES-256-GCM-Decrypt"]["skipped_by_reason"] == {"decrypt_taglen_lt_128_out_of_scope": 6750}
    assert suites_by_id["HMAC-SHA2-384-1.0"]["executed_passed"] == 975
    assert suites_by_id["HMAC-SHA2-384-2.0"]["executed_passed"] == 150
    assert suites_by_id["ML-KEM-keyGen-FIPS203"]["executed_passed"] == 25
    assert suites_by_id["ML-KEM-encapDecap-FIPS203"]["executed_passed"] == 55
    assert suites_by_id["ML-DSA-keyGen-FIPS204"]["executed_passed"] == 25
    assert suites_by_id["ML-DSA-sigGen-FIPS204"]["executed_passed"] == 90
    assert suites_by_id["ML-DSA-sigGen-FIPS204"]["skipped_by_reason"]["prehash_out_of_scope"] == 30
    assert suites_by_id["ML-DSA-sigVer-FIPS204"]["executed_passed"] == 45
    assert suites_by_id["ML-DSA-sigVer-FIPS204"]["skipped_by_reason"]["prehash_out_of_scope"] == 15
    assert suites_by_id["ECDSA-KeyGen-FIPS186-5"]["executed_passed"] == 6
    assert suites_by_id["ECDSA-KeyVer-FIPS186-5"]["executed_passed"] == 3
    assert suites_by_id["ECDSA-KeyVer-1.0"]["executed_passed"] == 3
    assert suites_by_id["ECDSA-SigVer-FIPS186-5"]["executed_passed"] == 28
    assert suites_by_id["ECDSA-SigVer-1.0"]["executed_passed"] == 28
    assert suites_by_id["ECDSA-SigGen-FIPS186-5"]["executed_passed"] == 60
    assert suites_by_id["SHAKE-128-FIPS202"]["executed_passed"] == 269
    assert suites_by_id["SHAKE-256-FIPS202"]["executed_passed"] == 41
    # 1 GiB streaming LDT executed in all 4 hash suites; 2/4/8 GiB honestly skipped
    assert report["ldt_policy"]["ldt_max_bytes"] == 1073741824
    assert report["ldt_policy"]["executed_ldt_vectors"] == 4
    assert report["ldt_policy"]["skipped_ldt_vectors"] == 12
    assert suites_by_id["SHA3-256-2.0"]["executed_passed"] == 153
    assert suites_by_id["SHA3-256-2.0"]["skipped_by_reason"]["ldt_gt_1gib_impractical"] == 3
    assert suites_by_id["SHA3-384-2.0"]["executed_passed"] == 120
    assert suites_by_id["SHA3-384-2.0"]["skipped_by_reason"]["ldt_gt_1gib_impractical"] == 3
    assert suites_by_id["SHA3-512-2.0"]["executed_passed"] == 88
    assert suites_by_id["SHA3-512-2.0"]["skipped_by_reason"]["ldt_gt_1gib_impractical"] == 3
    assert suites_by_id["SHA2-384-1.0"]["executed_passed"] == 134
    assert suites_by_id["SHA2-384-1.0"]["skipped_by_reason"]["ldt_gt_1gib_impractical"] == 3


@pytest.mark.unit
def test_compcert_parity_report_bit_exact_and_cross_arch() -> None:
    parity_path = REPORTS_DIR / "acvp_compcert_parity_report.json"
    conf_path = REPORTS_DIR / "acvp_conformance_report.json"
    assert parity_path.is_file(), f"Missing CompCert parity report: {parity_path}"

    parity: dict[str, Any] = json.loads(parity_path.read_text(encoding="utf-8"))
    conf: dict[str, Any] = json.loads(conf_path.read_text(encoding="utf-8"))

    assert parity["status"] == "passed"
    assert parity["manifest_sha256"] == conf["manifest_verification"]["manifest_sha256"]

    # Verify honest compiler version reporting and 5/5 ELF verification per toolchain
    for tid in ("gcc_asan_ubsan", "compcert_x86_64"):
        tc = parity["toolchains"][tid]
        assert tc["compiler_version"], f"Missing compiler_version for {tid}"
        assert len(tc["binaries"]) == 5
        for binfo in tc["binaries"].values():
            assert binfo["elf_verified"] is True
            assert len(binfo["binary_sha256"]) == 64

    assert "gcc" in parity["toolchains"]["gcc_asan_ubsan"]["compiler_version"].lower()
    assert "compcert" in parity["toolchains"]["compcert_x86_64"]["compiler_version"].lower()

    full_p = parity["full_corpus_parity"]
    assert full_p["reference_toolchain"] == "gcc_asan_ubsan"
    assert full_p["target_toolchain"] == "compcert_x86_64"
    assert full_p["suites_compared"] == 25
    assert full_p["suites_bit_exact"] == 25
    assert full_p["all_bit_exact"] is True
    assert full_p["reference_overall_verdict_digest"] == full_p["target_overall_verdict_digest"]
    assert full_p["reference_overall_verdict_digest"] == conf["summary"]["overall_verdict_digest"]

    for entry in full_p["per_suite"]:
        assert entry["executed_passed_match"] is True
        assert entry["executed_failed_match"] is True
        assert entry["skipped_by_reason_match"] is True
        assert entry["verdict_digest_match"] is True
        assert entry["bit_exact"] is True

    # Cross-architecture CompCert spot-check (x86_64 + aarch64/QEMU + riscv64/QEMU)
    cross = parity["cross_arch_spotcheck"]
    assert cross["status"] == "passed"
    assert cross["all_bit_exact"] is True
    assert cross["total_spotcheck_vectors"] >= 35
    assert isinstance(cross["reference_spotcheck_digest"], str) and len(cross["reference_spotcheck_digest"]) == 64
    targets_run = {r["target"] for r in cross["runs"]}
    assert targets_run == {"x86_64-linux", "aarch64-linux", "riscv64-linux"}
    for r in cross["runs"]:
        assert r["failed"] == 0
        assert r["passed"] == cross["total_spotcheck_vectors"]
        assert r["spotcheck_digest"] == cross["reference_spotcheck_digest"]


@pytest.mark.unit
def test_sha256sums_manifest_integrity() -> None:
    sums_path = REPORTS_DIR / "SHA256SUMS.json"
    assert sums_path.is_file(), f"Missing SHA-256 manifest: {sums_path}"
    data: dict[str, Any] = json.loads(sums_path.read_text(encoding="utf-8"))
    assert data["schema_version"] == "1.0"
    files: dict[str, dict[str, Any]] = data["files"]
    assert data["file_count"] == len(files)
    assert len(files) >= 14

    expected_committed: set[str] = set()
    for p in sorted(CONFORMANCE_DIR.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(CONFORMANCE_DIR).as_posix()
        if rel.startswith(("corpus_cache/", "build/")) or "__pycache__" in p.parts or p.suffix == ".pyc":
            continue
        if rel == "reports/SHA256SUMS.json":
            continue
        expected_committed.add(rel)

    assert set(files.keys()) == expected_committed, (
        f"SHA256SUMS.json file set drift: missing={expected_committed - set(files.keys())}, "
        f"extra={set(files.keys()) - expected_committed}"
    )

    for rel, meta in files.items():
        target = CONFORMANCE_DIR / rel
        assert target.is_file(), f"Pinned file missing: {rel}"
        assert target.stat().st_size == meta["bytes"], f"Byte size mismatch for {rel}"
        assert run_acvp.sha256_file(target) == meta["sha256"], f"SHA-256 mismatch for {rel}"
