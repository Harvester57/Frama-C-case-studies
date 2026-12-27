"""CI-safe host verification, parity-logic, Docker-hygiene, and report-audit tests for OpenSSL 3.5.7 differential fuzzing."""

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
FUZZ_DIR = CONFORMANCE_DIR / "fuzz"
REPORT_PATH = REPORTS_DIR / "openssl_diff_fuzz_report.json"

EXPECTED_TARGETS: frozenset[str] = frozenset(
    {
        "aes256_gcm",
        "aes_ecb",
        "sha3_shake",
        "sha384",
        "hmac_sha384",
        "hkdf_sha384",
        "ecdsa_p384",
        "mlkem1024",
        "mldsa87",
    }
)
EXPECTED_TOOLCHAINS: tuple[str, ...] = (
    "gcc_asan_ubsan",
    "clang_ubsan_trap",
    "compcert_x86_64",
)
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
EMOJI_RE = re.compile(
    "[\U0001f300-\U0001f9ff\U0001fa00-\U0001faff\U00002600-\U000027bf]",
    flags=re.UNICODE,
)


def _load_script(name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"acvp_diff_fuzz_{name}", SCRIPTS_DIR / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


run_fuzz = _load_script("run_openssl_diff_fuzz")
run_docker_fuzz = _load_script("run_docker_openssl_diff_fuzz")


@pytest.mark.unit
def test_fuzz_binary_specs_and_toolchains_contract() -> None:
    assert set(run_fuzz.FUZZ_BINARIES.keys()) == {"diff_fuzz_sym_hash", "diff_fuzz_asym_pqc"}
    for bspec in run_fuzz.FUZZ_BINARIES.values():
        assert len(bspec.sources) >= 8
        for rel_src in bspec.sources:
            assert (REPO_ROOT / rel_src).is_file(), f"Missing fuzz C source: {rel_src}"

    assert tuple(run_fuzz.DEFAULT_TOOLCHAINS) == EXPECTED_TOOLCHAINS
    for tid in EXPECTED_TOOLCHAINS:
        assert tid in run_fuzz.TOOLCHAINS

    gcc_tc = run_fuzz.TOOLCHAINS["gcc_asan_ubsan"]
    assert "-std=c99" in gcc_tc.flags
    assert "-O2" in gcc_tc.flags
    assert "-Wall" in gcc_tc.flags
    assert "-Wextra" in gcc_tc.flags
    assert "-Werror" in gcc_tc.flags
    assert "-fsanitize=address,undefined" in gcc_tc.flags
    assert "-ldl" in gcc_tc.link_flags
    env_map = dict(gcc_tc.env_overrides)
    assert "detect_leaks=1" in env_map["ASAN_OPTIONS"]
    assert "abort_on_error=1" in env_map["ASAN_OPTIONS"]
    assert "halt_on_error=1" in env_map["ASAN_OPTIONS"]
    assert "print_stacktrace=1" in env_map["UBSAN_OPTIONS"]
    assert "halt_on_error=1" in env_map["UBSAN_OPTIONS"]

    clang_tc = run_fuzz.TOOLCHAINS["clang_ubsan_trap"]
    assert clang_tc.compiler == "clang"
    assert "-std=c99" in clang_tc.flags
    assert "-O2" in clang_tc.flags
    assert "-Wall" in clang_tc.flags
    assert "-Wextra" in clang_tc.flags
    assert "-Werror" in clang_tc.flags
    assert "-fsanitize=undefined" in clang_tc.flags
    assert "-fsanitize-trap=undefined" in clang_tc.flags
    assert "-ldl" in clang_tc.link_flags
    assert clang_tc.sanitizer_note

    cc = run_fuzz.TOOLCHAINS["compcert_x86_64"]
    assert cc.compiler == "ccomp"
    assert "-fstruct-passing" in cc.flags
    assert "-O2" in cc.flags
    assert "-ldl" in cc.link_flags


@pytest.mark.unit
def test_sanitizer_and_parity_helpers_fail_closed() -> None:
    assert run_fuzz.check_sanitizer_clean("") is True
    assert run_fuzz.check_sanitizer_clean("progress: 1000/25000\n") is True
    assert run_fuzz.check_sanitizer_clean("ERROR: AddressSanitizer: heap-buffer-overflow") is False
    assert run_fuzz.check_sanitizer_clean("SUMMARY: LeakSanitizer: 64 byte(s) leaked") is False
    assert run_fuzz.check_sanitizer_clean("foo.c:42: runtime error: signed integer overflow") is False

    def _mk_run(
        tid: str, binary: str, targets: tuple[str, ...], digest_char: str, mismatches: int = 0
    ) -> dict[str, Any]:
        return {
            "binary": binary,
            "toolchain": tid,
            "exit_code": 0,
            "timed_out": False,
            "sanitizer_clean": True,
            "wall_seconds": 1.0,
            "stderr_bytes": 0,
            "result": {
                "binary": binary,
                "seed": "0x1",
                "scale": 1.0,
                "openssl_version": "OpenSSL 3.5.7 1 Jan 2026",
                "total_iterations": len(targets) * 10,
                "total_checks": len(targets) * 20,
                "total_mismatches": mismatches,
                "elapsed_seconds": 1.0,
                "verdict_digest": digest_char * 64,
                "targets": [
                    {
                        "name": tname,
                        "iterations": 10,
                        "valid_checks": 15,
                        "adversarial_checks": 5,
                        "mismatches": mismatches if idx == 0 else 0,
                        "elapsed_seconds": 0.1,
                        "ops_per_second": 100.0,
                        "target_digest": digest_char * 64,
                    }
                    for idx, tname in enumerate(targets)
                ],
                "failures": [],
            },
        }

    runs_ok: dict[str, dict[str, dict[str, Any]]] = {}
    for tid in EXPECTED_TOOLCHAINS:
        runs_ok[tid] = {
            "diff_fuzz_sym_hash": _mk_run(
                tid, "diff_fuzz_sym_hash", run_fuzz.EXPECTED_TARGETS_BY_BINARY["diff_fuzz_sym_hash"], "a"
            ),
            "diff_fuzz_asym_pqc": _mk_run(
                tid, "diff_fuzz_asym_pqc", run_fuzz.EXPECTED_TARGETS_BY_BINARY["diff_fuzz_asym_pqc"], "b"
            ),
        }
    parity_ok, agg_ok, fails_ok = run_fuzz.evaluate_compiler_parity(list(EXPECTED_TOOLCHAINS), runs_ok)
    assert parity_ok["all_bit_exact"] is True
    assert fails_ok == []
    assert len(agg_ok) == 9
    assert all(t["all_toolchains_bit_exact"] for t in agg_ok)

    # Inject single-bit verdict digest divergence on Clang -> must fail closed
    runs_div = {tid: dict(bmap) for tid, bmap in runs_ok.items()}
    runs_div["clang_ubsan_trap"]["diff_fuzz_sym_hash"] = _mk_run(
        "clang_ubsan_trap",
        "diff_fuzz_sym_hash",
        run_fuzz.EXPECTED_TARGETS_BY_BINARY["diff_fuzz_sym_hash"],
        "c",
    )
    parity_div, _, fails_div = run_fuzz.evaluate_compiler_parity(list(EXPECTED_TOOLCHAINS), runs_div)
    assert parity_div["all_bit_exact"] is False
    assert any(f["kind"] == "compiler_parity_divergence" for f in fails_div)

    # Inject mismatch in single run payload -> validate_single_run_payload must fail closed
    bad_run = _mk_run(
        "gcc_asan_ubsan",
        "diff_fuzz_sym_hash",
        run_fuzz.EXPECTED_TARGETS_BY_BINARY["diff_fuzz_sym_hash"],
        "a",
        mismatches=1,
    )
    issues = run_fuzz.validate_single_run_payload(bad_run, "diff_fuzz_sym_hash")
    assert any(i["kind"] == "differential_mismatch" for i in issues)


@pytest.mark.unit
def test_docker_diff_fuzz_script_offline_and_no_bind_mounts() -> None:
    src = (SCRIPTS_DIR / "run_docker_openssl_diff_fuzz.py").read_text(encoding="utf-8")
    assert "--network=none" in src
    assert "timeout" in src
    assert "-k" in src
    assert "1200" in src
    assert "docker" in src and "cp" in src
    assert "acvp-diff-fuzz-" in src
    # Strictly forbid -v / --volume host bind mounts on Windows OneDrive paths
    assert re.search(r'["\']-v["\']|--volume', src) is None

    staged = run_docker_fuzz.iter_files_to_stage(REPO_ROOT)
    arcnames = {arc for _, arc in staged}
    assert "work/acvp-conformance/scripts/run_openssl_diff_fuzz.py" in arcnames
    assert "work/acvp-conformance/fuzz/diff_fuzz_sym_hash.c" in arcnames
    assert "work/acvp-conformance/fuzz/diff_fuzz_asym_pqc.c" in arcnames
    assert not any("corpus_cache" in arc for arc in arcnames)


@pytest.mark.unit
def test_fuzz_files_lf_line_endings_and_zero_emojis() -> None:
    targets: list[pathlib.Path] = [
        SCRIPTS_DIR / "run_openssl_diff_fuzz.py",
        SCRIPTS_DIR / "run_docker_openssl_diff_fuzz.py",
        CONFORMANCE_DIR / "tests" / "test_openssl_diff_fuzz.py",
        REPORT_PATH,
    ]
    if FUZZ_DIR.is_dir():
        targets.extend(sorted(p for p in FUZZ_DIR.rglob("*") if p.is_file()))

    checked = 0
    for path in targets:
        assert path.is_file(), f"Expected file missing: {path}"
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF line ending found in {path.relative_to(CONFORMANCE_DIR)}"
        text = raw.decode("utf-8")
        assert EMOJI_RE.search(text) is None, f"Emoji detected in {path.relative_to(CONFORMANCE_DIR)}"
        checked += 1
    assert checked >= 6


@pytest.mark.unit
def test_openssl_diff_fuzz_report_passed_and_bit_exact() -> None:
    assert REPORT_PATH.is_file(), f"Missing differential fuzzing report: {REPORT_PATH}"
    report: dict[str, Any] = json.loads(REPORT_PATH.read_text(encoding="utf-8"))

    assert report["schema_version"] == "1.0"
    assert report["status"] == "passed"
    assert report["failures"] == []

    campaign = report["campaign"]
    assert campaign["scale"] == 1.0
    assert campaign["openssl_version"].startswith("OpenSSL 3.5."), (
        f"Expected OpenSSL 3.5.x, got {campaign['openssl_version']!r}"
    )
    assert campaign["openssl_versions_consistent"] is True
    assert tuple(campaign["toolchains_executed"]) == EXPECTED_TOOLCHAINS

    summary = report["summary"]
    assert summary["toolchains_count"] == 3
    assert summary["binaries_count"] == 2
    assert summary["targets_count"] == 9
    assert summary["total_mismatches"] == 0
    assert summary["total_failures"] == 0
    assert summary["total_iterations"] >= 200000
    assert summary["total_checks"] >= summary["total_iterations"]
    assert summary["cumulative_toolchain_iterations"] == summary["total_iterations"] * 3
    assert summary["all_compiles_ok"] is True
    assert summary["all_exit_codes_zero"] is True
    assert summary["all_sanitizers_clean"] is True
    assert summary["all_toolchains_bit_exact_parity"] is True
    assert HEX64_RE.fullmatch(summary["overall_verdict_digest"]) is not None

    # Validate all 9 algorithm targets present and bit-exact across all 3 compilers
    targets = report["targets"]
    assert len(targets) == 9
    target_names = {t["name"] for t in targets}
    assert target_names == EXPECTED_TARGETS
    for t in targets:
        assert t["iterations"] > 0
        assert t["valid_checks"] > 0
        assert t["mismatches"] == 0
        assert HEX64_RE.fullmatch(t["target_digest"]) is not None
        assert t["all_toolchains_bit_exact"] is True
        assert set(t["toolchain_parity"].keys()) == set(EXPECTED_TOOLCHAINS)
        for tid in EXPECTED_TOOLCHAINS:
            tp = t["toolchain_parity"][tid]
            assert tp["present"] is True
            assert tp["mismatches"] == 0
            assert tp["iterations"] == t["iterations"]
            assert tp["target_digest"] == t["target_digest"]

    # Validate compiler metadata, ELF EM_X86_64 verification, and binary SHA-256s
    toolchains = report["toolchains"]
    assert set(toolchains.keys()) == set(EXPECTED_TOOLCHAINS)
    assert "gcc" in toolchains["gcc_asan_ubsan"]["compiler_version"].lower()
    assert "clang" in toolchains["clang_ubsan_trap"]["compiler_version"].lower()
    assert "compcert" in toolchains["compcert_x86_64"]["compiler_version"].lower()
    for tid in EXPECTED_TOOLCHAINS:
        tc = toolchains[tid]
        assert tc["compile_ok"] is True
        assert set(tc["binaries"].keys()) == {"diff_fuzz_sym_hash", "diff_fuzz_asym_pqc"}
        for binfo in tc["binaries"].values():
            assert binfo["compile_ok"] is True
            assert binfo["elf_expected"] == "EM_X86_64"
            assert binfo["elf_verified"] is True
            assert HEX64_RE.fullmatch(binfo["binary_sha256"]) is not None

    # Validate 3-way bit-exact compiler parity
    parity = report["compiler_parity"]
    assert parity["all_bit_exact"] is True
    assert tuple(parity["compared_toolchains"]) == EXPECTED_TOOLCHAINS
    overall_digests = parity["overall_verdict_digests"]
    assert set(overall_digests.keys()) == set(EXPECTED_TOOLCHAINS)
    assert len(set(overall_digests.values())) == 1
    assert next(iter(overall_digests.values())) == summary["overall_verdict_digest"]

    for bname in ("diff_fuzz_sym_hash", "diff_fuzz_asym_pqc"):
        bp = parity["per_binary"][bname]
        assert bp["all_bit_exact"] is True
        ref_dig = bp["reference_verdict_digest"]
        assert HEX64_RE.fullmatch(ref_dig) is not None
        for tid in EXPECTED_TOOLCHAINS:
            tentry = bp["toolchains"][tid]
            assert tentry["exit_code"] == 0
            assert tentry["sanitizer_clean"] is True
            assert tentry["total_mismatches"] == 0
            assert tentry["verdict_digest"] == ref_dig
            assert tentry["verdict_digest_match"] is True
            assert tentry["targets_digest_match"] is True

    # Validate raw run records have zero failures
    runs = report["runs"]
    for tid in EXPECTED_TOOLCHAINS:
        for bname in ("diff_fuzz_sym_hash", "diff_fuzz_asym_pqc"):
            rec = runs[tid][bname]
            assert rec["exit_code"] == 0
            assert rec["timed_out"] is False
            assert rec["sanitizer_clean"] is True
            assert rec["result"]["total_mismatches"] == 0
            assert rec["result"]["failures"] == []
            assert rec["result"]["openssl_version"] == campaign["openssl_version"]
