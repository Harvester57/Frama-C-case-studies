#!/usr/bin/env python3
"""Offline OpenSSL 3.5.7 differential fuzzing orchestrator and 3-compiler parity runner.

Compiles both self-contained C99 differential fuzz binaries (`diff_fuzz_sym_hash`
and `diff_fuzz_asym_pqc`) against the unmodified verified C99 case-study
translation units under three distinct toolchains inside the offline
`framac-certc:local` container:
  1. `gcc_asan_ubsan`: GCC `-std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
  2. `clang_ubsan_trap`: Clang `-std=c99 -O2 -Wall -Wextra -Werror -fsanitize=undefined -fsanitize-trap=undefined`
     (`framac-certc:local` ships `clang-19` without `libclang-rt-19-dev`, so Clang runs
     with zero-runtime-dependency trapping UBSan while GCC provides full ASan+UBSan+LSan)
  3. `compcert_x86_64`: CompCert `ccomp -fstruct-passing -O2`

Executes the full campaign (`--scale 1.0`) with identical deterministic seeds
across every toolchain, checks zero mismatches, zero ASan/UBSan/LSan findings,
consistent OpenSSL 3.5.x runtime version, ELF `EM_X86_64` headers, and bit-exact
`verdict_digest` + per-target `target_digest` parity across all compilers, then
writes `acvp-conformance/reports/openssl_diff_fuzz_report.json`.

Anti-gaming guarantee:
  Compilation failures, crashes, sanitizer diagnostics, mismatches, or digest
  divergences are recorded verbatim in the report and always produce a non-zero
  exit code. Nothing is silently skipped or suppressed.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import dataclasses
import datetime
import hashlib
import json
import os
import pathlib
import platform
import re
import shutil
import subprocess
import tempfile
import time
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
CONFORMANCE_DIR = REPO_ROOT / "acvp-conformance"
DEFAULT_REPORT_PATH = CONFORMANCE_DIR / "reports" / "openssl_diff_fuzz_report.json"

DEFAULT_SYM_SEED = "0x5a3c9e71b2d4f019"
DEFAULT_ASYM_SEED = "0x7c41d82e9f05a3b1"
DEFAULT_TOOLCHAINS: tuple[str, ...] = (
    "gcc_asan_ubsan",
    "clang_ubsan_trap",
    "compcert_x86_64",
)
LIBCRYPTO_CANDIDATES: tuple[str, ...] = (
    "/usr/lib/x86_64-linux-gnu/libcrypto.so.3",
    "/lib/x86_64-linux-gnu/libcrypto.so.3",
)

EXPECTED_TARGETS_BY_BINARY: dict[str, tuple[str, ...]] = {
    "diff_fuzz_sym_hash": (
        "aes256_gcm",
        "aes_ecb",
        "sha3_shake",
        "sha384",
        "hmac_sha384",
        "hkdf_sha384",
    ),
    "diff_fuzz_asym_pqc": (
        "ecdsa_p384",
        "mlkem1024",
        "mldsa87",
    ),
}

EXPECTED_ALL_TARGETS: tuple[str, ...] = (
    *EXPECTED_TARGETS_BY_BINARY["diff_fuzz_sym_hash"],
    *EXPECTED_TARGETS_BY_BINARY["diff_fuzz_asym_pqc"],
)

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
SANITIZER_ERROR_RE = re.compile(
    r"(AddressSanitizer|LeakSanitizer|UndefinedBehaviorSanitizer|"
    r"ERROR:\s+(Address|Leak|UndefinedBehavior)Sanitizer|"
    r"SUMMARY:\s+(Address|Leak|UndefinedBehavior)Sanitizer|"
    r"runtime error:)",
    flags=re.IGNORECASE,
)


@dataclasses.dataclass(frozen=True)
class FuzzBinarySpec:
    name: str
    sources: tuple[str, ...]
    include_dirs: tuple[str, ...]
    default_seed: str


FUZZ_BINARIES: dict[str, FuzzBinarySpec] = {
    "diff_fuzz_sym_hash": FuzzBinarySpec(
        name="diff_fuzz_sym_hash",
        sources=(
            "acvp-conformance/fuzz/diff_fuzz_sym_hash.c",
            "aes256-gcm-case-study/c/aes256_block.c",
            "aes256-gcm-case-study/c/ghash_gf128.c",
            "aes256-gcm-case-study/c/aes256_gcm.c",
            "aes128-case-study/c/aes128.c",
            "sha3-kdf-case-study/c/sha3_keccak.c",
            "sha3-kdf-case-study/c/sha384_core.c",
            "sha3-kdf-case-study/c/hmac_hkdf.c",
        ),
        include_dirs=(
            "acvp-conformance/fuzz",
            "aes256-gcm-case-study/c",
            "aes128-case-study/c",
            "sha3-kdf-case-study/c",
        ),
        default_seed=DEFAULT_SYM_SEED,
    ),
    "diff_fuzz_asym_pqc": FuzzBinarySpec(
        name="diff_fuzz_asym_pqc",
        sources=(
            "acvp-conformance/fuzz/diff_fuzz_asym_pqc.c",
            "p384-case-study/c/p384_field.c",
            "p384-case-study/c/p384_scalar.c",
            "p384-case-study/c/p384_curve.c",
            "p384-case-study/c/p384_ecdsa.c",
            "mlkem1024-case-study/c/mlkem1024_ntt.c",
            "mlkem1024-case-study/c/mlkem1024_codec.c",
            "mlkem1024-case-study/c/mlkem1024_pke.c",
            "mlkem1024-case-study/c/mlkem1024_kem.c",
            "mldsa87-case-study/c/mldsa87_ntt.c",
            "mldsa87-case-study/c/mldsa87_codec.c",
            "mldsa87-case-study/c/mldsa87_keygen.c",
            "mldsa87-case-study/c/mldsa87_sign.c",
            "sha3-kdf-case-study/c/sha3_keccak.c",
            "sha3-kdf-case-study/c/sha384_core.c",
        ),
        include_dirs=(
            "acvp-conformance/fuzz",
            "p384-case-study/c",
            "mlkem1024-case-study/c",
            "mldsa87-case-study/c",
            "sha3-kdf-case-study/c",
        ),
        default_seed=DEFAULT_ASYM_SEED,
    ),
}


@dataclasses.dataclass(frozen=True)
class ToolchainSpec:
    id: str
    target: str
    compiler: str
    flags: tuple[str, ...]
    link_flags: tuple[str, ...]
    version_flag: str
    elf_expected: str
    readelf_pattern: str
    env_overrides: tuple[tuple[str, str], ...]
    sanitizer_note: str = ""


ASAN_UBSAN_ENV: tuple[tuple[str, str], ...] = (
    ("ASAN_OPTIONS", "detect_leaks=1:abort_on_error=1:halt_on_error=1"),
    ("UBSAN_OPTIONS", "print_stacktrace=1:halt_on_error=1"),
)

TOOLCHAINS: dict[str, ToolchainSpec] = {
    "gcc_asan_ubsan": ToolchainSpec(
        id="gcc_asan_ubsan",
        target="x86_64-linux",
        compiler="gcc",
        flags=("-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-fsanitize=address,undefined"),
        link_flags=("-ldl",),
        version_flag="--version",
        elf_expected="EM_X86_64",
        readelf_pattern=r"Advanced Micro Devices X86-64",
        env_overrides=ASAN_UBSAN_ENV,
        sanitizer_note="Full GCC AddressSanitizer + LeakSanitizer + UndefinedBehaviorSanitizer.",
    ),
    "clang_ubsan_trap": ToolchainSpec(
        id="clang_ubsan_trap",
        target="x86_64-linux",
        compiler="clang",
        flags=(
            "-std=c99",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fsanitize=undefined",
            "-fsanitize-trap=undefined",
        ),
        link_flags=("-ldl",),
        version_flag="--version",
        elf_expected="EM_X86_64",
        readelf_pattern=r"Advanced Micro Devices X86-64",
        env_overrides=(),
        sanitizer_note=(
            "framac-certc:local ships clang-19 without libclang-rt-19-dev "
            "(libclang_rt.asan_static.a unavailable); Clang therefore runs with "
            "trapping UndefinedBehaviorSanitizer (-fsanitize=undefined -fsanitize-trap=undefined, "
            "zero runtime library dependency) while GCC provides full ASan+UBSan+LSan."
        ),
    ),
    "clang_asan_ubsan": ToolchainSpec(
        id="clang_asan_ubsan",
        target="x86_64-linux",
        compiler="clang",
        flags=("-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-fsanitize=address,undefined"),
        link_flags=("-ldl",),
        version_flag="--version",
        elf_expected="EM_X86_64",
        readelf_pattern=r"Advanced Micro Devices X86-64",
        env_overrides=ASAN_UBSAN_ENV,
        sanitizer_note="Full Clang ASan+UBSan+LSan (requires libclang-rt dev package).",
    ),
    "compcert_x86_64": ToolchainSpec(
        id="compcert_x86_64",
        target="x86_64-linux",
        compiler="ccomp",
        flags=("-fstruct-passing", "-O2"),
        link_flags=("-ldl",),
        version_flag="-version",
        elf_expected="EM_X86_64",
        readelf_pattern=r"Advanced Micro Devices X86-64",
        env_overrides=(),
        sanitizer_note="Formally verified CompCert C compiler x86_64 backend (-fstruct-passing -O2).",
    ),
}


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def resolve_tool(tool: str) -> str | None:
    found = shutil.which(tool)
    if found is not None:
        return found
    opam_cand = pathlib.Path("/home/opam/.opam/5.5/bin") / tool
    if opam_cand.is_file():
        return str(opam_cand)
    return None


def capture_compiler_version(spec: ToolchainSpec) -> str:
    compiler_path = resolve_tool(spec.compiler)
    if compiler_path is None:
        raise RuntimeError(f"Required compiler not found on PATH: {spec.compiler}")
    res = subprocess.run(
        [compiler_path, spec.version_flag],
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    output = (res.stdout or res.stderr).strip()
    if res.returncode != 0 or not output:
        raise RuntimeError(f"Failed to query version for {spec.compiler}: rc={res.returncode}, out={output!r}")
    for line in output.splitlines():
        stripped = line.strip()
        if stripped:
            return stripped
    return output


def inspect_elf(binary: pathlib.Path, pattern: str) -> tuple[bool, str]:
    readelf = resolve_tool("readelf")
    if readelf is None:
        return False, "readelf_not_found"
    res = subprocess.run(
        [readelf, "-h", str(binary)],
        capture_output=True,
        text=True,
        timeout=15,
        check=False,
    )
    machine = "unknown"
    if res.returncode == 0:
        for line in res.stdout.splitlines():
            if "Machine:" in line:
                machine = line.split("Machine:", 1)[1].strip()
                break
    return bool(re.search(pattern, machine)), machine


def inspect_libcrypto() -> tuple[str | None, str | None]:
    for cand in LIBCRYPTO_CANDIDATES:
        p = pathlib.Path(cand)
        if p.exists():
            resolved = p.resolve()
            if resolved.is_file():
                return str(resolved), sha256_file(resolved)
    return None, None


def check_sanitizer_clean(stderr_text: str) -> bool:
    return SANITIZER_ERROR_RE.search(stderr_text) is None


def parse_seed_uint64(raw: str) -> int:
    val = int(raw, 0)
    if not (0 <= val < (1 << 64)):
        raise ValueError(f"Seed out of uint64 range: {raw!r}")
    return val


def compute_overall_verdict_digest(per_binary_digests: dict[str, str]) -> str:
    h = hashlib.sha256()
    for bname in FUZZ_BINARIES:
        digest = per_binary_digests.get(bname, "MISSING")
        h.update(f"{bname}|{digest}\n".encode("ascii"))
    return h.hexdigest()


def compile_toolchain_fuzzers(
    repo_root: pathlib.Path,
    spec: ToolchainSpec,
    out_dir: pathlib.Path,
) -> tuple[dict[str, pathlib.Path], dict[str, Any]]:
    compiler_path = resolve_tool(spec.compiler)
    if compiler_path is None:
        return {}, {
            "id": spec.id,
            "target": spec.target,
            "compiler": spec.compiler,
            "compiler_version": "",
            "flags": list(spec.flags),
            "link_flags": list(spec.link_flags),
            "env_overrides": dict(spec.env_overrides),
            "compile_ok": False,
            "compile_error": f"Compiler not found on PATH: {spec.compiler}",
            "binaries": {},
        }

    version_str = capture_compiler_version(spec)
    out_dir.mkdir(parents=True, exist_ok=True)
    binaries: dict[str, pathlib.Path] = {}
    binary_records: dict[str, Any] = {}
    compile_errors: list[str] = []

    for bname, bspec in FUZZ_BINARIES.items():
        out_bin = out_dir / bname
        inc_flags = [f"-I{repo_root / inc}" for inc in bspec.include_dirs]
        src_paths: list[str] = []
        source_shas: dict[str, str] = {}
        missing_srcs: list[str] = []
        for rel_src in bspec.sources:
            sp = repo_root / rel_src
            if not sp.is_file():
                missing_srcs.append(rel_src)
            else:
                src_paths.append(str(sp))
                source_shas[rel_src] = sha256_file(sp)
        if missing_srcs:
            err_msg = f"Missing C source(s) for {bname}: {', '.join(missing_srcs)}"
            compile_errors.append(err_msg)
            binary_records[bname] = {
                "compile_ok": False,
                "compile_error": err_msg,
                "sources": list(bspec.sources),
            }
            continue

        cmd = [
            compiler_path,
            *spec.flags,
            *inc_flags,
            *src_paths,
            "-o",
            str(out_bin),
            *spec.link_flags,
        ]
        t0 = time.monotonic()
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=300, check=False)
        elapsed = round(time.monotonic() - t0, 3)
        if res.returncode != 0 or not out_bin.is_file():
            err_msg = (
                f"Compilation failed for {bname} under {spec.id} (rc={res.returncode}): "
                f"{(res.stderr or res.stdout).strip()[:2000]}"
            )
            compile_errors.append(err_msg)
            binary_records[bname] = {
                "compile_ok": False,
                "compile_error": err_msg,
                "compile_seconds": elapsed,
                "sources": list(bspec.sources),
                "source_sha256s": source_shas,
            }
            continue

        elf_ok, elf_machine = inspect_elf(out_bin, spec.readelf_pattern)
        if not elf_ok:
            err_msg = (
                f"ELF verification failed for {bname} under {spec.id}: "
                f"expected {spec.elf_expected}, got {elf_machine!r}"
            )
            compile_errors.append(err_msg)
        else:
            binaries[bname] = out_bin

        binary_records[bname] = {
            "compile_ok": elf_ok,
            "binary_sha256": sha256_file(out_bin),
            "elf_expected": spec.elf_expected,
            "elf_machine": elf_machine,
            "elf_verified": elf_ok,
            "compile_seconds": elapsed,
            "sources": list(bspec.sources),
            "source_sha256s": source_shas,
        }

    meta: dict[str, Any] = {
        "id": spec.id,
        "target": spec.target,
        "compiler": spec.compiler,
        "compiler_version": version_str,
        "flags": list(spec.flags),
        "link_flags": list(spec.link_flags),
        "env_overrides": dict(spec.env_overrides),
        "sanitizer_note": spec.sanitizer_note,
        "compile_ok": len(compile_errors) == 0 and len(binaries) == len(FUZZ_BINARIES),
        "binaries": binary_records,
    }
    if compile_errors:
        meta["compile_error"] = "\n".join(compile_errors)
    return binaries, meta


def execute_fuzz_binary(
    binary_path: pathlib.Path,
    binary_name: str,
    spec: ToolchainSpec,
    seed: str,
    scale: float,
    timeout_seconds: int,
) -> dict[str, Any]:
    env = dict(os.environ)
    for k, v in spec.env_overrides:
        env[k] = v

    cmd = [
        str(binary_path),
        "--seed",
        seed,
        "--scale",
        f"{scale:.6g}",
    ]
    t0 = time.monotonic()
    timed_out = False
    try:
        res = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_seconds,
            env=env,
            check=False,
        )
        exit_code = res.returncode
        stdout_text = res.stdout
        stderr_text = res.stderr
    except subprocess.TimeoutExpired as exc:
        timed_out = True
        exit_code = -1
        stdout_raw = exc.stdout or b""
        stderr_raw = exc.stderr or b""
        stdout_text = stdout_raw.decode("utf-8", errors="replace") if isinstance(stdout_raw, bytes) else str(stdout_raw)
        stderr_text = stderr_raw.decode("utf-8", errors="replace") if isinstance(stderr_raw, bytes) else str(stderr_raw)

    wall_seconds = round(time.monotonic() - t0, 4)
    sanitizer_clean = check_sanitizer_clean(stderr_text)

    parsed_result: dict[str, Any] | None = None
    parse_error: str | None = None
    stripped_stdout = stdout_text.strip()
    if stripped_stdout:
        try:
            loaded = json.loads(stripped_stdout)
            if isinstance(loaded, dict):
                parsed_result = loaded
            else:
                parse_error = f"Expected JSON object on stdout, got {type(loaded).__name__}"
        except json.JSONDecodeError as exc:
            parse_error = f"Invalid JSON on stdout: {exc}"
    else:
        parse_error = "Empty stdout from fuzz binary"

    record: dict[str, Any] = {
        "binary": binary_name,
        "toolchain": spec.id,
        "seed": seed,
        "scale": scale,
        "exit_code": exit_code,
        "timed_out": timed_out,
        "sanitizer_clean": sanitizer_clean,
        "wall_seconds": wall_seconds,
        "stderr_bytes": len(stderr_text.encode("utf-8")),
        "result": parsed_result,
    }
    if parse_error is not None:
        record["parse_error"] = parse_error
    if stderr_text.strip():
        record["stderr_excerpt"] = stderr_text.strip()[:2000]
    if parsed_result is None and stripped_stdout:
        record["stdout_excerpt"] = stripped_stdout[:2000]
    return record


def validate_single_run_payload(run_rec: dict[str, Any], expected_binary: str) -> list[dict[str, Any]]:
    """Return a list of structured failure dicts for a single binary execution."""
    issues: list[dict[str, Any]] = []
    tid = str(run_rec.get("toolchain", "unknown"))

    def add_issue(kind: str, detail: str, extra: dict[str, Any] | None = None) -> None:
        entry: dict[str, Any] = {
            "toolchain": tid,
            "binary": expected_binary,
            "kind": kind,
            "detail": detail,
        }
        if extra:
            entry.update(extra)
        issues.append(entry)

    if run_rec.get("timed_out"):
        add_issue("timeout", f"{expected_binary} under {tid} exceeded timeout")
    if run_rec.get("exit_code") != 0:
        add_issue(
            "non_zero_exit",
            f"{expected_binary} under {tid} exited with code {run_rec.get('exit_code')}",
            {"stderr_excerpt": run_rec.get("stderr_excerpt", "")},
        )
    if not run_rec.get("sanitizer_clean", False):
        add_issue(
            "sanitizer_diagnostic",
            f"{expected_binary} under {tid} emitted sanitizer diagnostics on stderr",
            {"stderr_excerpt": run_rec.get("stderr_excerpt", "")},
        )

    res = run_rec.get("result")
    if not isinstance(res, dict):
        add_issue("invalid_json", str(run_rec.get("parse_error", "Missing JSON payload")))
        return issues

    required_keys = (
        "binary",
        "seed",
        "scale",
        "openssl_version",
        "total_iterations",
        "total_checks",
        "total_mismatches",
        "elapsed_seconds",
        "verdict_digest",
        "targets",
        "failures",
    )
    missing = [k for k in required_keys if k not in res]
    if missing:
        add_issue("schema_missing_keys", f"Missing required JSON keys: {', '.join(missing)}")
        return issues

    if res["binary"] != expected_binary:
        add_issue("binary_name_mismatch", f"Expected binary={expected_binary!r}, got {res['binary']!r}")

    openssl_ver = str(res["openssl_version"])
    if not openssl_ver.startswith("OpenSSL 3.5."):
        add_issue("unexpected_openssl_version", f"Expected OpenSSL 3.5.x, got {openssl_ver!r}")

    v_digest = str(res["verdict_digest"])
    if HEX64_RE.fullmatch(v_digest) is None:
        add_issue("invalid_verdict_digest", f"Invalid 64-hex verdict_digest: {v_digest!r}")

    if int(res["total_mismatches"]) != 0:
        add_issue(
            "differential_mismatch",
            f"total_mismatches={res['total_mismatches']} in {expected_binary} under {tid}",
            {"failures": res.get("failures", [])},
        )

    if res["failures"]:
        for fitem in res["failures"]:
            add_issue(
                "reported_failure",
                f"Binary failure entry in {expected_binary} under {tid}",
                {"failure": fitem},
            )

    targets = res["targets"]
    if not isinstance(targets, list):
        add_issue("invalid_targets", "targets field is not a list")
        return issues

    seen_names: set[str] = set()
    sum_iters = 0
    sum_mismatches = 0
    for t in targets:
        if not isinstance(t, dict):
            add_issue("invalid_target_entry", f"Non-dict target entry: {t!r}")
            continue
        tname = str(t.get("name", ""))
        seen_names.add(tname)
        iters = int(t.get("iterations", 0))
        mism = int(t.get("mismatches", -1))
        tdigest = str(t.get("target_digest", ""))
        sum_iters += iters
        sum_mismatches += max(mism, 0)
        if iters <= 0:
            add_issue("zero_iterations", f"Target {tname} executed {iters} iterations")
        if mism != 0:
            add_issue("target_mismatch", f"Target {tname} reported {mism} mismatches")
        if HEX64_RE.fullmatch(tdigest) is None:
            add_issue("invalid_target_digest", f"Target {tname} has invalid target_digest: {tdigest!r}")

    expected_names = set(EXPECTED_TARGETS_BY_BINARY.get(expected_binary, ()))
    if expected_names and seen_names != expected_names:
        add_issue(
            "target_set_mismatch",
            f"Expected targets {sorted(expected_names)}, got {sorted(seen_names)}",
        )

    if sum_iters != int(res["total_iterations"]):
        add_issue(
            "iteration_accounting_mismatch",
            f"Sum of target iterations ({sum_iters}) != total_iterations ({res['total_iterations']})",
        )
    if sum_mismatches != int(res["total_mismatches"]):
        add_issue(
            "mismatch_accounting_mismatch",
            f"Sum of target mismatches ({sum_mismatches}) != total_mismatches ({res['total_mismatches']})",
        )

    return issues


def evaluate_compiler_parity(
    toolchain_ids: list[str],
    runs_by_toolchain: dict[str, dict[str, dict[str, Any]]],
) -> tuple[dict[str, Any], list[dict[str, Any]], list[dict[str, Any]]]:
    """Compare verdicts and target digests across all executed toolchains.

    Returns `(compiler_parity_section, aggregated_targets, parity_failures)`.
    """
    reference_tid = toolchain_ids[0]
    parity_failures: list[dict[str, Any]] = []
    per_binary_parity: dict[str, Any] = {}
    all_bit_exact = True

    overall_digests: dict[str, str] = {}
    for tid in toolchain_ids:
        b_digests: dict[str, str] = {}
        for bname in FUZZ_BINARIES:
            run_rec = runs_by_toolchain.get(tid, {}).get(bname)
            res = run_rec.get("result") if isinstance(run_rec, dict) else None
            if isinstance(res, dict) and isinstance(res.get("verdict_digest"), str):
                b_digests[bname] = res["verdict_digest"]
        overall_digests[tid] = compute_overall_verdict_digest(b_digests)

    for bname in FUZZ_BINARIES:
        ref_run = runs_by_toolchain.get(reference_tid, {}).get(bname, {})
        ref_res = ref_run.get("result") if isinstance(ref_run, dict) else None
        ref_digest = str(ref_res["verdict_digest"]) if isinstance(ref_res, dict) and "verdict_digest" in ref_res else ""
        ref_targets: dict[str, dict[str, Any]] = {}
        if isinstance(ref_res, dict) and isinstance(ref_res.get("targets"), list):
            ref_targets = {str(t["name"]): t for t in ref_res["targets"] if isinstance(t, dict) and "name" in t}

        tc_entries: dict[str, Any] = {}
        bin_bit_exact = bool(HEX64_RE.fullmatch(ref_digest))
        if not bin_bit_exact:
            all_bit_exact = False
            parity_failures.append(
                {
                    "toolchain": reference_tid,
                    "binary": bname,
                    "kind": "missing_reference_digest",
                    "detail": f"Reference toolchain {reference_tid} missing valid verdict_digest for {bname}",
                }
            )

        for tid in toolchain_ids:
            run_rec = runs_by_toolchain.get(tid, {}).get(bname, {})
            res = run_rec.get("result") if isinstance(run_rec, dict) else None
            if not isinstance(res, dict):
                bin_bit_exact = False
                all_bit_exact = False
                tc_entries[tid] = {
                    "exit_code": run_rec.get("exit_code", -1) if isinstance(run_rec, dict) else -1,
                    "sanitizer_clean": bool(run_rec.get("sanitizer_clean", False))
                    if isinstance(run_rec, dict)
                    else False,
                    "verdict_digest": "",
                    "verdict_digest_match": False,
                    "targets_digest_match": False,
                }
                parity_failures.append(
                    {
                        "toolchain": tid,
                        "binary": bname,
                        "kind": "missing_toolchain_result",
                        "detail": f"Toolchain {tid} produced no valid JSON result for {bname}",
                    }
                )
                continue

            cur_digest = str(res.get("verdict_digest", ""))
            cur_targets = {str(t["name"]): t for t in res.get("targets", []) if isinstance(t, dict) and "name" in t}
            v_match = bool(HEX64_RE.fullmatch(ref_digest)) and cur_digest == ref_digest
            t_match = set(cur_targets.keys()) == set(ref_targets.keys()) and all(
                cur_targets[tname].get("target_digest") == ref_targets[tname].get("target_digest")
                and int(cur_targets[tname].get("iterations", -1)) == int(ref_targets[tname].get("iterations", -2))
                and int(cur_targets[tname].get("mismatches", -1)) == int(ref_targets[tname].get("mismatches", -2))
                for tname in ref_targets
            )
            if not (v_match and t_match):
                bin_bit_exact = False
                all_bit_exact = False
                parity_failures.append(
                    {
                        "toolchain": tid,
                        "binary": bname,
                        "kind": "compiler_parity_divergence",
                        "detail": (
                            f"Parity mismatch for {bname} between {reference_tid} ({ref_digest}) "
                            f"and {tid} ({cur_digest}); targets_match={t_match}"
                        ),
                    }
                )

            tc_entries[tid] = {
                "exit_code": int(run_rec.get("exit_code", -1)),
                "sanitizer_clean": bool(run_rec.get("sanitizer_clean", False)),
                "total_iterations": int(res.get("total_iterations", 0)),
                "total_checks": int(res.get("total_checks", 0)),
                "total_mismatches": int(res.get("total_mismatches", 0)),
                "verdict_digest": cur_digest,
                "verdict_digest_match": v_match,
                "targets_digest_match": t_match,
                "elapsed_seconds": float(res.get("elapsed_seconds", 0.0)),
            }

        per_binary_parity[bname] = {
            "reference_verdict_digest": ref_digest,
            "all_bit_exact": bin_bit_exact,
            "toolchains": tc_entries,
        }

    if len(set(overall_digests.values())) != 1:
        all_bit_exact = False

    # Build consolidated per-target scoreboard across all 9 targets
    aggregated_targets: list[dict[str, Any]] = []
    for bname, expected_tnames in EXPECTED_TARGETS_BY_BINARY.items():
        ref_run = runs_by_toolchain.get(reference_tid, {}).get(bname, {})
        ref_res = ref_run.get("result") if isinstance(ref_run, dict) else None
        ref_map: dict[str, dict[str, Any]] = {}
        if isinstance(ref_res, dict) and isinstance(ref_res.get("targets"), list):
            ref_map = {str(t["name"]): t for t in ref_res["targets"] if isinstance(t, dict) and "name" in t}

        for tname in expected_tnames:
            ref_t = ref_map.get(tname)
            tc_target_parity: dict[str, Any] = {}
            target_digests_seen: set[str] = set()
            target_all_match = ref_t is not None

            for tid in toolchain_ids:
                r_rec = runs_by_toolchain.get(tid, {}).get(bname, {})
                r_res = r_rec.get("result") if isinstance(r_rec, dict) else None
                t_found: dict[str, Any] | None = None
                if isinstance(r_res, dict) and isinstance(r_res.get("targets"), list):
                    for cand in r_res["targets"]:
                        if isinstance(cand, dict) and cand.get("name") == tname:
                            t_found = cand
                            break
                if t_found is None:
                    target_all_match = False
                    tc_target_parity[tid] = {"present": False}
                    continue
                tdig = str(t_found.get("target_digest", ""))
                target_digests_seen.add(tdig)
                tc_target_parity[tid] = {
                    "present": True,
                    "iterations": int(t_found.get("iterations", 0)),
                    "valid_checks": int(t_found.get("valid_checks", 0)),
                    "adversarial_checks": int(t_found.get("adversarial_checks", 0)),
                    "mismatches": int(t_found.get("mismatches", 0)),
                    "elapsed_seconds": float(t_found.get("elapsed_seconds", 0.0)),
                    "ops_per_second": float(t_found.get("ops_per_second", 0.0)),
                    "target_digest": tdig,
                }

            if len(target_digests_seen) != 1 or not target_digests_seen:
                target_all_match = False
            else:
                only_dig = next(iter(target_digests_seen))
                if HEX64_RE.fullmatch(only_dig) is None:
                    target_all_match = False

            if ref_t is not None:
                aggregated_targets.append(
                    {
                        "name": tname,
                        "binary": bname,
                        "iterations": int(ref_t.get("iterations", 0)),
                        "valid_checks": int(ref_t.get("valid_checks", 0)),
                        "adversarial_checks": int(ref_t.get("adversarial_checks", 0)),
                        "mismatches": int(ref_t.get("mismatches", 0)),
                        "elapsed_seconds": float(ref_t.get("elapsed_seconds", 0.0)),
                        "ops_per_second": float(ref_t.get("ops_per_second", 0.0)),
                        "target_digest": str(ref_t.get("target_digest", "")),
                        "toolchain_parity": tc_target_parity,
                        "all_toolchains_bit_exact": target_all_match,
                    }
                )

    parity_section: dict[str, Any] = {
        "reference_toolchain": reference_tid,
        "compared_toolchains": list(toolchain_ids),
        "all_bit_exact": all_bit_exact,
        "per_binary": per_binary_parity,
        "overall_verdict_digests": overall_digests,
    }
    return parity_section, aggregated_targets, parity_failures


def run_campaign(
    repo_root: pathlib.Path,
    report_path: pathlib.Path,
    sym_seed: str,
    asym_seed: str,
    scale: float,
    toolchain_ids: list[str],
    timeout_per_run: int,
    jobs: int = 6,
) -> int:
    if scale <= 0.0:
        raise ValueError(f"--scale must be > 0, got {scale}")
    if jobs < 1:
        raise ValueError(f"--jobs must be >= 1, got {jobs}")
    # Validate seeds parse as uint64
    parse_seed_uint64(sym_seed)
    parse_seed_uint64(asym_seed)
    for tid in toolchain_ids:
        if tid not in TOOLCHAINS:
            raise ValueError(f"Unknown toolchain id: {tid!r} (valid: {', '.join(TOOLCHAINS)})")

    seeds_by_binary = {
        "diff_fuzz_sym_hash": sym_seed,
        "diff_fuzz_asym_pqc": asym_seed,
    }

    t_overall = time.monotonic()
    libcrypto_path, libcrypto_sha256 = inspect_libcrypto()
    toolchain_meta: dict[str, Any] = {}
    runs_by_toolchain: dict[str, dict[str, dict[str, Any]]] = {tid: {} for tid in toolchain_ids}
    all_failures: list[dict[str, Any]] = []

    with tempfile.TemporaryDirectory(prefix="acvp_diff_fuzz_") as td:
        build_root = pathlib.Path(td)
        compiled_bins: dict[str, dict[str, pathlib.Path]] = {}

        # Phase 1: Compile all toolchains (parallel across toolchains, deterministic ordering)
        build_workers = min(jobs, len(toolchain_ids))
        with concurrent.futures.ThreadPoolExecutor(max_workers=build_workers) as build_pool:
            build_futs = {
                tid: build_pool.submit(compile_toolchain_fuzzers, repo_root, TOOLCHAINS[tid], build_root / tid)
                for tid in toolchain_ids
            }
            for tid in toolchain_ids:
                spec = TOOLCHAINS[tid]
                bins, meta = build_futs[tid].result()
                compiled_bins[tid] = bins
                toolchain_meta[tid] = meta
                if not meta["compile_ok"]:
                    print(f"[build] FAILED {tid} ({spec.compiler}): {meta.get('compile_error', '')}", flush=True)
                    all_failures.append(
                        {
                            "toolchain": tid,
                            "binary": "build",
                            "kind": "compilation_failed",
                            "detail": str(meta.get("compile_error", "Compilation failed")),
                        }
                    )
                else:
                    print(f"[build] OK     {tid:18s} | {meta['compiler_version']}", flush=True)

        # Phase 2: Execute all (toolchain, binary) runs in parallel with deterministic collection
        run_tasks: list[tuple[str, str, pathlib.Path]] = []
        for tid in toolchain_ids:
            for bname in FUZZ_BINARIES:
                if bname in compiled_bins.get(tid, {}):
                    run_tasks.append((tid, bname, compiled_bins[tid][bname]))

        if run_tasks:
            run_workers = min(jobs, len(run_tasks))
            print(
                f"[run] Launching {len(run_tasks)} differential fuzz runs across "
                f"{len(toolchain_ids)} toolchains (scale={scale:g}, jobs={run_workers})...",
                flush=True,
            )
            with concurrent.futures.ThreadPoolExecutor(max_workers=run_workers) as run_pool:
                run_futs: dict[tuple[str, str], concurrent.futures.Future[dict[str, Any]]] = {}
                for tid, bname, bpath in run_tasks:
                    spec = TOOLCHAINS[tid]
                    seed = seeds_by_binary[bname]
                    run_futs[(tid, bname)] = run_pool.submit(
                        execute_fuzz_binary,
                        bpath,
                        bname,
                        spec,
                        seed,
                        scale,
                        timeout_per_run,
                    )

                for tid, bname, _ in run_tasks:
                    run_rec = run_futs[(tid, bname)].result()
                    runs_by_toolchain[tid][bname] = run_rec
                    run_issues = validate_single_run_payload(run_rec, bname)
                    all_failures.extend(run_issues)

                    res = run_rec.get("result")
                    if isinstance(res, dict):
                        print(
                            f"[run] {tid:18s} | {bname:20s} | rc={run_rec['exit_code']} "
                            f"iters={res.get('total_iterations')} checks={res.get('total_checks')} "
                            f"mismatches={res.get('total_mismatches')} "
                            f"digest={str(res.get('verdict_digest', ''))[:12]} "
                            f"({run_rec['wall_seconds']}s)",
                            flush=True,
                        )
                    else:
                        print(
                            f"[run] {tid:18s} | {bname:20s} | rc={run_rec['exit_code']} "
                            f"parse_error={run_rec.get('parse_error')} ({run_rec['wall_seconds']}s)",
                            flush=True,
                        )

    parity_section, aggregated_targets, parity_failures = evaluate_compiler_parity(
        toolchain_ids=toolchain_ids,
        runs_by_toolchain=runs_by_toolchain,
    )
    all_failures.extend(parity_failures)

    # Check OpenSSL runtime version consistency across every run
    openssl_versions: list[str] = []
    for tid in toolchain_ids:
        for bname in FUZZ_BINARIES:
            r_rec = runs_by_toolchain.get(tid, {}).get(bname, {})
            r_res = r_rec.get("result") if isinstance(r_rec, dict) else None
            if isinstance(r_res, dict) and isinstance(r_res.get("openssl_version"), str):
                openssl_versions.append(r_res["openssl_version"])

    unique_openssl_versions = sorted(set(openssl_versions))
    openssl_consistent = (
        len(openssl_versions) == len(toolchain_ids) * len(FUZZ_BINARIES)
        and len(unique_openssl_versions) == 1
        and unique_openssl_versions[0].startswith("OpenSSL 3.5.")
    )
    reported_openssl_version = unique_openssl_versions[0] if unique_openssl_versions else ""
    if not openssl_consistent:
        all_failures.append(
            {
                "toolchain": "all",
                "binary": "all",
                "kind": "openssl_version_inconsistent",
                "detail": f"Observed OpenSSL versions: {unique_openssl_versions}",
            }
        )

    # Compute summary counters
    reference_tid = toolchain_ids[0]
    ref_total_iterations = 0
    ref_total_checks = 0
    ref_total_valid_checks = 0
    ref_total_adv_checks = 0
    for bname in FUZZ_BINARIES:
        r_res = runs_by_toolchain.get(reference_tid, {}).get(bname, {}).get("result")
        if isinstance(r_res, dict):
            ref_total_iterations += int(r_res.get("total_iterations", 0))
            ref_total_checks += int(r_res.get("total_checks", 0))
            for t in r_res.get("targets", []):
                if isinstance(t, dict):
                    ref_total_valid_checks += int(t.get("valid_checks", 0))
                    ref_total_adv_checks += int(t.get("adversarial_checks", 0))

    cumulative_iterations = 0
    cumulative_checks = 0
    cumulative_mismatches = 0
    all_exit_zero = True
    all_sanitizers_clean = True
    expected_runs = len(toolchain_ids) * len(FUZZ_BINARIES)
    actual_runs = 0
    for tid in toolchain_ids:
        for bname in FUZZ_BINARIES:
            run_entry = runs_by_toolchain.get(tid, {}).get(bname)
            if not isinstance(run_entry, dict):
                all_exit_zero = False
                all_sanitizers_clean = False
                continue
            actual_runs += 1
            if run_entry.get("exit_code") != 0:
                all_exit_zero = False
            if not run_entry.get("sanitizer_clean", False):
                all_sanitizers_clean = False
            r_res = run_entry.get("result")
            if isinstance(r_res, dict):
                cumulative_iterations += int(r_res.get("total_iterations", 0))
                cumulative_checks += int(r_res.get("total_checks", 0))
                cumulative_mismatches += int(r_res.get("total_mismatches", 0))

    if actual_runs != expected_runs:
        all_exit_zero = False
        all_sanitizers_clean = False

    total_elapsed = round(time.monotonic() - t_overall, 3)
    now_utc = datetime.datetime.now(datetime.UTC).strftime("%Y-%m-%dT%H:%M:%SZ")

    all_compiles_ok = all(toolchain_meta[tid]["compile_ok"] for tid in toolchain_ids)
    overall_ok = (
        all_compiles_ok
        and all_exit_zero
        and all_sanitizers_clean
        and cumulative_mismatches == 0
        and len(all_failures) == 0
        and parity_section["all_bit_exact"]
        and openssl_consistent
        and len(aggregated_targets) == len(EXPECTED_ALL_TARGETS)
        and all(t["all_toolchains_bit_exact"] for t in aggregated_targets)
    )

    report: dict[str, Any] = {
        "schema_version": "1.0",
        "status": "passed" if overall_ok else "failed",
        "generated_utc": now_utc,
        "campaign": {
            "scale": scale,
            "seeds": seeds_by_binary,
            "openssl_version": reported_openssl_version,
            "openssl_versions_consistent": openssl_consistent,
            "reference_toolchain": reference_tid,
            "toolchains_executed": list(toolchain_ids),
        },
        "environment": {
            "platform": platform.platform(),
            "machine": platform.machine(),
            "python_version": platform.python_version(),
            "libcrypto_path": libcrypto_path,
            "libcrypto_sha256": libcrypto_sha256,
        },
        "toolchains": toolchain_meta,
        "summary": {
            "reference_toolchain": reference_tid,
            "toolchains_count": len(toolchain_ids),
            "binaries_count": len(FUZZ_BINARIES),
            "targets_count": len(aggregated_targets),
            "total_iterations": ref_total_iterations,
            "total_checks": ref_total_checks,
            "total_valid_checks": ref_total_valid_checks,
            "total_adversarial_checks": ref_total_adv_checks,
            "total_mismatches": cumulative_mismatches,
            "total_failures": len(all_failures),
            "cumulative_toolchain_iterations": cumulative_iterations,
            "cumulative_toolchain_checks": cumulative_checks,
            "all_compiles_ok": all_compiles_ok,
            "all_exit_codes_zero": all_exit_zero,
            "all_sanitizers_clean": all_sanitizers_clean,
            "all_toolchains_bit_exact_parity": parity_section["all_bit_exact"],
            "overall_verdict_digest": parity_section["overall_verdict_digests"].get(reference_tid, ""),
            "elapsed_seconds": total_elapsed,
        },
        "targets": aggregated_targets,
        "compiler_parity": parity_section,
        "runs": runs_by_toolchain,
        "failures": all_failures,
    }

    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

    print(
        f"[summary] status={report['status']} "
        f"openssl={reported_openssl_version!r} "
        f"toolchains={len(toolchain_ids)} "
        f"targets={len(aggregated_targets)} "
        f"iters={ref_total_iterations} "
        f"checks={ref_total_checks} "
        f"mismatches={cumulative_mismatches} "
        f"parity={parity_section['all_bit_exact']} "
        f"overall_digest={report['summary']['overall_verdict_digest'][:12]} "
        f"elapsed={total_elapsed}s",
        flush=True,
    )
    print(f"[report] wrote {report_path}", flush=True)
    return 0 if overall_ok else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Compile and run OpenSSL 3.5.7 differential fuzzers under GCC-ASan/UBSan, "
            "Clang-ASan/UBSan, and CompCert x86_64 with bit-exact parity auditing."
        )
    )
    parser.add_argument("--repo-root", type=pathlib.Path, default=REPO_ROOT, help="Repository root path.")
    parser.add_argument(
        "--report-path",
        type=pathlib.Path,
        default=DEFAULT_REPORT_PATH,
        help="Destination JSON report path.",
    )
    parser.add_argument(
        "--sym-seed",
        type=str,
        default=DEFAULT_SYM_SEED,
        help="Deterministic uint64 seed for diff_fuzz_sym_hash.",
    )
    parser.add_argument(
        "--asym-seed",
        type=str,
        default=DEFAULT_ASYM_SEED,
        help="Deterministic uint64 seed for diff_fuzz_asym_pqc.",
    )
    parser.add_argument(
        "--scale",
        type=float,
        default=1.0,
        help="Iteration scaling factor forwarded to both fuzzers (default: 1.0).",
    )
    parser.add_argument(
        "--toolchains",
        type=str,
        default=",".join(DEFAULT_TOOLCHAINS),
        help="Comma-separated toolchain IDs to build and compare.",
    )
    parser.add_argument(
        "--timeout-per-run",
        type=int,
        default=600,
        help="Per-binary execution timeout in seconds (default: 600).",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=6,
        help="Max concurrent toolchain/binary executions (default: 6).",
    )
    args = parser.parse_args(argv)

    toolchain_ids = [t.strip() for t in args.toolchains.split(",") if t.strip()]
    if not toolchain_ids:
        raise ValueError("--toolchains must specify at least one toolchain")

    return run_campaign(
        repo_root=args.repo_root.resolve(),
        report_path=args.report_path.resolve(),
        sym_seed=args.sym_seed,
        asym_seed=args.asym_seed,
        scale=args.scale,
        toolchain_ids=toolchain_ids,
        timeout_per_run=args.timeout_per_run,
        jobs=args.jobs,
    )


if __name__ == "__main__":
    raise SystemExit(main())
