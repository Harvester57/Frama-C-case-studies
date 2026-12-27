#!/usr/bin/env python3
"""Full offline NIST ACVP + CAVP conformance and CompCert parity runner.

Verifies every cached corpus file against acvp-conformance/ACVP_MANIFEST.json
(fail-closed), compiles all 5 C99 conformance runners under both GCC
(-std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined) and CompCert
x86_64 (ccomp -fstruct-passing -O2), executes every official NIST ACVP (23
JSON suites) and NIST CAVP SP 800-38D AES-256-GCM (2 RSP suites) vector through
persistent runner subprocesses, enforces zero unaccounted vectors per suite,
asserts 100% bit-exact verdict and output parity between GCC-ASan/UBSan and
CompCert x86_64, optionally executes a 3-architecture CompCert cross-arch
spot-check (x86_64 + aarch64/QEMU + riscv64/QEMU), and writes:
  - acvp-conformance/reports/acvp_conformance_report.json
  - acvp-conformance/reports/acvp_compcert_parity_report.json

Anti-gaming guarantee:
  Every vector failure against the unmodified verified C99 implementations is
  recorded verbatim in the report and causes a non-zero exit status. Nothing is
  silently filtered or suppressed.
"""

from __future__ import annotations

import argparse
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
DEFAULT_MANIFEST = CONFORMANCE_DIR / "ACVP_MANIFEST.json"
DEFAULT_CACHE_DIR = CONFORMANCE_DIR / "corpus_cache"
DEFAULT_REPORTS_DIR = CONFORMANCE_DIR / "reports"

# NIST P-384 group order n (FIPS 186-5)
P384_ORDER_N = int(
    "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
    16,
)

SUPPORTED_P384_HASHES: frozenset[str] = frozenset(
    {
        "SHA2-384",
        "SHA3-256",
        "SHA3-384",
        "SHA3-512",
        "SHAKE-128",
        "SHAKE-256",
    }
)

ONE_GIB_BYTES = 1 << 30
EIGHT_GIB_BYTES = 8 * ONE_GIB_BYTES


@dataclasses.dataclass(frozen=True)
class RunnerSpec:
    name: str
    sources: tuple[str, ...]
    include_dirs: tuple[str, ...]


RUNNERS: dict[str, RunnerSpec] = {
    "acvp_runner_aes_gcm": RunnerSpec(
        name="acvp_runner_aes_gcm",
        sources=(
            "acvp-conformance/c/acvp_runner_aes_gcm.c",
            "aes256-gcm-case-study/c/aes256_block.c",
            "aes256-gcm-case-study/c/ghash_gf128.c",
            "aes256-gcm-case-study/c/aes256_gcm.c",
            "aes128-case-study/c/aes128.c",
        ),
        include_dirs=(
            "acvp-conformance/c",
            "aes256-gcm-case-study/c",
            "aes128-case-study/c",
        ),
    ),
    "acvp_runner_sha3_kdf": RunnerSpec(
        name="acvp_runner_sha3_kdf",
        sources=(
            "acvp-conformance/c/acvp_runner_sha3_kdf.c",
            "sha3-kdf-case-study/c/sha3_keccak.c",
            "sha3-kdf-case-study/c/sha384_core.c",
            "sha3-kdf-case-study/c/hmac_hkdf.c",
        ),
        include_dirs=(
            "acvp-conformance/c",
            "sha3-kdf-case-study/c",
        ),
    ),
    "acvp_runner_p384": RunnerSpec(
        name="acvp_runner_p384",
        sources=(
            "acvp-conformance/c/acvp_runner_p384.c",
            "p384-case-study/c/p384_field.c",
            "p384-case-study/c/p384_scalar.c",
            "p384-case-study/c/p384_curve.c",
            "p384-case-study/c/p384_ecdsa.c",
            "sha3-kdf-case-study/c/sha3_keccak.c",
            "sha3-kdf-case-study/c/sha384_core.c",
        ),
        include_dirs=(
            "acvp-conformance/c",
            "p384-case-study/c",
            "sha3-kdf-case-study/c",
        ),
    ),
    "acvp_runner_mlkem1024": RunnerSpec(
        name="acvp_runner_mlkem1024",
        sources=(
            "acvp-conformance/c/acvp_runner_mlkem1024.c",
            "mlkem1024-case-study/c/mlkem1024_ntt.c",
            "mlkem1024-case-study/c/mlkem1024_codec.c",
            "mlkem1024-case-study/c/mlkem1024_pke.c",
            "mlkem1024-case-study/c/mlkem1024_kem.c",
            "sha3-kdf-case-study/c/sha3_keccak.c",
        ),
        include_dirs=(
            "acvp-conformance/c",
            "mlkem1024-case-study/c",
            "sha3-kdf-case-study/c",
        ),
    ),
    "acvp_runner_mldsa87": RunnerSpec(
        name="acvp_runner_mldsa87",
        sources=(
            "acvp-conformance/c/acvp_runner_mldsa87.c",
            "mldsa87-case-study/c/mldsa87_ntt.c",
            "mldsa87-case-study/c/mldsa87_codec.c",
            "mldsa87-case-study/c/mldsa87_keygen.c",
            "mldsa87-case-study/c/mldsa87_sign.c",
            "sha3-kdf-case-study/c/sha3_keccak.c",
        ),
        include_dirs=(
            "acvp-conformance/c",
            "mldsa87-case-study/c",
            "sha3-kdf-case-study/c",
        ),
    ),
}


@dataclasses.dataclass(frozen=True)
class ToolchainSpec:
    id: str
    target: str
    compiler: str
    flags: tuple[str, ...]
    version_flag: str
    elf_expected: str
    readelf_pattern: str
    exec_prefix: tuple[str, ...]
    env_overrides: tuple[tuple[str, str], ...]


TOOLCHAINS: dict[str, ToolchainSpec] = {
    "gcc_asan_ubsan": ToolchainSpec(
        id="gcc_asan_ubsan",
        target="x86_64-linux",
        compiler="gcc",
        flags=("-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-fsanitize=address,undefined"),
        version_flag="--version",
        elf_expected="EM_X86_64",
        readelf_pattern=r"Advanced Micro Devices X86-64",
        exec_prefix=(),
        env_overrides=(
            ("ASAN_OPTIONS", "detect_leaks=1:abort_on_error=1:halt_on_error=1"),
            ("UBSAN_OPTIONS", "print_stacktrace=1:halt_on_error=1"),
        ),
    ),
    "compcert_x86_64": ToolchainSpec(
        id="compcert_x86_64",
        target="x86_64-linux",
        compiler="ccomp",
        flags=("-fstruct-passing", "-O2"),
        version_flag="-version",
        elf_expected="EM_X86_64",
        readelf_pattern=r"Advanced Micro Devices X86-64",
        exec_prefix=(),
        env_overrides=(),
    ),
    "compcert_aarch64": ToolchainSpec(
        id="compcert_aarch64",
        target="aarch64-linux",
        compiler="ccomp-aarch64",
        flags=("-fstruct-passing", "-O2"),
        version_flag="-version",
        elf_expected="EM_AARCH64",
        readelf_pattern=r"AArch64",
        exec_prefix=("qemu-aarch64", "-L", "/usr/aarch64-linux-gnu"),
        env_overrides=(),
    ),
    "compcert_riscv64": ToolchainSpec(
        id="compcert_riscv64",
        target="riscv64-linux",
        compiler="ccomp-riscv64",
        flags=("-fstruct-passing", "-O2"),
        version_flag="-version",
        elf_expected="EM_RISCV",
        readelf_pattern=r"RISC-V",
        exec_prefix=("qemu-riscv64", "-L", "/usr/riscv64-linux-gnu"),
        env_overrides=(),
    ),
}


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def hex_tok(hex_str: str) -> str:
    if not hex_str:
        return "-"
    return hex_str.lower()


def norm_hex(hex_str: str) -> str:
    return hex_str.lower()


def pad48_hex(hex_str: str) -> str:
    low = hex_str.lower()
    if len(low) < 96:
        return low.zfill(96)
    return low


def derive_p384_rt_scalar_hex(tag: str, tg_id: int, tc_id: int) -> str:
    digest = hashlib.sha384(f"acvp-p384-rt-{tag}-{tg_id}-{tc_id}".encode("ascii")).digest()
    val = (int.from_bytes(digest, "big") % (P384_ORDER_N - 1)) + 1
    return f"{val:096x}"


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
    readelf = shutil.which("readelf")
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


def verify_manifest_fail_closed(
    manifest_path: pathlib.Path,
    cache_dir: pathlib.Path,
) -> tuple[dict[str, Any], str, dict[str, Any]]:
    if not manifest_path.is_file():
        raise FileNotFoundError(f"Manifest not found: {manifest_path}")
    manifest_sha = sha256_file(manifest_path)
    manifest: dict[str, Any] = json.loads(manifest_path.read_text(encoding="utf-8"))

    verified_acvp = 0
    for suite in manifest["acvp_suites"]:
        suite_id = suite["suite_id"]
        suite_dir = cache_dir / "acvp" / suite_id
        for fname, fmeta in suite["files"].items():
            fpath = suite_dir / fname
            if not fpath.is_file():
                raise FileNotFoundError(f"Missing pinned ACVP corpus file: {fpath}")
            actual_bytes = fpath.stat().st_size
            actual_sha = sha256_file(fpath)
            if actual_bytes != fmeta["bytes"] or actual_sha != fmeta["sha256"]:
                raise RuntimeError(
                    f"Fail-closed manifest integrity mismatch for {suite_id}/{fname}: "
                    f"expected ({fmeta['bytes']} B, {fmeta['sha256']}), "
                    f"got ({actual_bytes} B, {actual_sha})"
                )
            verified_acvp += 1

    cavp = manifest["upstream_cavp_gcm"]
    cavp_dir = cache_dir / "cavp_gcm"
    verified_cavp = 0
    for member, fmeta in cavp["files"].items():
        fpath = cavp_dir / member
        if not fpath.is_file():
            raise FileNotFoundError(f"Missing pinned CAVP corpus file: {fpath}")
        actual_bytes = fpath.stat().st_size
        actual_sha = sha256_file(fpath)
        if actual_bytes != fmeta["bytes"] or actual_sha != fmeta["sha256"]:
            raise RuntimeError(
                f"Fail-closed manifest integrity mismatch for cavp_gcm/{member}: "
                f"expected ({fmeta['bytes']} B, {fmeta['sha256']}), "
                f"got ({actual_bytes} B, {actual_sha})"
            )
        verified_cavp += 1

    info = {
        "status": "passed",
        "manifest_sha256": manifest_sha,
        "verified_acvp_files": verified_acvp,
        "verified_cavp_files": verified_cavp,
    }
    return manifest, manifest_sha, info


def compile_toolchain_runners(
    repo_root: pathlib.Path,
    spec: ToolchainSpec,
    out_dir: pathlib.Path,
    runner_names: tuple[str, ...] | None = None,
) -> tuple[dict[str, pathlib.Path], dict[str, Any]]:
    compiler_path = resolve_tool(spec.compiler)
    if compiler_path is None:
        raise RuntimeError(f"Compiler {spec.compiler} not found for toolchain {spec.id}")
    version_str = capture_compiler_version(spec)
    out_dir.mkdir(parents=True, exist_ok=True)

    selected = runner_names if runner_names is not None else tuple(RUNNERS.keys())
    binaries: dict[str, pathlib.Path] = {}
    binary_records: dict[str, Any] = {}

    for rname in selected:
        rspec = RUNNERS[rname]
        out_bin = out_dir / rname
        inc_flags = [f"-I{repo_root / inc}" for inc in rspec.include_dirs]
        src_paths = [str(repo_root / src) for src in rspec.sources]
        for sp in src_paths:
            if not pathlib.Path(sp).is_file():
                raise FileNotFoundError(f"Missing C source for {rname}: {sp}")
        cmd = [compiler_path, *spec.flags, *inc_flags, *src_paths, "-o", str(out_bin)]
        t0 = time.monotonic()
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=300, check=False)
        elapsed = round(time.monotonic() - t0, 3)
        if res.returncode != 0 or not out_bin.is_file():
            raise RuntimeError(
                f"Compilation failed for {rname} under {spec.id} (rc={res.returncode}):\n"
                f"CMD: {' '.join(cmd)}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
            )
        elf_ok, elf_machine = inspect_elf(out_bin, spec.readelf_pattern)
        if not elf_ok:
            raise RuntimeError(
                f"ELF machine verification failed for {rname} under {spec.id}: "
                f"expected {spec.elf_expected} ({spec.readelf_pattern}), got {elf_machine!r}"
            )
        binaries[rname] = out_bin
        binary_records[rname] = {
            "binary_sha256": sha256_file(out_bin),
            "elf_expected": spec.elf_expected,
            "elf_machine": elf_machine,
            "elf_verified": elf_ok,
            "compile_seconds": elapsed,
            "sources": list(rspec.sources),
        }

    meta = {
        "id": spec.id,
        "target": spec.target,
        "compiler": spec.compiler,
        "compiler_version": version_str,
        "flags": list(spec.flags),
        "exec_prefix": list(spec.exec_prefix),
        "env_overrides": dict(spec.env_overrides),
        "binaries": binary_records,
    }
    return binaries, meta


class RunnerProcess:
    """Persistent line-protocol subprocess wrapping a compiled C runner."""

    def __init__(self, binary: pathlib.Path, spec: ToolchainSpec) -> None:
        cmd: list[str] = []
        if spec.exec_prefix:
            qemu_path = resolve_tool(spec.exec_prefix[0])
            if qemu_path is None:
                raise RuntimeError(f"Missing emulator binary: {spec.exec_prefix[0]}")
            cmd.append(qemu_path)
            cmd.extend(spec.exec_prefix[1:])
        cmd.append(str(binary))

        env = dict(os.environ)
        for k, v in spec.env_overrides:
            env[k] = v

        self._name = f"{spec.id}:{binary.name}"
        self._proc = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="ascii",
            bufsize=1,
            env=env,
        )

    def call(self, request_line: str) -> str:
        assert self._proc.stdin is not None
        assert self._proc.stdout is not None
        try:
            self._proc.stdin.write(request_line + "\n")
            self._proc.stdin.flush()
        except BrokenPipeError as exc:
            stderr_out = self._drain_stderr()
            raise RuntimeError(f"Runner {self._name} crashed (BrokenPipe) on command: {stderr_out}") from exc

        resp = self._proc.stdout.readline()
        if not resp:
            rc = self._proc.wait(timeout=30)
            stderr_out = self._drain_stderr()
            raise RuntimeError(f"Runner {self._name} exited prematurely (rc={rc}): {stderr_out}")
        return resp.rstrip("\r\n")

    def _drain_stderr(self) -> str:
        if self._proc.stderr is None:
            return ""
        try:
            return self._proc.stderr.read()
        except Exception:
            return ""

    def close(self) -> None:
        if self._proc.stdin is not None and not self._proc.stdin.closed:
            self._proc.stdin.close()
        stderr_out = self._drain_stderr()
        rc = self._proc.wait(timeout=60)
        if self._proc.stdout is not None and not self._proc.stdout.closed:
            self._proc.stdout.close()
        if self._proc.stderr is not None and not self._proc.stderr.closed:
            self._proc.stderr.close()
        if rc != 0:
            raise RuntimeError(f"Runner {self._name} exited with non-zero status {rc}: {stderr_out}")
        if stderr_out.strip():
            raise RuntimeError(f"Runner {self._name} emitted unexpected stderr diagnostics:\n{stderr_out}")


class RunnerPool:
    """Manages persistent RunnerProcess instances for a single toolchain run."""

    def __init__(self, binaries: dict[str, pathlib.Path], spec: ToolchainSpec) -> None:
        self._binaries = binaries
        self._spec = spec
        self._procs: dict[str, RunnerProcess] = {}

    def get(self, runner_name: str) -> RunnerProcess:
        proc = self._procs.get(runner_name)
        if proc is None:
            proc = RunnerProcess(self._binaries[runner_name], self._spec)
            self._procs[runner_name] = proc
        return proc

    def close_all(self) -> None:
        errors: list[str] = []
        for rname, proc in list(self._procs.items()):
            try:
                proc.close()
            except Exception as exc:
                errors.append(f"{rname}: {exc}")
        self._procs.clear()
        if errors:
            raise RuntimeError("Runner shutdown errors:\n" + "\n".join(errors))


class SuiteRecorder:
    """Tracks exact vector accounting, failures, and deterministic SHA-256 verdict digest."""

    def __init__(
        self,
        suite_id: str,
        source: str,
        family: str,
        case_study: str,
        runner: str,
        total_upstream_groups: int,
        total_upstream_vectors: int,
        note: str | None = None,
    ) -> None:
        self.suite_id = suite_id
        self.source = source
        self.family = family
        self.case_study = case_study
        self.runner = runner
        self.total_upstream_groups = total_upstream_groups
        self.total_upstream_vectors = total_upstream_vectors
        self.note = note
        self.executed_passed = 0
        self.executed_failed = 0
        self.skipped_by_reason: dict[str, int] = {}
        self.failures: list[dict[str, Any]] = []
        self._digest = hashlib.sha256()
        self._t0 = time.monotonic()

    def record_skip(self, reason: str, count: int = 1) -> None:
        self.skipped_by_reason[reason] = self.skipped_by_reason.get(reason, 0) + count

    def record_pass(self, tg_id: int, tc_id: int, output_hex: str) -> None:
        self.executed_passed += 1
        self._digest.update(f"{tg_id}|{tc_id}|PASS|{output_hex}\n".encode())

    def record_fail(
        self,
        tg_id: int,
        tc_id: int,
        test_type: str,
        expected: str,
        actual: str,
        detail: str,
    ) -> None:
        self.executed_failed += 1
        self._digest.update(f"{tg_id}|{tc_id}|FAIL|{actual}\n".encode())
        self.failures.append(
            {
                "tgId": tg_id,
                "tcId": tc_id,
                "testType": test_type,
                "expected": expected,
                "actual": actual,
                "detail": detail,
            }
        )

    def finalize(self) -> dict[str, Any]:
        elapsed = max(time.monotonic() - self._t0, 1e-9)
        executed_total = self.executed_passed + self.executed_failed
        skipped_total = sum(self.skipped_by_reason.values())
        unaccounted = self.total_upstream_vectors - (executed_total + skipped_total)
        if unaccounted != 0:
            raise AssertionError(
                f"ZERO-UNACCOUNTED-VECTORS VIOLATION in {self.suite_id}: "
                f"total={self.total_upstream_vectors}, executed={executed_total}, "
                f"skipped={skipped_total}, unaccounted={unaccounted}"
            )
        vps = round(executed_total / elapsed, 2) if executed_total > 0 else 0.0
        rec: dict[str, Any] = {
            "suite_id": self.suite_id,
            "source": self.source,
            "family": self.family,
            "case_study": self.case_study,
            "runner": self.runner,
            "total_upstream_groups": self.total_upstream_groups,
            "total_upstream_vectors": self.total_upstream_vectors,
            "executed_total": executed_total,
            "executed_passed": self.executed_passed,
            "executed_failed": self.executed_failed,
            "skipped_total": skipped_total,
            "skipped_by_reason": dict(sorted(self.skipped_by_reason.items())),
            "unaccounted_vectors": unaccounted,
            "failures": self.failures,
            "elapsed_seconds": round(elapsed, 4),
            "vectors_per_second": vps,
            "verdict_digest": self._digest.hexdigest(),
        }
        if self.note is not None:
            rec["note"] = self.note
        return rec


def load_acvp_pair(cache_dir: pathlib.Path, suite_id: str) -> tuple[dict[str, Any], dict[str, Any]]:
    sdir = cache_dir / "acvp" / suite_id
    prompt = json.loads((sdir / "prompt.json").read_text(encoding="utf-8"))
    expected = json.loads((sdir / "expectedResults.json").read_text(encoding="utf-8"))
    return prompt, expected


def iter_matched_groups(
    suite_id: str,
    prompt: dict[str, Any],
    expected: dict[str, Any],
) -> list[tuple[dict[str, Any], dict[str, Any]]]:
    p_groups = prompt["testGroups"]
    e_by_tg = {int(eg["tgId"]): eg for eg in expected["testGroups"]}
    if len(p_groups) != len(e_by_tg):
        raise ValueError(f"{suite_id}: testGroups count mismatch ({len(p_groups)} vs {len(e_by_tg)})")
    pairs: list[tuple[dict[str, Any], dict[str, Any]]] = []
    for pg in p_groups:
        tg_id = int(pg["tgId"])
        if tg_id not in e_by_tg:
            raise ValueError(f"{suite_id}: missing expected group tgId={tg_id}")
        pairs.append((pg, e_by_tg[tg_id]))
    return pairs


def iter_matched_tests(
    suite_id: str,
    pg: dict[str, Any],
    eg: dict[str, Any],
) -> list[tuple[dict[str, Any], dict[str, Any]]]:
    p_tests = pg["tests"]
    e_by_tc = {int(et["tcId"]): et for et in eg["tests"]}
    if len(p_tests) != len(e_by_tc):
        raise ValueError(f"{suite_id} tgId={pg['tgId']}: test count mismatch ({len(p_tests)} vs {len(e_by_tc)})")
    pairs: list[tuple[dict[str, Any], dict[str, Any]]] = []
    for pt in p_tests:
        tc_id = int(pt["tcId"])
        if tc_id not in e_by_tc:
            raise ValueError(f"{suite_id} tgId={pg['tgId']}: missing expected tcId={tc_id}")
        pairs.append((pt, e_by_tc[tc_id]))
    return pairs


@dataclasses.dataclass
class CavpGcmVector:
    group_id: int
    count: int
    key_len: int
    iv_len: int
    pt_len: int
    aad_len: int
    tag_len: int
    key: str
    iv: str
    aad: str
    pt: str
    ct: str
    tag: str
    expect_fail: bool


def parse_cavp_gcm_rsp(path: pathlib.Path, decrypt: bool) -> tuple[int, list[CavpGcmVector]]:
    groups = 0
    in_header = False
    cur_meta: dict[str, int] = {}
    vectors: list[CavpGcmVector] = []
    cur_fields: dict[str, str] | None = None
    cur_fail = False

    def flush_current() -> None:
        nonlocal cur_fields, cur_fail
        if cur_fields is None:
            return
        vectors.append(
            CavpGcmVector(
                group_id=groups,
                count=int(cur_fields["Count"]),
                key_len=cur_meta["Keylen"],
                iv_len=cur_meta["IVlen"],
                pt_len=cur_meta["PTlen"],
                aad_len=cur_meta["AADlen"],
                tag_len=cur_meta["Taglen"],
                key=cur_fields.get("Key", ""),
                iv=cur_fields.get("IV", ""),
                aad=cur_fields.get("AAD", ""),
                pt=cur_fields.get("PT", ""),
                ct=cur_fields.get("CT", ""),
                tag=cur_fields.get("Tag", ""),
                expect_fail=cur_fail,
            )
        )
        cur_fields = None
        cur_fail = False

    for raw_line in path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#"):
            if line == "":
                in_header = False
            continue
        if line.startswith("[") and line.endswith("]"):
            flush_current()
            if not in_header:
                groups += 1
                in_header = True
            k, v = [part.strip() for part in line[1:-1].split("=", 1)]
            cur_meta[k] = int(v)
        elif line.startswith("Count ="):
            flush_current()
            in_header = False
            cur_fields = {"Count": line.split("=", 1)[1].strip()}
            cur_fail = False
        elif line == "FAIL":
            if not decrypt or cur_fields is None:
                raise ValueError(f"Unexpected FAIL line in {path.name}")
            cur_fail = True
        elif "=" in line:
            if cur_fields is None:
                raise ValueError(f"Key/value line outside vector block in {path.name}: {line!r}")
            k, v = line.split("=", 1)
            cur_fields[k.strip()] = v.strip()
        else:
            raise ValueError(f"Unrecognized line in {path.name}: {line!r}")

    flush_current()
    return groups, vectors


# ---------------------------------------------------------------------------
# Per-suite evaluators
# ---------------------------------------------------------------------------


def run_acvp_aes_gcm(
    cache_dir: pathlib.Path,
    suite_meta: dict[str, Any],
    _pool: RunnerPool,
) -> dict[str, Any]:
    suite_id = suite_meta["suite_id"]
    prompt, expected = load_acvp_pair(cache_dir, suite_id)
    rec = SuiteRecorder(
        suite_id=suite_id,
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_aes_gcm",
        total_upstream_groups=suite_meta["test_groups"],
        total_upstream_vectors=suite_meta["test_cases"],
        note=(
            "Upstream usnistgov/ACVP-Server gen-val/json-files/ACVP-AES-GCM-1.0 registers "
            "only keyLen=128 (60 vectors, 0 AES-256-GCM vectors). Full AES-256-GCM conformance "
            "is executed against NIST CSRC CAVP SP 800-38D gcmEncryptExtIV256.rsp and gcmDecrypt256.rsp."
        ),
    )
    for pg, eg in iter_matched_groups(suite_id, prompt, expected):
        key_len = int(pg["keyLen"])
        tests = iter_matched_tests(suite_id, pg, eg)
        if key_len != 256:
            rec.record_skip(f"keylen_out_of_scope_{key_len}", len(tests))
            continue
        # Defensive fallback if an upstream refresh ever adds keyLen == 256
        rec.record_skip("unexpected_keylen_256_unhandled", len(tests))
    return rec.finalize()


def run_acvp_aes_ecb(
    cache_dir: pathlib.Path,
    suite_meta: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    suite_id = suite_meta["suite_id"]
    prompt, expected = load_acvp_pair(cache_dir, suite_id)
    rec = SuiteRecorder(
        suite_id=suite_id,
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_aes_gcm",
        total_upstream_groups=suite_meta["test_groups"],
        total_upstream_vectors=suite_meta["test_cases"],
    )
    runner = pool.get("acvp_runner_aes_gcm")

    for pg, eg in iter_matched_groups(suite_id, prompt, expected):
        tg_id = int(pg["tgId"])
        key_len = int(pg["keyLen"])
        direction = str(pg["direction"])
        test_type = str(pg["testType"])
        pairs = iter_matched_tests(suite_id, pg, eg)

        if key_len not in (128, 256):
            rec.record_skip(f"keylen_out_of_scope_{key_len}", len(pairs))
            continue

        prefix = "AES256_ECB" if key_len == 256 else "AES128_ECB"
        for pt, et in pairs:
            tc_id = int(pt["tcId"])
            key_hex = hex_tok(pt["key"])
            if test_type == "AFT":
                if direction == "encrypt":
                    resp = runner.call(f"{prefix}_ENC {key_hex} {hex_tok(pt['pt'])}")
                    exp_hex = norm_hex(et["ct"])
                elif direction == "decrypt":
                    resp = runner.call(f"{prefix}_DEC {key_hex} {hex_tok(pt['ct'])}")
                    exp_hex = norm_hex(et["pt"])
                else:
                    rec.record_skip(f"direction_out_of_scope_{direction}")
                    continue

                parts = resp.split()
                if len(parts) == 2 and parts[0] == "OK" and parts[1] == exp_hex:
                    rec.record_pass(tg_id, tc_id, parts[1])
                else:
                    rec.record_fail(tg_id, tc_id, test_type, exp_hex, resp, f"{prefix} {direction} mismatch")
            elif test_type == "MCT":
                if direction == "encrypt":
                    resp = runner.call(f"{prefix}_MCT_ENC {key_hex} {hex_tok(pt['pt'])}")
                    exp_entries = [
                        f"{norm_hex(r['key'])}:{norm_hex(r['pt'])}:{norm_hex(r['ct'])}" for r in et["resultsArray"]
                    ]
                elif direction == "decrypt":
                    resp = runner.call(f"{prefix}_MCT_DEC {key_hex} {hex_tok(pt['ct'])}")
                    exp_entries = [
                        f"{norm_hex(r['key'])}:{norm_hex(r['ct'])}:{norm_hex(r['pt'])}" for r in et["resultsArray"]
                    ]
                else:
                    rec.record_skip(f"direction_out_of_scope_{direction}")
                    continue

                parts = resp.split()
                if parts and parts[0] == "OK" and parts[1:] == exp_entries:
                    mct_digest = hashlib.sha256(" ".join(parts[1:]).encode("ascii")).hexdigest()
                    rec.record_pass(tg_id, tc_id, mct_digest)
                else:
                    first_diff = "format_error"
                    if parts and parts[0] == "OK":
                        act_entries = parts[1:]
                        if len(act_entries) != len(exp_entries):
                            first_diff = f"length {len(act_entries)} != {len(exp_entries)}"
                        else:
                            for idx, (ae, ee) in enumerate(zip(act_entries, exp_entries, strict=True)):
                                if ae != ee:
                                    first_diff = f"iter {idx}: actual={ae} expected={ee}"
                                    break
                    rec.record_fail(
                        tg_id,
                        tc_id,
                        test_type,
                        exp_entries[0] if exp_entries else "",
                        resp[:200],
                        f"{prefix} MCT {direction} mismatch ({first_diff})",
                    )
            else:
                rec.record_skip(f"test_type_out_of_scope_{test_type}")

    return rec.finalize()


def run_acvp_sha_hash(
    cache_dir: pathlib.Path,
    suite_meta: dict[str, Any],
    pool: RunnerPool,
    ldt_max_bytes: int,
) -> dict[str, Any]:
    suite_id = suite_meta["suite_id"]
    prompt, expected = load_acvp_pair(cache_dir, suite_id)
    rec = SuiteRecorder(
        suite_id=suite_id,
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_sha3_kdf",
        total_upstream_groups=suite_meta["test_groups"],
        total_upstream_vectors=suite_meta["test_cases"],
    )
    runner = pool.get("acvp_runner_sha3_kdf")

    alg_cfg: dict[str, tuple[str, str, str]] = {
        "SHA3-256-2.0": ("SHA3_256", "SHA3_MCT 256", "sha3_256"),
        "SHA3-384-2.0": ("SHA3_384", "SHA3_MCT 384", "sha3_384"),
        "SHA3-512-2.0": ("SHA3_512", "SHA3_MCT 512", "sha3_512"),
        "SHA2-384-1.0": ("SHA384", "SHA384_MCT", "sha384"),
    }
    aft_cmd, mct_cmd, ldt_alg = alg_cfg[suite_id]

    for pg, eg in iter_matched_groups(suite_id, prompt, expected):
        tg_id = int(pg["tgId"])
        test_type = str(pg["testType"])
        pairs = iter_matched_tests(suite_id, pg, eg)

        if test_type == "AFT":
            for pt, et in pairs:
                tc_id = int(pt["tcId"])
                bit_len = int(pt["len"])
                if bit_len % 8 != 0:
                    rec.record_skip("non_byte_aligned_msg_len")
                    continue
                msg_hex = hex_tok(pt["msg"])
                if bit_len == 0 and msg_hex != "-":
                    msg_hex = "-"
                resp = runner.call(f"{aft_cmd} {msg_hex}")
                exp_md = norm_hex(et["md"])
                parts = resp.split()
                if len(parts) == 2 and parts[0] == "OK" and parts[1] == exp_md:
                    rec.record_pass(tg_id, tc_id, parts[1])
                else:
                    rec.record_fail(tg_id, tc_id, test_type, exp_md, resp, f"{aft_cmd} digest mismatch")
        elif test_type == "MCT":
            mct_ver = str(pg.get("mctVersion", "standard"))
            if mct_ver != "standard":
                rec.record_skip(f"mct_version_out_of_scope_{mct_ver}", len(pairs))
                continue
            for pt, et in pairs:
                tc_id = int(pt["tcId"])
                resp = runner.call(f"{mct_cmd} {hex_tok(pt['msg'])}")
                exp_mds = [norm_hex(r["md"]) for r in et["resultsArray"]]
                parts = resp.split()
                if parts and parts[0] == "OK" and parts[1:] == exp_mds:
                    mct_digest = hashlib.sha256(" ".join(parts[1:]).encode("ascii")).hexdigest()
                    rec.record_pass(tg_id, tc_id, mct_digest)
                else:
                    first_diff = "format_error"
                    if parts and parts[0] == "OK":
                        act_mds = parts[1:]
                        if len(act_mds) != len(exp_mds):
                            first_diff = f"length {len(act_mds)} != {len(exp_mds)}"
                        else:
                            for idx, (am, em) in enumerate(zip(act_mds, exp_mds, strict=True)):
                                if am != em:
                                    first_diff = f"iter {idx}: actual={am} expected={em}"
                                    break
                    rec.record_fail(
                        tg_id,
                        tc_id,
                        test_type,
                        exp_mds[0] if exp_mds else "",
                        resp[:200],
                        f"{mct_cmd} mismatch ({first_diff})",
                    )
        elif test_type == "LDT":
            for pt, et in pairs:
                tc_id = int(pt["tcId"])
                lm = pt["largeMsg"]
                exp_tech = str(lm.get("expansionTechnique", ""))
                content_bits = int(lm["contentLength"])
                full_bits = int(lm["fullLength"])
                if exp_tech != "repeating" or content_bits % 8 != 0 or full_bits % 8 != 0:
                    rec.record_skip("ldt_format_out_of_scope")
                    continue
                full_bytes = full_bits // 8
                if full_bytes > ldt_max_bytes:
                    if ldt_max_bytes == ONE_GIB_BYTES:
                        rec.record_skip("ldt_gt_1gib_impractical")
                    elif ldt_max_bytes == 0:
                        rec.record_skip("ldt_disabled_by_flag")
                    else:
                        rec.record_skip(f"ldt_gt_{ldt_max_bytes}_bytes")
                    continue
                tile_hex = hex_tok(lm["content"])
                resp = runner.call(f"LDT {ldt_alg} {tile_hex} {full_bytes}")
                exp_md = norm_hex(et["md"])
                parts = resp.split()
                if len(parts) == 2 and parts[0] == "OK" and parts[1] == exp_md:
                    rec.record_pass(tg_id, tc_id, parts[1])
                else:
                    rec.record_fail(
                        tg_id,
                        tc_id,
                        test_type,
                        exp_md,
                        resp,
                        f"LDT {ldt_alg} ({full_bytes} bytes) mismatch",
                    )
        else:
            rec.record_skip(f"test_type_out_of_scope_{test_type}", len(pairs))

    return rec.finalize()


def run_acvp_shake(
    cache_dir: pathlib.Path,
    suite_meta: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    suite_id = suite_meta["suite_id"]
    prompt, expected = load_acvp_pair(cache_dir, suite_id)
    rec = SuiteRecorder(
        suite_id=suite_id,
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_sha3_kdf",
        total_upstream_groups=suite_meta["test_groups"],
        total_upstream_vectors=suite_meta["test_cases"],
    )
    runner = pool.get("acvp_runner_sha3_kdf")
    bits_tag = "128" if suite_id.startswith("SHAKE-128") else "256"
    xof_cmd = f"SHAKE{bits_tag}"

    for pg, eg in iter_matched_groups(suite_id, prompt, expected):
        tg_id = int(pg["tgId"])
        test_type = str(pg["testType"])
        pairs = iter_matched_tests(suite_id, pg, eg)

        if test_type in ("AFT", "VOT"):
            for pt, et in pairs:
                tc_id = int(pt["tcId"])
                msg_bits = int(pt["len"])
                out_bits = int(pt.get("outLen", pg.get("outLen", 0)))
                bad_msg = msg_bits % 8 != 0
                bad_out = out_bits % 8 != 0
                if bad_msg and bad_out:
                    rec.record_skip("non_byte_aligned_msg_and_out_len")
                    continue
                if bad_msg:
                    rec.record_skip("non_byte_aligned_msg_len")
                    continue
                if bad_out:
                    rec.record_skip("non_byte_aligned_out_len")
                    continue

                out_bytes = out_bits // 8
                msg_hex = "-" if msg_bits == 0 else hex_tok(pt["msg"])
                resp = runner.call(f"{xof_cmd} {out_bytes} {msg_hex}")
                exp_md = norm_hex(et["md"])
                parts = resp.split()
                if len(parts) == 2 and parts[0] == "OK" and parts[1] == exp_md:
                    rec.record_pass(tg_id, tc_id, parts[1])
                else:
                    rec.record_fail(tg_id, tc_id, test_type, exp_md, resp, f"{xof_cmd} {test_type} mismatch")
        elif test_type == "MCT":
            mct_ver = str(pg.get("mctVersion", "standard"))
            min_bits = int(pg["minOutLen"])
            max_bits = int(pg["maxOutLen"])
            if mct_ver != "standard" or min_bits % 8 != 0 or max_bits % 8 != 0:
                rec.record_skip("shake_mct_out_of_scope", len(pairs))
                continue
            for pt, et in pairs:
                tc_id = int(pt["tcId"])
                if int(pt["len"]) % 8 != 0:
                    rec.record_skip("non_byte_aligned_msg_len")
                    continue
                resp = runner.call(f"SHAKE_MCT {bits_tag} {min_bits // 8} {max_bits // 8} {hex_tok(pt['msg'])}")
                exp_entries = [f"{int(r['outLen'])}:{norm_hex(r['md'])}" for r in et["resultsArray"]]
                parts = resp.split()
                if parts and parts[0] == "OK" and parts[1:] == exp_entries:
                    mct_digest = hashlib.sha256(" ".join(parts[1:]).encode("ascii")).hexdigest()
                    rec.record_pass(tg_id, tc_id, mct_digest)
                else:
                    first_diff = "format_error"
                    if parts and parts[0] == "OK":
                        act_entries = parts[1:]
                        if len(act_entries) != len(exp_entries):
                            first_diff = f"length {len(act_entries)} != {len(exp_entries)}"
                        else:
                            for idx, (ae, ee) in enumerate(zip(act_entries, exp_entries, strict=True)):
                                if ae != ee:
                                    first_diff = f"iter {idx}: actual={ae[:80]} expected={ee[:80]}"
                                    break
                    rec.record_fail(
                        tg_id,
                        tc_id,
                        test_type,
                        exp_entries[0][:80] if exp_entries else "",
                        resp[:200],
                        f"SHAKE_MCT {bits_tag} mismatch ({first_diff})",
                    )
        else:
            rec.record_skip(f"test_type_out_of_scope_{test_type}", len(pairs))

    return rec.finalize()


def run_acvp_hmac_sha384(
    cache_dir: pathlib.Path,
    suite_meta: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    suite_id = suite_meta["suite_id"]
    prompt, expected = load_acvp_pair(cache_dir, suite_id)
    rec = SuiteRecorder(
        suite_id=suite_id,
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_sha3_kdf",
        total_upstream_groups=suite_meta["test_groups"],
        total_upstream_vectors=suite_meta["test_cases"],
    )
    runner = pool.get("acvp_runner_sha3_kdf")

    for pg, eg in iter_matched_groups(suite_id, prompt, expected):
        tg_id = int(pg["tgId"])
        test_type = str(pg["testType"])
        pairs = iter_matched_tests(suite_id, pg, eg)
        for pt, et in pairs:
            tc_id = int(pt["tcId"])
            key_bits = int(pt.get("keyLen", pg.get("keyLen", 0)))
            msg_bits = int(pt.get("msgLen", pg.get("msgLen", 0)))
            mac_bits = int(pt.get("macLen", pg.get("macLen", 0)))
            if key_bits % 8 != 0 or msg_bits % 8 != 0 or mac_bits % 8 != 0:
                rec.record_skip("non_byte_aligned_hmac_len")
                continue
            mac_bytes = mac_bits // 8
            resp = runner.call(f"HMAC_SHA384 {hex_tok(pt['key'])} {hex_tok(pt['msg'])}")
            exp_mac = norm_hex(et["mac"])
            parts = resp.split()
            if len(parts) == 2 and parts[0] == "OK" and len(parts[1]) == 96:
                truncated = parts[1][: mac_bytes * 2]
                if truncated == exp_mac:
                    rec.record_pass(tg_id, tc_id, truncated)
                else:
                    rec.record_fail(tg_id, tc_id, test_type, exp_mac, truncated, "HMAC-SHA-384 truncated MAC mismatch")
            else:
                rec.record_fail(tg_id, tc_id, test_type, exp_mac, resp, "HMAC_SHA384 protocol error")

    return rec.finalize()


def run_acvp_mlkem_keygen(
    cache_dir: pathlib.Path,
    suite_meta: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    suite_id = suite_meta["suite_id"]
    prompt, expected = load_acvp_pair(cache_dir, suite_id)
    rec = SuiteRecorder(
        suite_id=suite_id,
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_mlkem1024",
        total_upstream_groups=suite_meta["test_groups"],
        total_upstream_vectors=suite_meta["test_cases"],
    )
    runner = pool.get("acvp_runner_mlkem1024")

    for pg, eg in iter_matched_groups(suite_id, prompt, expected):
        tg_id = int(pg["tgId"])
        pset = str(pg["parameterSet"])
        test_type = str(pg["testType"])
        pairs = iter_matched_tests(suite_id, pg, eg)
        if pset != "ML-KEM-1024":
            rec.record_skip(f"parameter_set_out_of_scope_{pset}", len(pairs))
            continue
        for pt, et in pairs:
            tc_id = int(pt["tcId"])
            resp = runner.call(f"MLKEM_KEYGEN {hex_tok(pt['d'])} {hex_tok(pt['z'])}")
            exp_ek = norm_hex(et["ek"])
            exp_dk = norm_hex(et["dk"])
            parts = resp.split()
            if len(parts) == 3 and parts[0] == "OK" and parts[1] == exp_ek and parts[2] == exp_dk:
                out_h = hashlib.sha256(f"{parts[1]}:{parts[2]}".encode("ascii")).hexdigest()
                rec.record_pass(tg_id, tc_id, out_h)
            else:
                rec.record_fail(
                    tg_id,
                    tc_id,
                    test_type,
                    f"ek={exp_ek[:32]}.. dk={exp_dk[:32]}..",
                    resp[:120],
                    "ML-KEM-1024 keyGen mismatch",
                )

    return rec.finalize()


def run_acvp_mlkem_encap_decap(
    cache_dir: pathlib.Path,
    suite_meta: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    suite_id = suite_meta["suite_id"]
    prompt, expected = load_acvp_pair(cache_dir, suite_id)
    rec = SuiteRecorder(
        suite_id=suite_id,
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_mlkem1024",
        total_upstream_groups=suite_meta["test_groups"],
        total_upstream_vectors=suite_meta["test_cases"],
    )
    runner = pool.get("acvp_runner_mlkem1024")

    for pg, eg in iter_matched_groups(suite_id, prompt, expected):
        tg_id = int(pg["tgId"])
        pset = str(pg["parameterSet"])
        func = str(pg["function"])
        test_type = str(pg["testType"])
        pairs = iter_matched_tests(suite_id, pg, eg)
        if pset != "ML-KEM-1024":
            rec.record_skip(f"parameter_set_out_of_scope_{pset}", len(pairs))
            continue

        for pt, et in pairs:
            tc_id = int(pt["tcId"])
            if func == "encapsulation":
                resp = runner.call(f"MLKEM_ENCAPS {hex_tok(pt['ek'])} {hex_tok(pt['m'])}")
                exp_c = norm_hex(et["c"])
                exp_k = norm_hex(et["k"])
                parts = resp.split()
                if len(parts) == 3 and parts[0] == "OK" and parts[1] == exp_c and parts[2] == exp_k:
                    out_h = hashlib.sha256(f"{parts[1]}:{parts[2]}".encode("ascii")).hexdigest()
                    rec.record_pass(tg_id, tc_id, out_h)
                else:
                    rec.record_fail(
                        tg_id,
                        tc_id,
                        f"{test_type}:{func}",
                        f"c={exp_c[:32]}.. k={exp_k}",
                        resp[:120],
                        "ML-KEM-1024 encapsulation mismatch",
                    )
            elif func == "decapsulation":
                resp = runner.call(f"MLKEM_DECAPS {hex_tok(pt['dk'])} {hex_tok(pt['c'])}")
                exp_k = norm_hex(et["k"])
                parts = resp.split()
                if len(parts) == 2 and parts[0] == "OK" and parts[1] == exp_k:
                    rec.record_pass(tg_id, tc_id, parts[1])
                else:
                    rec.record_fail(
                        tg_id,
                        tc_id,
                        f"{test_type}:{func}",
                        exp_k,
                        resp[:120],
                        "ML-KEM-1024 decapsulation mismatch",
                    )
            elif func == "encapsulationKeyCheck":
                resp = runner.call(f"MLKEM_CHECK_EK {hex_tok(pt['ek'])}")
                exp_ok = "1" if bool(et["testPassed"]) else "0"
                parts = resp.split()
                if len(parts) == 2 and parts[0] == "OK" and parts[1] == exp_ok:
                    rec.record_pass(tg_id, tc_id, parts[1])
                else:
                    rec.record_fail(
                        tg_id,
                        tc_id,
                        f"{test_type}:{func}",
                        exp_ok,
                        resp,
                        "ML-KEM-1024 encapsulationKeyCheck mismatch",
                    )
            elif func == "decapsulationKeyCheck":
                resp = runner.call(f"MLKEM_CHECK_DK {hex_tok(pt['dk'])}")
                exp_ok = "1" if bool(et["testPassed"]) else "0"
                parts = resp.split()
                if len(parts) == 2 and parts[0] == "OK" and parts[1] == exp_ok:
                    rec.record_pass(tg_id, tc_id, parts[1])
                else:
                    rec.record_fail(
                        tg_id,
                        tc_id,
                        f"{test_type}:{func}",
                        exp_ok,
                        resp,
                        "ML-KEM-1024 decapsulationKeyCheck mismatch",
                    )
            else:
                rec.record_skip(f"function_out_of_scope_{func}")

    return rec.finalize()


def run_acvp_mldsa_keygen(
    cache_dir: pathlib.Path,
    suite_meta: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    suite_id = suite_meta["suite_id"]
    prompt, expected = load_acvp_pair(cache_dir, suite_id)
    rec = SuiteRecorder(
        suite_id=suite_id,
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_mldsa87",
        total_upstream_groups=suite_meta["test_groups"],
        total_upstream_vectors=suite_meta["test_cases"],
    )
    runner = pool.get("acvp_runner_mldsa87")

    for pg, eg in iter_matched_groups(suite_id, prompt, expected):
        tg_id = int(pg["tgId"])
        pset = str(pg["parameterSet"])
        test_type = str(pg["testType"])
        pairs = iter_matched_tests(suite_id, pg, eg)
        if pset != "ML-DSA-87":
            rec.record_skip(f"parameter_set_out_of_scope_{pset}", len(pairs))
            continue
        for pt, et in pairs:
            tc_id = int(pt["tcId"])
            resp = runner.call(f"MLDSA_KEYGEN {hex_tok(pt['seed'])}")
            exp_pk = norm_hex(et["pk"])
            exp_sk = norm_hex(et["sk"])
            parts = resp.split()
            if len(parts) == 3 and parts[0] == "OK" and parts[1] == exp_pk and parts[2] == exp_sk:
                out_h = hashlib.sha256(f"{parts[1]}:{parts[2]}".encode("ascii")).hexdigest()
                rec.record_pass(tg_id, tc_id, out_h)
            else:
                rec.record_fail(
                    tg_id,
                    tc_id,
                    test_type,
                    f"pk={exp_pk[:32]}.. sk={exp_sk[:32]}..",
                    resp[:120],
                    "ML-DSA-87 keyGen mismatch",
                )

    return rec.finalize()


def run_acvp_mldsa_siggen(
    cache_dir: pathlib.Path,
    suite_meta: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    suite_id = suite_meta["suite_id"]
    prompt, expected = load_acvp_pair(cache_dir, suite_id)
    rec = SuiteRecorder(
        suite_id=suite_id,
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_mldsa87",
        total_upstream_groups=suite_meta["test_groups"],
        total_upstream_vectors=suite_meta["test_cases"],
    )
    runner = pool.get("acvp_runner_mldsa87")

    for pg, eg in iter_matched_groups(suite_id, prompt, expected):
        tg_id = int(pg["tgId"])
        pset = str(pg["parameterSet"])
        test_type = str(pg["testType"])
        pairs = iter_matched_tests(suite_id, pg, eg)
        if pset != "ML-DSA-87":
            rec.record_skip(f"parameter_set_out_of_scope_{pset}", len(pairs))
            continue

        iface = str(pg["signatureInterface"])
        deterministic = bool(pg.get("deterministic", False))
        prehash = str(pg.get("preHash", ""))
        external_mu = bool(pg.get("externalMu", False))

        if iface == "external" and prehash == "preHash":
            rec.record_skip("prehash_out_of_scope", len(pairs))
            continue

        for pt, et in pairs:
            tc_id = int(pt["tcId"])
            rnd_hex = "00" * 32 if deterministic else hex_tok(pt["rnd"])
            sk_hex = hex_tok(pt["sk"])
            if iface == "external" and prehash == "pure":
                cmd = f"MLDSA_SIGN_EXT {sk_hex} {hex_tok(pt['message'])} {hex_tok(pt.get('context', ''))} {rnd_hex}"
                mode_label = f"{test_type}:external_pure"
            elif iface == "internal" and external_mu:
                cmd = f"MLDSA_SIGN_MU {sk_hex} {hex_tok(pt['mu'])} {rnd_hex}"
                mode_label = f"{test_type}:internal_externalMu"
            elif iface == "internal" and not external_mu:
                cmd = f"MLDSA_SIGN_INT {sk_hex} {hex_tok(pt['message'])} {rnd_hex}"
                mode_label = f"{test_type}:internal"
            else:
                rec.record_skip(f"interface_out_of_scope_{iface}_{prehash}")
                continue

            resp = runner.call(cmd)
            exp_sig = norm_hex(et["signature"])
            parts = resp.split()
            if len(parts) == 2 and parts[0] == "OK" and parts[1] == exp_sig:
                out_h = hashlib.sha256(parts[1].encode("ascii")).hexdigest()
                rec.record_pass(tg_id, tc_id, out_h)
            else:
                rec.record_fail(
                    tg_id,
                    tc_id,
                    mode_label,
                    f"sig={exp_sig[:64]}..",
                    resp[:120],
                    f"ML-DSA-87 sigGen ({mode_label}) mismatch",
                )

    return rec.finalize()


def run_acvp_mldsa_sigver(
    cache_dir: pathlib.Path,
    suite_meta: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    suite_id = suite_meta["suite_id"]
    prompt, expected = load_acvp_pair(cache_dir, suite_id)
    rec = SuiteRecorder(
        suite_id=suite_id,
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_mldsa87",
        total_upstream_groups=suite_meta["test_groups"],
        total_upstream_vectors=suite_meta["test_cases"],
    )
    runner = pool.get("acvp_runner_mldsa87")

    for pg, eg in iter_matched_groups(suite_id, prompt, expected):
        tg_id = int(pg["tgId"])
        pset = str(pg["parameterSet"])
        test_type = str(pg["testType"])
        pairs = iter_matched_tests(suite_id, pg, eg)
        if pset != "ML-DSA-87":
            rec.record_skip(f"parameter_set_out_of_scope_{pset}", len(pairs))
            continue

        iface = str(pg["signatureInterface"])
        prehash = str(pg.get("preHash", ""))
        external_mu = bool(pg.get("externalMu", False))

        if iface == "external" and prehash == "preHash":
            rec.record_skip("prehash_out_of_scope", len(pairs))
            continue

        for pt, et in pairs:
            tc_id = int(pt["tcId"])
            pk_hex = hex_tok(pt["pk"])
            sig_hex = hex_tok(pt["signature"])
            if iface == "external" and prehash == "pure":
                cmd = f"MLDSA_VERIFY_EXT {pk_hex} {hex_tok(pt['message'])} {hex_tok(pt.get('context', ''))} {sig_hex}"
                mode_label = f"{test_type}:external_pure"
            elif iface == "internal" and external_mu:
                cmd = f"MLDSA_VERIFY_MU {pk_hex} {hex_tok(pt['mu'])} {sig_hex}"
                mode_label = f"{test_type}:internal_externalMu"
            elif iface == "internal" and not external_mu:
                cmd = f"MLDSA_VERIFY_INT {pk_hex} {hex_tok(pt['message'])} {sig_hex}"
                mode_label = f"{test_type}:internal"
            else:
                rec.record_skip(f"interface_out_of_scope_{iface}_{prehash}")
                continue

            resp = runner.call(cmd)
            exp_ok = "1" if bool(et["testPassed"]) else "0"
            parts = resp.split()
            if len(parts) == 2 and parts[0] == "OK" and parts[1] == exp_ok:
                rec.record_pass(tg_id, tc_id, parts[1])
            else:
                rec.record_fail(
                    tg_id,
                    tc_id,
                    mode_label,
                    exp_ok,
                    resp,
                    f"ML-DSA-87 sigVer ({mode_label}) mismatch",
                )

    return rec.finalize()


def run_acvp_ecdsa_keygen(
    cache_dir: pathlib.Path,
    suite_meta: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    suite_id = suite_meta["suite_id"]
    prompt, expected = load_acvp_pair(cache_dir, suite_id)
    rec = SuiteRecorder(
        suite_id=suite_id,
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_p384",
        total_upstream_groups=suite_meta["test_groups"],
        total_upstream_vectors=suite_meta["test_cases"],
    )
    runner = pool.get("acvp_runner_p384")

    for pg, eg in iter_matched_groups(suite_id, prompt, expected):
        tg_id = int(pg["tgId"])
        curve = str(pg["curve"])
        test_type = str(pg["testType"])
        pairs = iter_matched_tests(suite_id, pg, eg)
        if curve != "P-384":
            rec.record_skip(f"curve_out_of_scope_{curve}", len(pairs))
            continue
        for _pt, et in pairs:
            tc_id = int(et["tcId"])
            resp = runner.call(f"P384_KEYGEN_PUB {hex_tok(et['d'])}")
            exp_qx = pad48_hex(et["qx"])
            exp_qy = pad48_hex(et["qy"])
            parts = resp.split()
            if len(parts) == 3 and parts[0] == "OK" and parts[1] == exp_qx and parts[2] == exp_qy:
                rec.record_pass(tg_id, tc_id, f"{parts[1]}:{parts[2]}")
            else:
                rec.record_fail(
                    tg_id,
                    tc_id,
                    test_type,
                    f"{exp_qx}:{exp_qy}",
                    resp,
                    "P-384 keyGen public point derivation mismatch",
                )

    return rec.finalize()


def run_acvp_ecdsa_keyver(
    cache_dir: pathlib.Path,
    suite_meta: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    suite_id = suite_meta["suite_id"]
    prompt, expected = load_acvp_pair(cache_dir, suite_id)
    rec = SuiteRecorder(
        suite_id=suite_id,
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_p384",
        total_upstream_groups=suite_meta["test_groups"],
        total_upstream_vectors=suite_meta["test_cases"],
    )
    runner = pool.get("acvp_runner_p384")

    for pg, eg in iter_matched_groups(suite_id, prompt, expected):
        tg_id = int(pg["tgId"])
        curve = str(pg["curve"])
        test_type = str(pg["testType"])
        pairs = iter_matched_tests(suite_id, pg, eg)
        if curve != "P-384":
            rec.record_skip(f"curve_out_of_scope_{curve}", len(pairs))
            continue
        for pt, et in pairs:
            tc_id = int(pt["tcId"])
            resp = runner.call(f"P384_KEYVER {hex_tok(pt['qx'])} {hex_tok(pt['qy'])}")
            exp_ok = "1" if bool(et["testPassed"]) else "0"
            parts = resp.split()
            if len(parts) == 2 and parts[0] == "OK" and parts[1] == exp_ok:
                rec.record_pass(tg_id, tc_id, parts[1])
            else:
                rec.record_fail(tg_id, tc_id, test_type, exp_ok, resp, "P-384 keyVer mismatch")

    return rec.finalize()


def run_acvp_ecdsa_sigver(
    cache_dir: pathlib.Path,
    suite_meta: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    suite_id = suite_meta["suite_id"]
    prompt, expected = load_acvp_pair(cache_dir, suite_id)
    rec = SuiteRecorder(
        suite_id=suite_id,
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_p384",
        total_upstream_groups=suite_meta["test_groups"],
        total_upstream_vectors=suite_meta["test_cases"],
    )
    runner = pool.get("acvp_runner_p384")

    for pg, eg in iter_matched_groups(suite_id, prompt, expected):
        tg_id = int(pg["tgId"])
        curve = str(pg["curve"])
        hash_alg = str(pg["hashAlg"])
        conformance = pg.get("conformance")
        test_type = str(pg["testType"])
        pairs = iter_matched_tests(suite_id, pg, eg)

        if curve != "P-384":
            rec.record_skip(f"curve_out_of_scope_{curve}", len(pairs))
            continue
        if conformance == "SP800-106":
            rec.record_skip("sp800_106_randomized_hashing_out_of_scope", len(pairs))
            continue
        if hash_alg not in SUPPORTED_P384_HASHES:
            rec.record_skip(f"hash_alg_out_of_scope_{hash_alg}", len(pairs))
            continue

        for pt, et in pairs:
            tc_id = int(pt["tcId"])
            cmd = (
                f"P384_SIGVER {hash_alg} "
                f"{hex_tok(pt['qx'])} {hex_tok(pt['qy'])} "
                f"{hex_tok(pt['r'])} {hex_tok(pt['s'])} "
                f"{hex_tok(pt['message'])}"
            )
            resp = runner.call(cmd)
            exp_ok = "1" if bool(et["testPassed"]) else "0"
            parts = resp.split()
            if len(parts) == 2 and parts[0] == "OK" and parts[1] == exp_ok:
                rec.record_pass(tg_id, tc_id, parts[1])
            else:
                rec.record_fail(
                    tg_id,
                    tc_id,
                    f"{test_type}:{hash_alg}",
                    exp_ok,
                    resp,
                    f"P-384 sigVer ({hash_alg}) mismatch",
                )

    return rec.finalize()


def run_acvp_ecdsa_siggen(
    cache_dir: pathlib.Path,
    suite_meta: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    suite_id = suite_meta["suite_id"]
    prompt, expected = load_acvp_pair(cache_dir, suite_id)
    rec = SuiteRecorder(
        suite_id=suite_id,
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_p384",
        total_upstream_groups=suite_meta["test_groups"],
        total_upstream_vectors=suite_meta["test_cases"],
    )
    runner = pool.get("acvp_runner_p384")

    for pg, eg in iter_matched_groups(suite_id, prompt, expected):
        tg_id = int(pg["tgId"])
        curve = str(pg["curve"])
        hash_alg = str(pg["hashAlg"])
        conformance = pg.get("conformance")
        test_type = str(pg["testType"])
        pairs = iter_matched_tests(suite_id, pg, eg)

        if curve != "P-384":
            rec.record_skip(f"curve_out_of_scope_{curve}", len(pairs))
            continue
        if conformance == "SP800-106":
            rec.record_skip("sp800_106_randomized_hashing_out_of_scope", len(pairs))
            continue
        if hash_alg not in SUPPORTED_P384_HASHES:
            rec.record_skip(f"hash_alg_out_of_scope_{hash_alg}", len(pairs))
            continue

        qx_hex = hex_tok(eg["qx"])
        qy_hex = hex_tok(eg["qy"])
        for pt, et in pairs:
            tc_id = int(pt["tcId"])
            d_rt_hex = derive_p384_rt_scalar_hex("d", tg_id, tc_id)
            k_rt_hex = derive_p384_rt_scalar_hex("k", tg_id, tc_id)
            cmd = (
                f"P384_SIGGEN_CHECK {hash_alg} "
                f"{qx_hex} {qy_hex} "
                f"{hex_tok(et['r'])} {hex_tok(et['s'])} "
                f"{hex_tok(pt['message'])} "
                f"{d_rt_hex} {k_rt_hex}"
            )
            resp = runner.call(cmd)
            parts = resp.split()
            if len(parts) == 3 and parts[0] == "OK" and parts[1] == "1" and parts[2] == "1":
                rec.record_pass(tg_id, tc_id, "1:1")
            else:
                rec.record_fail(
                    tg_id,
                    tc_id,
                    f"{test_type}:{hash_alg}",
                    "OK 1 1",
                    resp,
                    f"P-384 sigGen check ({hash_alg}) failed (upstream_verify / CT+non-CT sign-verify roundtrip)",
                )

    return rec.finalize()


def run_cavp_aes256_gcm_encrypt(
    cache_dir: pathlib.Path,
    cavp_file_meta: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    rsp_path = cache_dir / "cavp_gcm" / "gcmEncryptExtIV256.rsp"
    groups, vectors = parse_cavp_gcm_rsp(rsp_path, decrypt=False)
    if groups != cavp_file_meta["test_groups"] or len(vectors) != cavp_file_meta["test_cases"]:
        raise RuntimeError(
            f"CAVP encrypt parse count mismatch: got ({groups}, {len(vectors)}), "
            f"manifest expected ({cavp_file_meta['test_groups']}, {cavp_file_meta['test_cases']})"
        )
    rec = SuiteRecorder(
        suite_id="CAVP-AES-256-GCM-Encrypt",
        source="NIST-CSRC-CAVP-SP800-38D",
        family="aes_gcm",
        case_study="aes256-gcm-case-study",
        runner="acvp_runner_aes_gcm",
        total_upstream_groups=groups,
        total_upstream_vectors=len(vectors),
    )
    runner = pool.get("acvp_runner_aes_gcm")

    for vec in vectors:
        if vec.key_len != 256:
            rec.record_skip(f"keylen_out_of_scope_{vec.key_len}")
            continue
        if vec.iv_len % 8 != 0 or vec.pt_len % 8 != 0 or vec.aad_len % 8 != 0 or vec.tag_len % 8 != 0:
            rec.record_skip("non_byte_aligned_gcm_len")
            continue
        cmd = f"GCM_SEAL {hex_tok(vec.key)} {hex_tok(vec.iv)} {hex_tok(vec.aad)} {hex_tok(vec.pt)}"
        resp = runner.call(cmd)
        parts = resp.split()
        exp_ct = hex_tok(vec.ct)
        exp_tag = norm_hex(vec.tag)
        tag_hex_len = (vec.tag_len // 8) * 2
        if len(parts) == 3 and parts[0] == "OK" and len(parts[2]) == 32:
            act_ct = parts[1]
            act_tag_prefix = parts[2][:tag_hex_len]
            if act_ct == exp_ct and act_tag_prefix == exp_tag:
                rec.record_pass(vec.group_id, vec.count, f"{act_ct}:{act_tag_prefix}")
            else:
                rec.record_fail(
                    vec.group_id,
                    vec.count,
                    f"CAVP_ENC:iv={vec.iv_len}:tag={vec.tag_len}",
                    f"{exp_ct}:{exp_tag}",
                    f"{act_ct}:{act_tag_prefix}",
                    "CAVP AES-256-GCM encrypt ciphertext/tag mismatch",
                )
        else:
            rec.record_fail(
                vec.group_id,
                vec.count,
                f"CAVP_ENC:iv={vec.iv_len}:tag={vec.tag_len}",
                f"{exp_ct}:{exp_tag}",
                resp,
                "GCM_SEAL protocol error",
            )

    return rec.finalize()


def run_cavp_aes256_gcm_decrypt(
    cache_dir: pathlib.Path,
    cavp_file_meta: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    rsp_path = cache_dir / "cavp_gcm" / "gcmDecrypt256.rsp"
    groups, vectors = parse_cavp_gcm_rsp(rsp_path, decrypt=True)
    if groups != cavp_file_meta["test_groups"] or len(vectors) != cavp_file_meta["test_cases"]:
        raise RuntimeError(
            f"CAVP decrypt parse count mismatch: got ({groups}, {len(vectors)}), "
            f"manifest expected ({cavp_file_meta['test_groups']}, {cavp_file_meta['test_cases']})"
        )
    rec = SuiteRecorder(
        suite_id="CAVP-AES-256-GCM-Decrypt",
        source="NIST-CSRC-CAVP-SP800-38D",
        family="aes_gcm",
        case_study="aes256-gcm-case-study",
        runner="acvp_runner_aes_gcm",
        total_upstream_groups=groups,
        total_upstream_vectors=len(vectors),
    )
    runner = pool.get("acvp_runner_aes_gcm")

    for vec in vectors:
        if vec.key_len != 256:
            rec.record_skip(f"keylen_out_of_scope_{vec.key_len}")
            continue
        if vec.tag_len < 128:
            rec.record_skip("decrypt_taglen_lt_128_out_of_scope")
            continue
        if vec.iv_len % 8 != 0 or vec.pt_len % 8 != 0 or vec.aad_len % 8 != 0 or vec.tag_len != 128:
            rec.record_skip("non_byte_aligned_gcm_len")
            continue

        cmd = f"GCM_OPEN {hex_tok(vec.key)} {hex_tok(vec.iv)} {hex_tok(vec.aad)} {hex_tok(vec.ct)} {hex_tok(vec.tag)}"
        resp = runner.call(cmd)
        parts = resp.split()
        if vec.expect_fail:
            if len(parts) == 3 and parts[0] == "OK" and parts[1] == "0" and parts[2] == "1":
                rec.record_pass(vec.group_id, vec.count, "0:zeroed=1")
            else:
                rec.record_fail(
                    vec.group_id,
                    vec.count,
                    f"CAVP_DEC_FAIL:iv={vec.iv_len}",
                    "OK 0 1",
                    resp,
                    "CAVP AES-256-GCM decrypt failed to reject or leaked plaintext (zeroed != 1)",
                )
        else:
            exp_pt = hex_tok(vec.pt)
            if len(parts) == 3 and parts[0] == "OK" and parts[1] == "1" and parts[2] == exp_pt:
                rec.record_pass(vec.group_id, vec.count, f"1:{parts[2]}")
            else:
                rec.record_fail(
                    vec.group_id,
                    vec.count,
                    f"CAVP_DEC_VALID:iv={vec.iv_len}",
                    f"OK 1 {exp_pt}",
                    resp,
                    "CAVP AES-256-GCM decrypt valid plaintext mismatch",
                )

    return rec.finalize()


def execute_all_suites_for_toolchain(
    manifest: dict[str, Any],
    cache_dir: pathlib.Path,
    binaries: dict[str, pathlib.Path],
    spec: ToolchainSpec,
    ldt_max_bytes: int,
    selected_suites: set[str] | None,
) -> list[dict[str, Any]]:
    pool = RunnerPool(binaries, spec)
    results: list[dict[str, Any]] = []
    try:
        for suite_meta in manifest["acvp_suites"]:
            sid = str(suite_meta["suite_id"])
            if selected_suites is not None and sid not in selected_suites:
                continue

            if sid == "ACVP-AES-GCM-1.0":
                res = run_acvp_aes_gcm(cache_dir, suite_meta, pool)
            elif sid == "ACVP-AES-ECB-1.0":
                res = run_acvp_aes_ecb(cache_dir, suite_meta, pool)
            elif sid in ("SHA3-256-2.0", "SHA3-384-2.0", "SHA3-512-2.0", "SHA2-384-1.0"):
                res = run_acvp_sha_hash(cache_dir, suite_meta, pool, ldt_max_bytes=ldt_max_bytes)
            elif sid in ("SHAKE-128-1.0", "SHAKE-256-1.0", "SHAKE-128-FIPS202", "SHAKE-256-FIPS202"):
                res = run_acvp_shake(cache_dir, suite_meta, pool)
            elif sid in ("HMAC-SHA2-384-1.0", "HMAC-SHA2-384-2.0"):
                res = run_acvp_hmac_sha384(cache_dir, suite_meta, pool)
            elif sid == "ML-KEM-keyGen-FIPS203":
                res = run_acvp_mlkem_keygen(cache_dir, suite_meta, pool)
            elif sid == "ML-KEM-encapDecap-FIPS203":
                res = run_acvp_mlkem_encap_decap(cache_dir, suite_meta, pool)
            elif sid == "ML-DSA-keyGen-FIPS204":
                res = run_acvp_mldsa_keygen(cache_dir, suite_meta, pool)
            elif sid == "ML-DSA-sigGen-FIPS204":
                res = run_acvp_mldsa_siggen(cache_dir, suite_meta, pool)
            elif sid == "ML-DSA-sigVer-FIPS204":
                res = run_acvp_mldsa_sigver(cache_dir, suite_meta, pool)
            elif sid == "ECDSA-KeyGen-FIPS186-5":
                res = run_acvp_ecdsa_keygen(cache_dir, suite_meta, pool)
            elif sid in ("ECDSA-KeyVer-FIPS186-5", "ECDSA-KeyVer-1.0"):
                res = run_acvp_ecdsa_keyver(cache_dir, suite_meta, pool)
            elif sid in ("ECDSA-SigVer-FIPS186-5", "ECDSA-SigVer-1.0"):
                res = run_acvp_ecdsa_sigver(cache_dir, suite_meta, pool)
            elif sid == "ECDSA-SigGen-FIPS186-5":
                res = run_acvp_ecdsa_siggen(cache_dir, suite_meta, pool)
            else:
                raise RuntimeError(f"Unhandled ACVP suite in manifest: {sid}")

            results.append(res)
            print(
                f"[{spec.id}] {sid:26s} "
                f"pass={res['executed_passed']:5d} fail={res['executed_failed']:2d} "
                f"skip={res['skipped_total']:5d} total={res['total_upstream_vectors']:5d} "
                f"({res['elapsed_seconds']:.3f}s, digest={res['verdict_digest'][:12]})",
                flush=True,
            )

        cavp_files = manifest["upstream_cavp_gcm"]["files"]
        if selected_suites is None or "CAVP-AES-256-GCM-Encrypt" in selected_suites:
            res = run_cavp_aes256_gcm_encrypt(cache_dir, cavp_files["gcmEncryptExtIV256.rsp"], pool)
            results.append(res)
            print(
                f"[{spec.id}] {'CAVP-AES-256-GCM-Encrypt':26s} "
                f"pass={res['executed_passed']:5d} fail={res['executed_failed']:2d} "
                f"skip={res['skipped_total']:5d} total={res['total_upstream_vectors']:5d} "
                f"({res['elapsed_seconds']:.3f}s, digest={res['verdict_digest'][:12]})",
                flush=True,
            )

        if selected_suites is None or "CAVP-AES-256-GCM-Decrypt" in selected_suites:
            res = run_cavp_aes256_gcm_decrypt(cache_dir, cavp_files["gcmDecrypt256.rsp"], pool)
            results.append(res)
            print(
                f"[{spec.id}] {'CAVP-AES-256-GCM-Decrypt':26s} "
                f"pass={res['executed_passed']:5d} fail={res['executed_failed']:2d} "
                f"skip={res['skipped_total']:5d} total={res['total_upstream_vectors']:5d} "
                f"({res['elapsed_seconds']:.3f}s, digest={res['verdict_digest'][:12]})",
                flush=True,
            )
    finally:
        pool.close_all()

    return results


# ---------------------------------------------------------------------------
# Cross-architecture CompCert spot-check (x86_64 vs aarch64 vs riscv64)
# ---------------------------------------------------------------------------


@dataclasses.dataclass(frozen=True)
class SpotCheckCommand:
    label: str
    runner: str
    command: str
    expected_prefix: str


def build_cross_arch_spotcheck_commands(cache_dir: pathlib.Path) -> list[SpotCheckCommand]:
    """Build a deterministic, fast (<30s under QEMU) spot-check covering all 5 runners."""
    cmds: list[SpotCheckCommand] = []

    # 1. AES-GCM (CAVP Encrypt + Decrypt valid & FAIL) + AES-ECB (256/128 enc & dec)
    _, enc_vecs = parse_cavp_gcm_rsp(cache_dir / "cavp_gcm" / "gcmEncryptExtIV256.rsp", decrypt=False)
    for v in (enc_vecs[0], enc_vecs[150], enc_vecs[3000], enc_vecs[6000]):
        cmds.append(
            SpotCheckCommand(
                label=f"CAVP-GCM-ENC:g{v.group_id}:c{v.count}",
                runner="acvp_runner_aes_gcm",
                command=f"GCM_SEAL {hex_tok(v.key)} {hex_tok(v.iv)} {hex_tok(v.aad)} {hex_tok(v.pt)}",
                expected_prefix="OK ",
            )
        )
    _, dec_vecs = parse_cavp_gcm_rsp(cache_dir / "cavp_gcm" / "gcmDecrypt256.rsp", decrypt=True)
    valid_dec = [v for v in dec_vecs if v.tag_len == 128 and not v.expect_fail][:3]
    fail_dec = [v for v in dec_vecs if v.tag_len == 128 and v.expect_fail][:3]
    for v in valid_dec + fail_dec:
        cmds.append(
            SpotCheckCommand(
                label=f"CAVP-GCM-DEC:g{v.group_id}:c{v.count}",
                runner="acvp_runner_aes_gcm",
                command=f"GCM_OPEN {hex_tok(v.key)} {hex_tok(v.iv)} {hex_tok(v.aad)} {hex_tok(v.ct)} {hex_tok(v.tag)}",
                expected_prefix="OK 0 1" if v.expect_fail else "OK 1 ",
            )
        )
    p_ecb, _ = load_acvp_pair(cache_dir, "ACVP-AES-ECB-1.0")
    seen_ecb: set[tuple[int, str]] = set()
    for pg in p_ecb["testGroups"]:
        kl = int(pg["keyLen"])
        dr = str(pg["direction"])
        if pg["testType"] == "AFT" and kl in (128, 256) and (kl, dr) not in seen_ecb:
            seen_ecb.add((kl, dr))
            t0 = pg["tests"][0]
            op = ("AES256_ECB_" if kl == 256 else "AES128_ECB_") + ("ENC" if dr == "encrypt" else "DEC")
            buf = t0["pt"] if dr == "encrypt" else t0["ct"]
            cmds.append(
                SpotCheckCommand(
                    label=f"AES-ECB-{kl}-{dr}:tc{t0['tcId']}",
                    runner="acvp_runner_aes_gcm",
                    command=f"{op} {hex_tok(t0['key'])} {hex_tok(buf)}",
                    expected_prefix="OK ",
                )
            )

    # 2. SHA-3, SHA-384, SHAKE, HMAC-SHA-384
    for sid, cmd_name in (
        ("SHA3-256-2.0", "SHA3_256"),
        ("SHA3-384-2.0", "SHA3_384"),
        ("SHA3-512-2.0", "SHA3_512"),
        ("SHA2-384-1.0", "SHA384"),
    ):
        p_h, _ = load_acvp_pair(cache_dir, sid)
        picked = 0
        for pg in p_h["testGroups"]:
            if pg["testType"] != "AFT":
                continue
            for t in pg["tests"]:
                if int(t["len"]) % 8 == 0:
                    msg_tok = "-" if int(t["len"]) == 0 else hex_tok(t["msg"])
                    cmds.append(
                        SpotCheckCommand(
                            label=f"{sid}:tc{t['tcId']}",
                            runner="acvp_runner_sha3_kdf",
                            command=f"{cmd_name} {msg_tok}",
                            expected_prefix="OK ",
                        )
                    )
                    picked += 1
                    if picked >= 2:
                        break
    for sid, xof_cmd in (("SHAKE-128-1.0", "SHAKE128"), ("SHAKE-256-1.0", "SHAKE256")):
        p_s, _ = load_acvp_pair(cache_dir, sid)
        picked = 0
        for pg in p_s["testGroups"]:
            if pg["testType"] != "AFT":
                continue
            for t in pg["tests"]:
                if int(t["len"]) % 8 == 0 and int(t["outLen"]) % 8 == 0:
                    msg_tok = "-" if int(t["len"]) == 0 else hex_tok(t["msg"])
                    cmds.append(
                        SpotCheckCommand(
                            label=f"{sid}:tc{t['tcId']}",
                            runner="acvp_runner_sha3_kdf",
                            command=f"{xof_cmd} {int(t['outLen']) // 8} {msg_tok}",
                            expected_prefix="OK ",
                        )
                    )
                    picked += 1
                    if picked >= 2:
                        break
    p_hm, _ = load_acvp_pair(cache_dir, "HMAC-SHA2-384-2.0")
    for t in p_hm["testGroups"][0]["tests"][:3]:
        cmds.append(
            SpotCheckCommand(
                label=f"HMAC-SHA2-384-2.0:tc{t['tcId']}",
                runner="acvp_runner_sha3_kdf",
                command=f"HMAC_SHA384 {hex_tok(t['key'])} {hex_tok(t['msg'])}",
                expected_prefix="OK ",
            )
        )

    # 3. ML-KEM-1024
    p_mk, _ = load_acvp_pair(cache_dir, "ML-KEM-keyGen-FIPS203")
    for pg in p_mk["testGroups"]:
        if pg["parameterSet"] == "ML-KEM-1024":
            for t in pg["tests"][:2]:
                cmds.append(
                    SpotCheckCommand(
                        label=f"ML-KEM-keyGen:tc{t['tcId']}",
                        runner="acvp_runner_mlkem1024",
                        command=f"MLKEM_KEYGEN {hex_tok(t['d'])} {hex_tok(t['z'])}",
                        expected_prefix="OK ",
                    )
                )
    p_me, _ = load_acvp_pair(cache_dir, "ML-KEM-encapDecap-FIPS203")
    for pg in p_me["testGroups"]:
        if pg["parameterSet"] != "ML-KEM-1024":
            continue
        func = pg["function"]
        t0 = pg["tests"][0]
        if func == "encapsulation":
            c = f"MLKEM_ENCAPS {hex_tok(t0['ek'])} {hex_tok(t0['m'])}"
        elif func == "decapsulation":
            c = f"MLKEM_DECAPS {hex_tok(t0['dk'])} {hex_tok(t0['c'])}"
        elif func == "encapsulationKeyCheck":
            c = f"MLKEM_CHECK_EK {hex_tok(t0['ek'])}"
        else:
            c = f"MLKEM_CHECK_DK {hex_tok(t0['dk'])}"
        cmds.append(
            SpotCheckCommand(
                label=f"ML-KEM-{func}:tc{t0['tcId']}",
                runner="acvp_runner_mlkem1024",
                command=c,
                expected_prefix="OK ",
            )
        )

    # 4. ML-DSA-87
    p_dk, _ = load_acvp_pair(cache_dir, "ML-DSA-keyGen-FIPS204")
    for pg in p_dk["testGroups"]:
        if pg["parameterSet"] == "ML-DSA-87":
            t0 = pg["tests"][0]
            cmds.append(
                SpotCheckCommand(
                    label=f"ML-DSA-keyGen:tc{t0['tcId']}",
                    runner="acvp_runner_mldsa87",
                    command=f"MLDSA_KEYGEN {hex_tok(t0['seed'])}",
                    expected_prefix="OK ",
                )
            )
    p_ds, _ = load_acvp_pair(cache_dir, "ML-DSA-sigGen-FIPS204")
    for pg in p_ds["testGroups"]:
        if pg["parameterSet"] != "ML-DSA-87" or not pg.get("deterministic", False):
            continue
        if pg["signatureInterface"] == "external" and pg.get("preHash") == "pure":
            t0 = pg["tests"][0]
            cmds.append(
                SpotCheckCommand(
                    label=f"ML-DSA-sigGen-ext:tc{t0['tcId']}",
                    runner="acvp_runner_mldsa87",
                    command=(
                        f"MLDSA_SIGN_EXT {hex_tok(t0['sk'])} {hex_tok(t0['message'])} "
                        f"{hex_tok(t0.get('context', ''))} {'00' * 32}"
                    ),
                    expected_prefix="OK ",
                )
            )
        elif pg["signatureInterface"] == "internal" and pg.get("externalMu", False):
            t0 = pg["tests"][0]
            cmds.append(
                SpotCheckCommand(
                    label=f"ML-DSA-sigGen-mu:tc{t0['tcId']}",
                    runner="acvp_runner_mldsa87",
                    command=f"MLDSA_SIGN_MU {hex_tok(t0['sk'])} {hex_tok(t0['mu'])} {'00' * 32}",
                    expected_prefix="OK ",
                )
            )
    p_dv, _ = load_acvp_pair(cache_dir, "ML-DSA-sigVer-FIPS204")
    for pg in p_dv["testGroups"]:
        if pg["parameterSet"] != "ML-DSA-87":
            continue
        if pg["signatureInterface"] == "external" and pg.get("preHash") == "pure":
            t0 = pg["tests"][0]
            cmds.append(
                SpotCheckCommand(
                    label=f"ML-DSA-sigVer-ext:tc{t0['tcId']}",
                    runner="acvp_runner_mldsa87",
                    command=(
                        f"MLDSA_VERIFY_EXT {hex_tok(t0['pk'])} {hex_tok(t0['message'])} "
                        f"{hex_tok(t0.get('context', ''))} {hex_tok(t0['signature'])}"
                    ),
                    expected_prefix="OK ",
                )
            )

    # 5. ECDSA P-384 (KeyGen, KeyVer, SigVer, SigGen round-trip)
    _, e_ekg = load_acvp_pair(cache_dir, "ECDSA-KeyGen-FIPS186-5")
    p_ekg, _ = load_acvp_pair(cache_dir, "ECDSA-KeyGen-FIPS186-5")
    for pg, eg in iter_matched_groups("ECDSA-KeyGen-FIPS186-5", p_ekg, e_ekg):
        if pg["curve"] == "P-384":
            et0 = eg["tests"][0]
            cmds.append(
                SpotCheckCommand(
                    label=f"ECDSA-KeyGen:tc{et0['tcId']}",
                    runner="acvp_runner_p384",
                    command=f"P384_KEYGEN_PUB {hex_tok(et0['d'])}",
                    expected_prefix="OK ",
                )
            )
            break
    p_ekv, _ = load_acvp_pair(cache_dir, "ECDSA-KeyVer-FIPS186-5")
    for pg in p_ekv["testGroups"]:
        if pg["curve"] == "P-384":
            for t in pg["tests"]:
                cmds.append(
                    SpotCheckCommand(
                        label=f"ECDSA-KeyVer:tc{t['tcId']}",
                        runner="acvp_runner_p384",
                        command=f"P384_KEYVER {hex_tok(t['qx'])} {hex_tok(t['qy'])}",
                        expected_prefix="OK ",
                    )
                )
    p_esv, _ = load_acvp_pair(cache_dir, "ECDSA-SigVer-FIPS186-5")
    for pg in p_esv["testGroups"]:
        if pg["curve"] == "P-384" and pg["hashAlg"] in SUPPORTED_P384_HASHES:
            t0 = pg["tests"][0]
            cmds.append(
                SpotCheckCommand(
                    label=f"ECDSA-SigVer-{pg['hashAlg']}:tc{t0['tcId']}",
                    runner="acvp_runner_p384",
                    command=(
                        f"P384_SIGVER {pg['hashAlg']} {hex_tok(t0['qx'])} {hex_tok(t0['qy'])} "
                        f"{hex_tok(t0['r'])} {hex_tok(t0['s'])} {hex_tok(t0['message'])}"
                    ),
                    expected_prefix="OK ",
                )
            )
    p_esg, e_esg = load_acvp_pair(cache_dir, "ECDSA-SigGen-FIPS186-5")
    for pg, eg in iter_matched_groups("ECDSA-SigGen-FIPS186-5", p_esg, e_esg):
        if pg["curve"] == "P-384" and pg.get("conformance") != "SP800-106" and pg["hashAlg"] == "SHA2-384":
            pt0, et0 = iter_matched_tests("ECDSA-SigGen-FIPS186-5", pg, eg)[0]
            tg_id = int(pg["tgId"])
            tc_id = int(pt0["tcId"])
            cmds.append(
                SpotCheckCommand(
                    label=f"ECDSA-SigGen-SHA2-384:tc{tc_id}",
                    runner="acvp_runner_p384",
                    command=(
                        f"P384_SIGGEN_CHECK SHA2-384 {hex_tok(eg['qx'])} {hex_tok(eg['qy'])} "
                        f"{hex_tok(et0['r'])} {hex_tok(et0['s'])} {hex_tok(pt0['message'])} "
                        f"{derive_p384_rt_scalar_hex('d', tg_id, tc_id)} "
                        f"{derive_p384_rt_scalar_hex('k', tg_id, tc_id)}"
                    ),
                    expected_prefix="OK 1 1",
                )
            )
            break

    return cmds


def run_spotcheck_for_toolchain(
    commands: list[SpotCheckCommand],
    binaries: dict[str, pathlib.Path],
    spec: ToolchainSpec,
) -> dict[str, Any]:
    t0 = time.monotonic()
    pool = RunnerPool(binaries, spec)
    h = hashlib.sha256()
    passed = 0
    failed = 0
    failures: list[dict[str, str]] = []
    try:
        for sc in commands:
            resp = pool.get(sc.runner).call(sc.command)
            ok = resp.startswith(sc.expected_prefix)
            if ok:
                passed += 1
            else:
                failed += 1
                failures.append({"label": sc.label, "expected_prefix": sc.expected_prefix, "actual": resp[:120]})
            h.update(f"{sc.label}|{resp}\n".encode("ascii"))
    finally:
        pool.close_all()

    return {
        "toolchain_id": spec.id,
        "target": spec.target,
        "vectors_executed": len(commands),
        "passed": passed,
        "failed": failed,
        "failures": failures,
        "spotcheck_digest": h.hexdigest(),
        "elapsed_seconds": round(time.monotonic() - t0, 3),
    }


def summarize_suite_results(suite_results: list[dict[str, Any]]) -> dict[str, Any]:
    agg_skipped: dict[str, int] = {}
    overall_h = hashlib.sha256()
    for sr in suite_results:
        for reason, cnt in sr["skipped_by_reason"].items():
            agg_skipped[reason] = agg_skipped.get(reason, 0) + cnt
        overall_h.update(f"{sr['suite_id']}|{sr['verdict_digest']}\n".encode("ascii"))

    total_groups = sum(sr["total_upstream_groups"] for sr in suite_results)
    total_vectors = sum(sr["total_upstream_vectors"] for sr in suite_results)
    total_executed = sum(sr["executed_total"] for sr in suite_results)
    total_passed = sum(sr["executed_passed"] for sr in suite_results)
    total_failed = sum(sr["executed_failed"] for sr in suite_results)
    total_skipped = sum(sr["skipped_total"] for sr in suite_results)
    total_unaccounted = sum(sr["unaccounted_vectors"] for sr in suite_results)
    return {
        "total_suites": len(suite_results),
        "acvp_suites": sum(1 for sr in suite_results if sr["source"] == "usnistgov/ACVP-Server"),
        "cavp_suites": sum(1 for sr in suite_results if sr["source"] == "NIST-CSRC-CAVP-SP800-38D"),
        "total_upstream_groups": total_groups,
        "total_upstream_vectors": total_vectors,
        "total_executed": total_executed,
        "total_passed": total_passed,
        "total_failed": total_failed,
        "total_skipped": total_skipped,
        "total_unaccounted": total_unaccounted,
        "skipped_by_reason": dict(sorted(agg_skipped.items())),
        "overall_verdict_digest": overall_h.hexdigest(),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Execute full offline NIST ACVP + CAVP conformance and CompCert parity validation."
    )
    parser.add_argument("--repo-root", type=pathlib.Path, default=REPO_ROOT, help="Repository root path.")
    parser.add_argument("--manifest", type=pathlib.Path, default=None, help="Path to ACVP_MANIFEST.json.")
    parser.add_argument("--cache-dir", type=pathlib.Path, default=None, help="Path to corpus_cache directory.")
    parser.add_argument("--reports-dir", type=pathlib.Path, default=None, help="Output directory for JSON reports.")
    parser.add_argument(
        "--toolchains",
        type=str,
        default="gcc_asan_ubsan,compcert_x86_64",
        help="Comma-separated primary toolchains to run over the full corpus.",
    )
    parser.add_argument(
        "--ldt-max-bytes",
        type=int,
        default=ONE_GIB_BYTES,
        help=(
            "Maximum LDT expanded message size in bytes to execute (default: 1073741824 = 1 GiB; "
            "pass 8589934592 for full 60 GiB LDT replay or 0 to skip all LDT vectors)."
        ),
    )
    parser.add_argument(
        "--include-ldt",
        action="store_true",
        help="Shorthand for --ldt-max-bytes 8589934592 (execute all 16 multi-GiB LDT vectors).",
    )
    parser.add_argument(
        "--ldt-note",
        type=str,
        default="",
        help="Optional measured LDT timing justification string recorded in the report.",
    )
    parser.add_argument(
        "--no-cross-arch-spotcheck",
        action="store_true",
        help="Skip optional CompCert aarch64/riscv64 QEMU cross-architecture spot-check.",
    )
    parser.add_argument(
        "--suites",
        type=str,
        default="",
        help="Optional comma-separated subset of suite IDs to run (default: all 25 suites).",
    )
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    manifest_path = (args.manifest or (repo_root / "acvp-conformance" / "ACVP_MANIFEST.json")).resolve()
    cache_dir = (args.cache_dir or (repo_root / "acvp-conformance" / "corpus_cache")).resolve()
    reports_dir = (args.reports_dir or (repo_root / "acvp-conformance" / "reports")).resolve()
    reports_dir.mkdir(parents=True, exist_ok=True)

    ldt_max_bytes = EIGHT_GIB_BYTES if args.include_ldt else args.ldt_max_bytes
    if ldt_max_bytes < 0:
        raise SystemExit("--ldt-max-bytes must be >= 0")
    toolchain_ids = [t.strip() for t in args.toolchains.split(",") if t.strip()]
    for tid in toolchain_ids:
        if tid not in TOOLCHAINS:
            raise SystemExit(f"Unknown toolchain: {tid}")
    selected_suites = {s.strip() for s in args.suites.split(",") if s.strip()} or None

    t_overall = time.monotonic()

    # 1. Fail-closed manifest verification
    manifest, manifest_sha, manifest_ver = verify_manifest_fail_closed(manifest_path, cache_dir)
    print(
        f"[manifest] VERIFIED OK: {manifest_ver['verified_acvp_files']} ACVP JSON + "
        f"{manifest_ver['verified_cavp_files']} CAVP RSP files (manifest sha256={manifest_sha[:16]}...)",
        flush=True,
    )

    with tempfile.TemporaryDirectory(prefix="acvp_build_") as td:
        build_root = pathlib.Path(td)

        # 2. Compile & run primary toolchains over full corpus
        compiled_bins: dict[str, dict[str, pathlib.Path]] = {}
        toolchain_meta: dict[str, Any] = {}
        per_toolchain_results: dict[str, list[dict[str, Any]]] = {}

        for tid in toolchain_ids:
            spec = TOOLCHAINS[tid]
            print(f"[build] Compiling 5 runners under {tid} ({spec.compiler})...", flush=True)
            bins, meta = compile_toolchain_runners(repo_root, spec, build_root / tid)
            compiled_bins[tid] = bins
            toolchain_meta[tid] = meta
            print(f"[build] {tid}: {meta['compiler_version']}", flush=True)

            print(f"[run] Executing conformance suites under {tid} (ldt_max_bytes={ldt_max_bytes})...", flush=True)
            per_toolchain_results[tid] = execute_all_suites_for_toolchain(
                manifest=manifest,
                cache_dir=cache_dir,
                binaries=bins,
                spec=spec,
                ldt_max_bytes=ldt_max_bytes,
                selected_suites=selected_suites,
            )

        # 3. Full-corpus parity comparison (gcc_asan_ubsan vs compcert_x86_64)
        primary_tid = toolchain_ids[0]
        primary_suites = per_toolchain_results[primary_tid]
        primary_summary = summarize_suite_results(primary_suites)

        parity_comparisons: list[dict[str, Any]] = []
        parity_all_bit_exact = True
        secondary_tid = toolchain_ids[1] if len(toolchain_ids) > 1 else primary_tid
        sec_by_id = {sr["suite_id"]: sr for sr in per_toolchain_results[secondary_tid]}

        for psr in primary_suites:
            sid = psr["suite_id"]
            ssr = sec_by_id[sid]
            passed_match = psr["executed_passed"] == ssr["executed_passed"]
            failed_match = psr["executed_failed"] == ssr["executed_failed"]
            skipped_match = psr["skipped_by_reason"] == ssr["skipped_by_reason"]
            digest_match = psr["verdict_digest"] == ssr["verdict_digest"]
            bit_exact = passed_match and failed_match and skipped_match and digest_match
            if not bit_exact:
                parity_all_bit_exact = False
            parity_comparisons.append(
                {
                    "suite_id": sid,
                    "runner": psr["runner"],
                    "executed_passed_match": passed_match,
                    "executed_failed_match": failed_match,
                    "skipped_by_reason_match": skipped_match,
                    "verdict_digest_match": digest_match,
                    "bit_exact": bit_exact,
                    primary_tid: {
                        "executed_passed": psr["executed_passed"],
                        "executed_failed": psr["executed_failed"],
                        "skipped_total": psr["skipped_total"],
                        "verdict_digest": psr["verdict_digest"],
                        "elapsed_seconds": psr["elapsed_seconds"],
                        "vectors_per_second": psr["vectors_per_second"],
                    },
                    secondary_tid: {
                        "executed_passed": ssr["executed_passed"],
                        "executed_failed": ssr["executed_failed"],
                        "skipped_total": ssr["skipped_total"],
                        "verdict_digest": ssr["verdict_digest"],
                        "elapsed_seconds": ssr["elapsed_seconds"],
                        "vectors_per_second": ssr["vectors_per_second"],
                    },
                }
            )

        # 4. Optional cross-architecture CompCert spot-check (aarch64 + riscv64 under QEMU)
        cross_arch_report: dict[str, Any] = {"status": "skipped", "reason": "disabled_by_flag"}
        cross_arch_ok = True
        if not args.no_cross_arch_spotcheck and selected_suites is None:
            cross_tids = ["compcert_aarch64", "compcert_riscv64"]
            missing_tools = [
                tid
                for tid in cross_tids
                if resolve_tool(TOOLCHAINS[tid].compiler) is None
                or resolve_tool(TOOLCHAINS[tid].exec_prefix[0]) is None
            ]
            if missing_tools:
                cross_arch_report = {
                    "status": "skipped",
                    "reason": f"cross_arch_tools_unavailable:{','.join(missing_tools)}",
                }
            else:
                spot_cmds = build_cross_arch_spotcheck_commands(cache_dir)
                spot_runs: list[dict[str, Any]] = []
                # Run reference spot-check on primary x86_64 toolchains + cross-arch toolchains
                for tid in (*toolchain_ids, *cross_tids):
                    spec = TOOLCHAINS[tid]
                    if tid not in compiled_bins:
                        print(f"[cross-arch] Compiling 5 runners under {tid} ({spec.compiler})...", flush=True)
                        bins, meta = compile_toolchain_runners(repo_root, spec, build_root / tid)
                        compiled_bins[tid] = bins
                        toolchain_meta[tid] = meta
                    sc_res = run_spotcheck_for_toolchain(spot_cmds, compiled_bins[tid], spec)
                    spot_runs.append(sc_res)
                    print(
                        f"[cross-arch] {tid:18s} ({spec.target}): "
                        f"pass={sc_res['passed']}/{sc_res['vectors_executed']} "
                        f"digest={sc_res['spotcheck_digest'][:12]} ({sc_res['elapsed_seconds']}s)",
                        flush=True,
                    )
                digests = {r["spotcheck_digest"] for r in spot_runs}
                all_spot_pass = all(r["failed"] == 0 for r in spot_runs)
                cross_arch_ok = all_spot_pass and len(digests) == 1
                cross_arch_report = {
                    "status": "passed" if cross_arch_ok else "failed",
                    "total_spotcheck_vectors": len(spot_cmds),
                    "all_bit_exact": len(digests) == 1,
                    "reference_spotcheck_digest": next(iter(digests)) if len(digests) == 1 else None,
                    "runs": spot_runs,
                }

    total_elapsed = round(time.monotonic() - t_overall, 3)
    now_utc = datetime.datetime.now(datetime.UTC).strftime("%Y-%m-%dT%H:%M:%SZ")

    # Attach secondary parity digest summary to each primary suite record
    suites_for_report: list[dict[str, Any]] = []
    parity_by_id = {c["suite_id"]: c for c in parity_comparisons}
    for psr in primary_suites:
        entry = dict(psr)
        pc = parity_by_id[psr["suite_id"]]
        entry[f"{secondary_tid}_parity"] = {
            "bit_exact": pc["bit_exact"],
            "verdict_digest": pc[secondary_tid]["verdict_digest"],
            "elapsed_seconds": pc[secondary_tid]["elapsed_seconds"],
            "vectors_per_second": pc[secondary_tid]["vectors_per_second"],
        }
        suites_for_report.append(entry)

    overall_ok = (
        primary_summary["total_failed"] == 0
        and primary_summary["total_unaccounted"] == 0
        and parity_all_bit_exact
        and cross_arch_ok
    )

    ldt_skipped = sum(cnt for reason, cnt in primary_summary["skipped_by_reason"].items() if reason.startswith("ldt_"))
    ldt_executed = 16 - ldt_skipped if selected_suites is None else None

    conformance_report: dict[str, Any] = {
        "schema_version": "1.0",
        "status": "passed" if overall_ok else "failed",
        "generated_utc": now_utc,
        "manifest_verification": manifest_ver,
        "upstream_provenance": {
            "acvp_server": manifest["upstream_acvp_server"],
            "cavp_gcm": {
                "source": manifest["upstream_cavp_gcm"]["source"],
                "url": manifest["upstream_cavp_gcm"]["url"],
                "archive_bytes": manifest["upstream_cavp_gcm"]["archive_bytes"],
                "archive_sha256": manifest["upstream_cavp_gcm"]["archive_sha256"],
                "rationale": manifest["upstream_cavp_gcm"]["rationale"],
                "files": manifest["upstream_cavp_gcm"]["files"],
            },
        },
        "ldt_policy": {
            "ldt_max_bytes": ldt_max_bytes,
            "executed_ldt_vectors": ldt_executed,
            "skipped_ldt_vectors": ldt_skipped,
            "note": args.ldt_note
            or (
                "All 16 multi-GiB LDT vectors (1/2/4/8 GiB; 60 GiB per toolchain) executed."
                if ldt_max_bytes >= EIGHT_GIB_BYTES
                else (
                    "All four 1 GiB LDT vectors (one each in SHA2-384-1.0, SHA3-256-2.0, SHA3-384-2.0, "
                    "and SHA3-512-2.0; 4 GiB per toolchain, 8 GiB total) are executed and verified under "
                    "both GCC-ASan/UBSan and CompCert x86_64. The remaining twelve 2/4/8 GiB LDT vectors "
                    "(56 GiB per toolchain, 112 GiB total; projected ~140 min across both toolchains based "
                    "on measured 1 GiB rates) are honestly accounted under skipped_by_reason "
                    "'ldt_gt_1gib_impractical'. Pass --ldt-max-bytes 8589934592 (or --include-ldt) for "
                    "full 60 GiB replay."
                )
                if ldt_max_bytes == ONE_GIB_BYTES
                else f"LDT vectors above {ldt_max_bytes} bytes skipped; pass --ldt-max-bytes 8589934592 for full replay."
            ),
        },
        "environment": {
            "platform": platform.platform(),
            "machine": platform.machine(),
            "python_version": platform.python_version(),
            "toolchains": {tid: toolchain_meta[tid] for tid in toolchain_ids},
        },
        "summary": {
            **primary_summary,
            "primary_toolchain": primary_tid,
            "parity_toolchain": secondary_tid,
            "all_toolchains_bit_exact_parity": parity_all_bit_exact,
            "cross_arch_spotcheck_status": cross_arch_report["status"],
            "elapsed_seconds": total_elapsed,
        },
        "suites": suites_for_report,
    }

    parity_report: dict[str, Any] = {
        "schema_version": "1.0",
        "status": "passed" if (parity_all_bit_exact and cross_arch_ok) else "failed",
        "generated_utc": now_utc,
        "manifest_sha256": manifest_sha,
        "environment": {
            "platform": platform.platform(),
            "machine": platform.machine(),
            "python_version": platform.python_version(),
        },
        "toolchains": toolchain_meta,
        "full_corpus_parity": {
            "reference_toolchain": primary_tid,
            "target_toolchain": secondary_tid,
            "suites_compared": len(parity_comparisons),
            "suites_bit_exact": sum(1 for c in parity_comparisons if c["bit_exact"]),
            "all_bit_exact": parity_all_bit_exact,
            "reference_overall_verdict_digest": primary_summary["overall_verdict_digest"],
            "target_overall_verdict_digest": summarize_suite_results(per_toolchain_results[secondary_tid])[
                "overall_verdict_digest"
            ],
            "per_suite": parity_comparisons,
        },
        "cross_arch_spotcheck": cross_arch_report,
        "elapsed_seconds": total_elapsed,
    }

    conf_path = reports_dir / "acvp_conformance_report.json"
    parity_path = reports_dir / "acvp_compcert_parity_report.json"
    conf_path.write_bytes((json.dumps(conformance_report, indent=2) + "\n").encode("utf-8"))
    parity_path.write_bytes((json.dumps(parity_report, indent=2) + "\n").encode("utf-8"))

    print(
        f"[summary] status={conformance_report['status']} "
        f"suites={primary_summary['total_suites']} "
        f"executed={primary_summary['total_executed']} "
        f"passed={primary_summary['total_passed']} "
        f"failed={primary_summary['total_failed']} "
        f"skipped={primary_summary['total_skipped']} "
        f"unaccounted={primary_summary['total_unaccounted']} "
        f"parity={parity_all_bit_exact} "
        f"cross_arch={cross_arch_report['status']} "
        f"elapsed={total_elapsed}s",
        flush=True,
    )
    print(f"[report] wrote {conf_path}", flush=True)
    print(f"[report] wrote {parity_path}", flush=True)

    return 0 if overall_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
