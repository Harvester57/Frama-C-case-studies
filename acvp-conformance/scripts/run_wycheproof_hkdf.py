#!/usr/bin/env python3
"""Full offline C2SP Wycheproof & NIST ACVP HKDF/TLS 1.3 KDF conformance and CompCert parity runner.

Verifies every cached corpus file against acvp-conformance/WYCHEPROOF_HKDF_MANIFEST.json
(fail-closed), compiles all 5 C99 conformance runners under both:
  - GCC-ASan/UBSan: gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined
  - CompCert x86_64: ccomp -fstruct-passing -O2

Executes all 12 C2SP Wycheproof suites (2,153 vectors) and all 3 NIST ACVP
HKDF / TLS 1.3 KDF suites (3,250 vectors) through persistent runner subprocesses,
enforces ZERO unaccounted vectors per suite, verifies 100% bit-exact parity
(verdict_digest, executed_passed, executed_failed, skipped_by_reason) between
GCC-ASan/UBSan and CompCert x86_64 across all 15 suites, and writes:
  - acvp-conformance/reports/wycheproof_hkdf_report.json

Anti-gaming guarantee:
  Every failing vector against the unmodified verified C99 implementations is
  recorded verbatim (suite, tgId/groupIndex, tcId, flags, comment, expected,
  actual, detail) and causes a non-zero exit status. Nothing is silently
  filtered or suppressed.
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
import struct
import subprocess
import tempfile
import time
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
CONFORMANCE_DIR = REPO_ROOT / "acvp-conformance"
DEFAULT_MANIFEST = CONFORMANCE_DIR / "WYCHEPROOF_HKDF_MANIFEST.json"
DEFAULT_CACHE_DIR = CONFORMANCE_DIR / "corpus_cache"
DEFAULT_REPORTS_DIR = CONFORMANCE_DIR / "reports"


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
    if hex_str == "-":
        return ""
    return hex_str.lower()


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

    verified_wp = 0
    for suite in manifest["wycheproof_suites"]:
        fname = suite["filename"]
        fpath = cache_dir / "wycheproof" / fname
        if not fpath.is_file():
            raise FileNotFoundError(f"Missing pinned Wycheproof corpus file: {fpath}")
        actual_bytes = fpath.stat().st_size
        actual_sha = sha256_file(fpath)
        if actual_bytes != suite["bytes"] or actual_sha != suite["sha256"]:
            raise RuntimeError(
                f"Fail-closed manifest integrity mismatch for wycheproof/{fname}: "
                f"expected ({suite['bytes']} B, {suite['sha256']}), "
                f"got ({actual_bytes} B, {actual_sha})"
            )
        verified_wp += 1

    verified_acvp = 0
    for suite in manifest["acvp_hkdf_suites"]:
        suite_id = suite["suite_id"]
        suite_dir = cache_dir / "acvp_hkdf" / suite_id
        for fname, fmeta in suite["files"].items():
            fpath = suite_dir / fname
            if not fpath.is_file():
                raise FileNotFoundError(f"Missing pinned ACVP HKDF corpus file: {fpath}")
            actual_bytes = fpath.stat().st_size
            actual_sha = sha256_file(fpath)
            if actual_bytes != fmeta["bytes"] or actual_sha != fmeta["sha256"]:
                raise RuntimeError(
                    f"Fail-closed manifest integrity mismatch for acvp_hkdf/{suite_id}/{fname}: "
                    f"expected ({fmeta['bytes']} B, {fmeta['sha256']}), "
                    f"got ({actual_bytes} B, {actual_sha})"
                )
            verified_acvp += 1

    info = {
        "status": "passed",
        "manifest_sha256": manifest_sha,
        "verified_wycheproof_files": verified_wp,
        "verified_acvp_hkdf_files": verified_acvp,
    }
    return manifest, manifest_sha, info


def compile_toolchain_runners(
    repo_root: pathlib.Path,
    spec: ToolchainSpec,
    out_dir: pathlib.Path,
) -> tuple[dict[str, pathlib.Path], dict[str, Any]]:
    compiler_path = resolve_tool(spec.compiler)
    if compiler_path is None:
        raise RuntimeError(f"Compiler {spec.compiler} not found for toolchain {spec.id}")
    version_str = capture_compiler_version(spec)
    out_dir.mkdir(parents=True, exist_ok=True)

    binaries: dict[str, pathlib.Path] = {}
    binary_records: dict[str, Any] = {}

    for rname, rspec in RUNNERS.items():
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
        "env_overrides": dict(spec.env_overrides),
        "binaries": binary_records,
    }
    return binaries, meta


class RunnerProcess:
    """Persistent line-protocol subprocess wrapping a compiled C runner."""

    def __init__(self, binary: pathlib.Path, spec: ToolchainSpec) -> None:
        env = dict(os.environ)
        for k, v in spec.env_overrides:
            env[k] = v

        self._name = f"{spec.id}:{binary.name}"
        self._proc = subprocess.Popen(
            [str(binary)],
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
    ) -> None:
        self.suite_id = suite_id
        self.source = source
        self.family = family
        self.case_study = case_study
        self.runner = runner
        self.total_upstream_groups = total_upstream_groups
        self.total_upstream_vectors = total_upstream_vectors
        self.executed_passed = 0
        self.executed_failed = 0
        self.skipped_by_reason: dict[str, int] = {}
        self.failures: list[dict[str, Any]] = []
        self._digest = hashlib.sha256()
        self._t0 = time.monotonic()

    def record_skip(self, reason: str, count: int = 1) -> None:
        self.skipped_by_reason[reason] = self.skipped_by_reason.get(reason, 0) + count

    def record_pass(self, group_id: int, tc_id: int, output_summary: str) -> None:
        self.executed_passed += 1
        self._digest.update(f"{group_id}|{tc_id}|PASS|{output_summary}\n".encode())

    def record_fail(
        self,
        group_id: int,
        tc_id: int,
        expected: str,
        actual: str,
        detail: str,
        flags: list[str] | None = None,
        comment: str = "",
        group_key: str = "groupIndex",
    ) -> None:
        self.executed_failed += 1
        self._digest.update(f"{group_id}|{tc_id}|FAIL|{actual}\n".encode())
        entry: dict[str, Any] = {
            "suite": self.suite_id,
            group_key: group_id,
            "tcId": tc_id,
            "flags": list(flags) if flags else [],
            "comment": comment,
            "expected": expected,
            "actual": actual,
            "detail": detail,
        }
        self.failures.append(entry)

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
        return {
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


# ============================================================================
# SP 800-56C FixedInfo & RFC 8446 HKDF-Expand-Label Helpers
# ============================================================================


def build_sp800_56c_fixed_info(
    pattern: str,
    encoding: str,
    party_u: dict[str, str],
    party_v: dict[str, str],
    l_bits: int,
    kdf_param: dict[str, Any],
) -> bytes:
    """Build exact NIST SP 800-56C FixedInfo byte string from fixedInfoPattern."""
    if encoding != "concatenation":
        raise ValueError(f"Unsupported fixedInfoEncoding: {encoding}")
    parts: list[bytes] = []
    for tok in pattern.split("||"):
        if tok == "uPartyInfo":
            parts.append(bytes.fromhex(party_u.get("partyId", "")))
            if party_u.get("ephemeralData"):
                parts.append(bytes.fromhex(party_u["ephemeralData"]))
        elif tok == "vPartyInfo":
            parts.append(bytes.fromhex(party_v.get("partyId", "")))
            if party_v.get("ephemeralData"):
                parts.append(bytes.fromhex(party_v["ephemeralData"]))
        elif tok == "l":
            parts.append(struct.pack("!I", l_bits))
        elif tok == "algorithmId":
            parts.append(bytes.fromhex(str(kdf_param.get("algorithmId", ""))))
        elif tok == "label":
            parts.append(bytes.fromhex(str(kdf_param.get("label", ""))))
        elif tok == "context":
            parts.append(bytes.fromhex(str(kdf_param.get("context", ""))))
        elif tok.startswith("literal[") and tok.endswith("]"):
            parts.append(bytes.fromhex(tok[len("literal[") : -1]))
        else:
            raise ValueError(f"Unsupported fixedInfoPattern token: {tok!r} in {pattern!r}")
    return b"".join(parts)


def build_tls13_hkdf_label(length: int, label_ascii: str, context_hex: str) -> str:
    """Construct RFC 8446 Section 7.1 HkdfLabel wire bytes as lowercase hex."""
    full_label = b"tls13 " + label_ascii.encode("ascii")
    ctx_bytes = bytes.fromhex(context_hex) if context_hex else b""
    hkdf_label = struct.pack("!H", length) + bytes([len(full_label)]) + full_label + bytes([len(ctx_bytes)]) + ctx_bytes
    return hkdf_label.hex()


# ============================================================================
# 12 C2SP Wycheproof Suite Executors
# ============================================================================


def run_wycheproof_aes_gcm(suite_meta: dict[str, Any], data: dict[str, Any], pool: RunnerPool) -> dict[str, Any]:
    groups = data["testGroups"]
    rec = SuiteRecorder(
        suite_id=suite_meta["suite_id"],
        source="C2SP/wycheproof",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_aes_gcm",
        total_upstream_groups=len(groups),
        total_upstream_vectors=int(data["numberOfTests"]),
    )
    proc = pool.get("acvp_runner_aes_gcm")

    for gi, g in enumerate(groups):
        key_size = int(g["keySize"])
        iv_size = int(g["ivSize"])
        tag_size = int(g["tagSize"])
        tests = g["tests"]
        if key_size != 256:
            rec.record_skip(f"keylen_out_of_scope_{key_size}", len(tests))
            continue
        if (iv_size % 8) != 0 or (tag_size % 8) != 0:
            rec.record_skip("non_byte_aligned_out_of_scope", len(tests))
            continue

        tag_bytes = tag_size // 8
        for t in tests:
            tc_id = int(t["tcId"])
            res = str(t["result"])
            flags = list(t.get("flags", []))
            comment = str(t.get("comment", ""))
            key_hex = t["key"].lower()
            iv_hex = t["iv"].lower()
            aad_hex = t["aad"].lower()
            msg_hex = t["msg"].lower()
            ct_hex = t["ct"].lower()
            tag_hex = t["tag"].lower()

            if iv_size == 0:
                seal_resp = proc.call(f"GCM_SEAL {hex_tok(key_hex)} - {hex_tok(aad_hex)} {hex_tok(msg_hex)}")
                # For open, pass 16-byte tag (pad zeros only if tag_bytes < 16; iv_len==0 fails first)
                open_tag = tag_hex.ljust(32, "0") if len(tag_hex) < 32 else tag_hex[:32]
                open_resp = proc.call(
                    f"GCM_OPEN {hex_tok(key_hex)} - {hex_tok(aad_hex)} {hex_tok(ct_hex)} {hex_tok(open_tag)}"
                )
                if res == "invalid" and seal_resp == "ERR seal_failed" and open_resp == "OK 0 1":
                    rec.record_pass(gi, tc_id, "zero_iv:seal=ERR_seal_failed|open=0:zeroed=1")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected="invalid (seal=ERR seal_failed, open=OK 0 1)",
                        actual=f"seal={seal_resp!r}, open={open_resp!r}",
                        detail="Zero-length IV handling mismatch",
                        flags=flags,
                        comment=comment,
                    )
                continue

            if tag_size == 128:
                if res == "valid":
                    seal_resp = proc.call(
                        f"GCM_SEAL {hex_tok(key_hex)} {hex_tok(iv_hex)} {hex_tok(aad_hex)} {hex_tok(msg_hex)}"
                    )
                    open_resp = proc.call(
                        f"GCM_OPEN {hex_tok(key_hex)} {hex_tok(iv_hex)} {hex_tok(aad_hex)} "
                        f"{hex_tok(ct_hex)} {hex_tok(tag_hex)}"
                    )
                    s_parts = seal_resp.split()
                    o_parts = open_resp.split()
                    seal_ok = (
                        len(s_parts) == 3
                        and s_parts[0] == "OK"
                        and norm_hex(s_parts[1]) == ct_hex
                        and norm_hex(s_parts[2]) == tag_hex
                    )
                    open_ok = (
                        len(o_parts) == 3
                        and o_parts[0] == "OK"
                        and o_parts[1] == "1"
                        and norm_hex(o_parts[2]) == msg_hex
                    )
                    if seal_ok and open_ok:
                        rec.record_pass(gi, tc_id, f"seal:{ct_hex}:{tag_hex}|open:1:{msg_hex}")
                    else:
                        rec.record_fail(
                            gi,
                            tc_id,
                            expected=f"seal=OK {hex_tok(ct_hex)} {hex_tok(tag_hex)}; open=OK 1 {hex_tok(msg_hex)}",
                            actual=f"seal={seal_resp!r}; open={open_resp!r}",
                            detail="AES-256-GCM valid vector seal/open mismatch",
                            flags=flags,
                            comment=comment,
                        )
                elif res == "invalid":
                    open_resp = proc.call(
                        f"GCM_OPEN {hex_tok(key_hex)} {hex_tok(iv_hex)} {hex_tok(aad_hex)} "
                        f"{hex_tok(ct_hex)} {hex_tok(tag_hex)}"
                    )
                    if open_resp == "OK 0 1":
                        rec.record_pass(gi, tc_id, "open:0:zeroed=1")
                    else:
                        rec.record_fail(
                            gi,
                            tc_id,
                            expected="OK 0 1 (rejected + zeroed)",
                            actual=open_resp,
                            detail="AES-256-GCM invalid vector failed to reject or zeroize plaintext",
                            flags=flags,
                            comment=comment,
                        )
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected="valid|invalid",
                        actual=res,
                        detail=f"Unexpected Wycheproof result value: {res!r}",
                        flags=flags,
                        comment=comment,
                    )
            else:
                if res == "valid":
                    seal_resp = proc.call(
                        f"GCM_SEAL {hex_tok(key_hex)} {hex_tok(iv_hex)} {hex_tok(aad_hex)} {hex_tok(msg_hex)}"
                    )
                    s_parts = seal_resp.split()
                    if (
                        len(s_parts) == 3
                        and s_parts[0] == "OK"
                        and norm_hex(s_parts[1]) == ct_hex
                        and norm_hex(s_parts[2])[: 2 * tag_bytes] == tag_hex
                    ):
                        rec.record_pass(gi, tc_id, f"seal_trunc:{ct_hex}:{tag_hex}")
                    else:
                        rec.record_fail(
                            gi,
                            tc_id,
                            expected=f"OK {hex_tok(ct_hex)} {tag_hex}...",
                            actual=seal_resp,
                            detail="AES-256-GCM truncated-tag seal mismatch",
                            flags=flags,
                            comment=comment,
                        )
                else:
                    rec.record_skip("decrypt_taglen_lt_128_out_of_scope", 1)

    return rec.finalize()


def run_wycheproof_hkdf_sha384(suite_meta: dict[str, Any], data: dict[str, Any], pool: RunnerPool) -> dict[str, Any]:
    groups = data["testGroups"]
    rec = SuiteRecorder(
        suite_id=suite_meta["suite_id"],
        source="C2SP/wycheproof",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_sha3_kdf",
        total_upstream_groups=len(groups),
        total_upstream_vectors=int(data["numberOfTests"]),
    )
    proc = pool.get("acvp_runner_sha3_kdf")

    for gi, g in enumerate(groups):
        for t in g["tests"]:
            tc_id = int(t["tcId"])
            res = str(t["result"])
            flags = list(t.get("flags", []))
            comment = str(t.get("comment", ""))
            ikm_hex = t["ikm"].lower()
            salt_hex = t["salt"].lower()
            info_hex = t["info"].lower()
            size = int(t["size"])
            exp_okm = t["okm"].lower()

            oneshot_resp = proc.call(f"HKDF_SHA384 {hex_tok(salt_hex)} {hex_tok(ikm_hex)} {hex_tok(info_hex)} {size}")
            ext_resp = proc.call(f"HKDF_EXTRACT {hex_tok(salt_hex)} {hex_tok(ikm_hex)}")
            ext_parts = ext_resp.split()
            if len(ext_parts) != 2 or ext_parts[0] != "OK":
                rec.record_fail(
                    gi,
                    tc_id,
                    expected="OK <prk48>",
                    actual=ext_resp,
                    detail="HKDF_EXTRACT failed",
                    flags=flags,
                    comment=comment,
                )
                continue
            prk_hex = ext_parts[1]
            exp_resp = proc.call(f"HKDF_EXPAND {prk_hex} {hex_tok(info_hex)} {size}")

            if res == "valid":
                o_parts = oneshot_resp.split()
                e_parts = exp_resp.split()
                oneshot_ok = len(o_parts) == 2 and o_parts[0] == "OK" and norm_hex(o_parts[1]) == exp_okm
                split_ok = len(e_parts) == 2 and e_parts[0] == "OK" and norm_hex(e_parts[1]) == exp_okm
                if oneshot_ok and split_ok:
                    okm_digest = hashlib.sha256(bytes.fromhex(exp_okm)).hexdigest()
                    rec.record_pass(gi, tc_id, f"okm_sha256:{okm_digest}|prk:{prk_hex}")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected=f"OK {hex_tok(exp_okm[:64])}... ({size}B)",
                        actual=f"oneshot={oneshot_resp[:80]!r}, expand={exp_resp[:80]!r}",
                        detail="HKDF-SHA-384 valid vector OKM mismatch",
                        flags=flags,
                        comment=comment,
                    )
            elif res == "invalid":
                if oneshot_resp == "ERR okm_too_large" and exp_resp == "ERR okm_too_large":
                    rec.record_pass(gi, tc_id, "rejected:ERR_okm_too_large")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected="ERR okm_too_large (both oneshot and expand)",
                        actual=f"oneshot={oneshot_resp!r}, expand={exp_resp!r}",
                        detail="HKDF-SHA-384 invalid vector (size > 12240) not rejected",
                        flags=flags,
                        comment=comment,
                    )
            else:
                rec.record_fail(
                    gi,
                    tc_id,
                    expected="valid|invalid",
                    actual=res,
                    detail=f"Unexpected Wycheproof result value: {res!r}",
                    flags=flags,
                    comment=comment,
                )

    return rec.finalize()


def run_wycheproof_hmac_sha384(suite_meta: dict[str, Any], data: dict[str, Any], pool: RunnerPool) -> dict[str, Any]:
    groups = data["testGroups"]
    rec = SuiteRecorder(
        suite_id=suite_meta["suite_id"],
        source="C2SP/wycheproof",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_sha3_kdf",
        total_upstream_groups=len(groups),
        total_upstream_vectors=int(data["numberOfTests"]),
    )
    proc = pool.get("acvp_runner_sha3_kdf")

    for gi, g in enumerate(groups):
        tag_size = int(g["tagSize"])
        if (tag_size % 8) != 0 or tag_size > 384:
            rec.record_skip(f"tagsize_out_of_scope_{tag_size}", len(g["tests"]))
            continue
        tag_hex_len = (tag_size // 8) * 2
        for t in g["tests"]:
            tc_id = int(t["tcId"])
            res = str(t["result"])
            flags = list(t.get("flags", []))
            comment = str(t.get("comment", ""))
            key_hex = t["key"].lower()
            msg_hex = t["msg"].lower()
            tag_hex = t["tag"].lower()

            resp = proc.call(f"HMAC_SHA384 {hex_tok(key_hex)} {hex_tok(msg_hex)}")
            parts = resp.split()
            if len(parts) != 2 or parts[0] != "OK":
                rec.record_fail(
                    gi,
                    tc_id,
                    expected="OK <mac48>",
                    actual=resp,
                    detail="HMAC_SHA384 runner error",
                    flags=flags,
                    comment=comment,
                )
                continue

            computed_trunc = norm_hex(parts[1])[:tag_hex_len]
            matched = len(tag_hex) == tag_hex_len and computed_trunc == tag_hex
            if res == "valid":
                if matched:
                    rec.record_pass(gi, tc_id, f"valid:{computed_trunc}")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected=tag_hex,
                        actual=computed_trunc,
                        detail="HMAC-SHA-384 valid MAC mismatch",
                        flags=flags,
                        comment=comment,
                    )
            elif res == "invalid":
                if not matched:
                    rec.record_pass(gi, tc_id, f"invalid_rejected:{computed_trunc}")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected=f"!= {tag_hex}",
                        actual=computed_trunc,
                        detail="HMAC-SHA-384 invalid MAC unexpectedly matched",
                        flags=flags,
                        comment=comment,
                    )
            else:
                rec.record_fail(
                    gi,
                    tc_id,
                    expected="valid|invalid",
                    actual=res,
                    detail=f"Unexpected Wycheproof result value: {res!r}",
                    flags=flags,
                    comment=comment,
                )

    return rec.finalize()


def run_wycheproof_ecdsa_p384_p1363(
    suite_meta: dict[str, Any], data: dict[str, Any], pool: RunnerPool
) -> dict[str, Any]:
    groups = data["testGroups"]
    rec = SuiteRecorder(
        suite_id=suite_meta["suite_id"],
        source="C2SP/wycheproof",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_p384",
        total_upstream_groups=len(groups),
        total_upstream_vectors=int(data["numberOfTests"]),
    )
    proc = pool.get("acvp_runner_p384")
    sha_map = {"SHA-384": "SHA2-384", "SHAKE256": "SHAKE-256"}

    for gi, g in enumerate(groups):
        sha_name = str(g["sha"])
        hash_alg = sha_map.get(sha_name)
        if hash_alg is None:
            rec.record_skip(f"hash_out_of_scope_{sha_name}", len(g["tests"]))
            continue
        pk = g["publicKey"]
        if pk.get("curve") != "secp384r1":
            rec.record_skip(f"curve_out_of_scope_{pk.get('curve')}", len(g["tests"]))
            continue
        qx_hex = pk["wx"].lower()
        qy_hex = pk["wy"].lower()

        for t in g["tests"]:
            tc_id = int(t["tcId"])
            res = str(t["result"])
            flags = list(t.get("flags", []))
            comment = str(t.get("comment", ""))
            msg_hex = t["msg"].lower()
            sig_hex = t["sig"].lower()

            resp = proc.call(
                f"P384_SIGVER_P1363 {hash_alg} {hex_tok(qx_hex)} {hex_tok(qy_hex)} {hex_tok(sig_hex)} {hex_tok(msg_hex)}"
            )
            if res == "valid":
                expected_resp = "OK 1"
            elif res == "invalid":
                expected_resp = "OK 0"
            else:
                rec.record_fail(
                    gi,
                    tc_id,
                    expected="valid|invalid",
                    actual=res,
                    detail=f"Unexpected Wycheproof result value: {res!r}",
                    flags=flags,
                    comment=comment,
                )
                continue

            if resp == expected_resp:
                rec.record_pass(gi, tc_id, f"{res}:{resp}")
            else:
                rec.record_fail(
                    gi,
                    tc_id,
                    expected=expected_resp,
                    actual=resp,
                    detail=f"ECDSA P-384 ({sha_name}) P1363 verification mismatch",
                    flags=flags,
                    comment=comment,
                )

    return rec.finalize()


def run_wycheproof_mlkem_test(suite_meta: dict[str, Any], data: dict[str, Any], pool: RunnerPool) -> dict[str, Any]:
    groups = data["testGroups"]
    rec = SuiteRecorder(
        suite_id=suite_meta["suite_id"],
        source="C2SP/wycheproof",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_mlkem1024",
        total_upstream_groups=len(groups),
        total_upstream_vectors=int(data["numberOfTests"]),
    )
    proc = pool.get("acvp_runner_mlkem1024")

    for gi, g in enumerate(groups):
        for t in g["tests"]:
            tc_id = int(t["tcId"])
            res = str(t["result"])
            flags = list(t.get("flags", []))
            comment = str(t.get("comment", ""))
            seed_hex = t.get("seed", "").lower()
            ek_hex = t.get("ek", "").lower()
            c_hex = t.get("c", "").lower()
            k_hex = t.get("K", "").lower()

            d_hex = seed_hex[:64]
            z_hex = seed_hex[64:]
            kg_resp = proc.call(f"MLKEM_KEYGEN {hex_tok(d_hex)} {hex_tok(z_hex)}")

            if res == "valid":
                kg_parts = kg_resp.split()
                if len(kg_parts) != 3 or kg_parts[0] != "OK" or norm_hex(kg_parts[1]) != ek_hex:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected=f"OK <ek={ek_hex[:32]}...> <dk>",
                        actual=kg_resp[:80],
                        detail="ML-KEM-1024 keygen ek mismatch",
                        flags=flags,
                        comment=comment,
                    )
                    continue
                dk_got = norm_hex(kg_parts[2])
                dec_resp = proc.call(f"MLKEM_DECAPS {dk_got} {hex_tok(c_hex)}")
                dec_parts = dec_resp.split()
                if len(dec_parts) == 2 and dec_parts[0] == "OK" and norm_hex(dec_parts[1]) == k_hex:
                    rec.record_pass(gi, tc_id, f"valid:K={k_hex}")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected=f"OK {k_hex}",
                        actual=dec_resp,
                        detail="ML-KEM-1024 decaps shared secret mismatch",
                        flags=flags,
                        comment=comment,
                    )
            elif res == "invalid":
                if len(seed_hex) != 128:
                    if kg_resp.startswith("ERR "):
                        rec.record_pass(gi, tc_id, f"invalid_seed:{kg_resp}")
                    else:
                        rec.record_fail(
                            gi,
                            tc_id,
                            expected="ERR invalid_args (bad seed length)",
                            actual=kg_resp[:80],
                            detail="ML-KEM-1024 failed to reject invalid seed length",
                            flags=flags,
                            comment=comment,
                        )
                else:
                    kg_parts = kg_resp.split()
                    if len(kg_parts) != 3 or kg_parts[0] != "OK" or (ek_hex and norm_hex(kg_parts[1]) != ek_hex):
                        rec.record_fail(
                            gi,
                            tc_id,
                            expected="OK <ek> <dk> prior to invalid ct decaps",
                            actual=kg_resp[:80],
                            detail="ML-KEM-1024 keygen failed on valid seed with invalid ciphertext",
                            flags=flags,
                            comment=comment,
                        )
                        continue
                    dk_got = norm_hex(kg_parts[2])
                    dec_resp = proc.call(f"MLKEM_DECAPS {dk_got} {hex_tok(c_hex)}")
                    if dec_resp.startswith("ERR "):
                        rec.record_pass(gi, tc_id, f"invalid_ct:{dec_resp}")
                    else:
                        rec.record_fail(
                            gi,
                            tc_id,
                            expected="ERR invalid_args (bad ciphertext length)",
                            actual=dec_resp[:80],
                            detail="ML-KEM-1024 failed to reject invalid ciphertext length",
                            flags=flags,
                            comment=comment,
                        )
            else:
                rec.record_fail(
                    gi,
                    tc_id,
                    expected="valid|invalid",
                    actual=res,
                    detail=f"Unexpected Wycheproof result value: {res!r}",
                    flags=flags,
                    comment=comment,
                )

    return rec.finalize()


def run_wycheproof_mlkem_keygen_seed(
    suite_meta: dict[str, Any], data: dict[str, Any], pool: RunnerPool
) -> dict[str, Any]:
    groups = data["testGroups"]
    rec = SuiteRecorder(
        suite_id=suite_meta["suite_id"],
        source="C2SP/wycheproof",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_mlkem1024",
        total_upstream_groups=len(groups),
        total_upstream_vectors=int(data["numberOfTests"]),
    )
    proc = pool.get("acvp_runner_mlkem1024")

    for gi, g in enumerate(groups):
        for t in g["tests"]:
            tc_id = int(t["tcId"])
            res = str(t["result"])
            flags = list(t.get("flags", []))
            comment = str(t.get("comment", ""))
            seed_hex = t["seed"].lower()
            ek_hex = t["ek"].lower()
            dk_hex = t["dk"].lower()

            d_hex = seed_hex[:64]
            z_hex = seed_hex[64:]
            kg_resp = proc.call(f"MLKEM_KEYGEN {hex_tok(d_hex)} {hex_tok(z_hex)}")
            kg_parts = kg_resp.split()
            if (
                res == "valid"
                and len(kg_parts) == 3
                and kg_parts[0] == "OK"
                and norm_hex(kg_parts[1]) == ek_hex
                and norm_hex(kg_parts[2]) == dk_hex
            ):
                chk_ek = proc.call(f"MLKEM_CHECK_EK {ek_hex}")
                chk_dk = proc.call(f"MLKEM_CHECK_DK {dk_hex}")
                if chk_ek == "OK 1" and chk_dk == "OK 1":
                    d_hash = hashlib.sha256(bytes.fromhex(ek_hex + dk_hex)).hexdigest()
                    rec.record_pass(gi, tc_id, f"keygen:{d_hash}")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected="CHECK_EK=OK 1, CHECK_DK=OK 1",
                        actual=f"CHECK_EK={chk_ek!r}, CHECK_DK={chk_dk!r}",
                        detail="ML-KEM-1024 generated key failed check_ek/check_dk",
                        flags=flags,
                        comment=comment,
                    )
            else:
                rec.record_fail(
                    gi,
                    tc_id,
                    expected=f"OK <ek={ek_hex[:24]}...> <dk={dk_hex[:24]}...>",
                    actual=kg_resp[:80],
                    detail="ML-KEM-1024 KeyGen-Seed mismatch",
                    flags=flags,
                    comment=comment,
                )

    return rec.finalize()


def run_wycheproof_mlkem_encaps(suite_meta: dict[str, Any], data: dict[str, Any], pool: RunnerPool) -> dict[str, Any]:
    groups = data["testGroups"]
    rec = SuiteRecorder(
        suite_id=suite_meta["suite_id"],
        source="C2SP/wycheproof",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_mlkem1024",
        total_upstream_groups=len(groups),
        total_upstream_vectors=int(data["numberOfTests"]),
    )
    proc = pool.get("acvp_runner_mlkem1024")

    for gi, g in enumerate(groups):
        for t in g["tests"]:
            tc_id = int(t["tcId"])
            res = str(t["result"])
            flags = list(t.get("flags", []))
            comment = str(t.get("comment", ""))
            ek_hex = t["ek"].lower()
            m_hex = t["m"].lower()
            c_hex = t.get("c", "").lower()
            k_hex = t.get("K", "").lower()

            chk_ek = proc.call(f"MLKEM_CHECK_EK {hex_tok(ek_hex)}")
            enc_resp = proc.call(f"MLKEM_ENCAPS {hex_tok(ek_hex)} {hex_tok(m_hex)}")

            if res == "valid":
                parts = enc_resp.split()
                if (
                    chk_ek == "OK 1"
                    and len(parts) == 3
                    and parts[0] == "OK"
                    and norm_hex(parts[1]) == c_hex
                    and norm_hex(parts[2]) == k_hex
                ):
                    c_hash = hashlib.sha256(bytes.fromhex(c_hex)).hexdigest()
                    rec.record_pass(gi, tc_id, f"valid:c_sha256={c_hash}|K={k_hex}")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected=f"CHECK_EK=OK 1; ENCAPS=OK <c={c_hex[:24]}...> {k_hex}",
                        actual=f"CHECK_EK={chk_ek!r}; ENCAPS={enc_resp[:80]!r}",
                        detail="ML-KEM-1024 valid encaps mismatch",
                        flags=flags,
                        comment=comment,
                    )
            elif res == "invalid":
                if chk_ek == "OK 0" and enc_resp in ("ERR invalid_args", "ERR encaps_failed"):
                    rec.record_pass(gi, tc_id, f"invalid:check_ek=0|encaps={enc_resp}")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected="CHECK_EK=OK 0; ENCAPS=ERR invalid_args|encaps_failed",
                        actual=f"CHECK_EK={chk_ek!r}; ENCAPS={enc_resp[:80]!r}",
                        detail="ML-KEM-1024 invalid ek not rejected",
                        flags=flags,
                        comment=comment,
                    )
            else:
                rec.record_fail(
                    gi,
                    tc_id,
                    expected="valid|invalid",
                    actual=res,
                    detail=f"Unexpected Wycheproof result value: {res!r}",
                    flags=flags,
                    comment=comment,
                )

    return rec.finalize()


def run_wycheproof_mlkem_semi_expanded_decaps(
    suite_meta: dict[str, Any], data: dict[str, Any], pool: RunnerPool
) -> dict[str, Any]:
    groups = data["testGroups"]
    rec = SuiteRecorder(
        suite_id=suite_meta["suite_id"],
        source="C2SP/wycheproof",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_mlkem1024",
        total_upstream_groups=len(groups),
        total_upstream_vectors=int(data["numberOfTests"]),
    )
    proc = pool.get("acvp_runner_mlkem1024")

    for gi, g in enumerate(groups):
        for t in g["tests"]:
            tc_id = int(t["tcId"])
            res = str(t["result"])
            flags = list(t.get("flags", []))
            comment = str(t.get("comment", ""))
            dk_hex = t["dk"].lower()
            c_hex = t["c"].lower()
            k_hex = t.get("K", "").lower()

            chk_dk = proc.call(f"MLKEM_CHECK_DK {hex_tok(dk_hex)}")
            dec_resp = proc.call(f"MLKEM_DECAPS {hex_tok(dk_hex)} {hex_tok(c_hex)}")

            if res == "valid":
                parts = dec_resp.split()
                if chk_dk == "OK 1" and len(parts) == 2 and parts[0] == "OK" and norm_hex(parts[1]) == k_hex:
                    rec.record_pass(gi, tc_id, f"valid:K={k_hex}")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected=f"CHECK_DK=OK 1; DECAPS=OK {k_hex}",
                        actual=f"CHECK_DK={chk_dk!r}; DECAPS={dec_resp!r}",
                        detail="ML-KEM-1024 semi-expanded decaps valid vector mismatch",
                        flags=flags,
                        comment=comment,
                    )
            elif res == "invalid":
                if "IncorrectCiphertextLength" in flags:
                    ok = chk_dk == "OK 1" and dec_resp == "ERR invalid_args"
                else:
                    ok = chk_dk == "OK 0" and dec_resp in ("ERR invalid_args", "ERR decaps_failed")
                if ok:
                    rec.record_pass(gi, tc_id, f"invalid:check_dk={chk_dk}|decaps={dec_resp}")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected="rejected dk/ct per flags",
                        actual=f"CHECK_DK={chk_dk!r}; DECAPS={dec_resp!r}",
                        detail="ML-KEM-1024 semi-expanded decaps invalid vector not rejected",
                        flags=flags,
                        comment=comment,
                    )
            else:
                rec.record_fail(
                    gi,
                    tc_id,
                    expected="valid|invalid",
                    actual=res,
                    detail=f"Unexpected Wycheproof result value: {res!r}",
                    flags=flags,
                    comment=comment,
                )

    return rec.finalize()


def run_wycheproof_mldsa_verify(suite_meta: dict[str, Any], data: dict[str, Any], pool: RunnerPool) -> dict[str, Any]:
    groups = data["testGroups"]
    rec = SuiteRecorder(
        suite_id=suite_meta["suite_id"],
        source="C2SP/wycheproof",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_mldsa87",
        total_upstream_groups=len(groups),
        total_upstream_vectors=int(data["numberOfTests"]),
    )
    proc = pool.get("acvp_runner_mldsa87")

    for gi, g in enumerate(groups):
        pk_hex = g["publicKey"].lower()
        for t in g["tests"]:
            tc_id = int(t["tcId"])
            res = str(t["result"])
            flags = list(t.get("flags", []))
            comment = str(t.get("comment", ""))
            msg_hex = t["msg"].lower()
            ctx_hex = t.get("ctx", "").lower()
            sig_hex = t["sig"].lower()

            resp = proc.call(
                f"MLDSA_VERIFY_EXT {hex_tok(pk_hex)} {hex_tok(msg_hex)} {hex_tok(ctx_hex)} {hex_tok(sig_hex)}"
            )
            if res == "valid":
                expected_resp = "OK 1"
            elif res == "invalid":
                expected_resp = "OK 0"
            else:
                rec.record_fail(
                    gi,
                    tc_id,
                    expected="valid|invalid",
                    actual=res,
                    detail=f"Unexpected Wycheproof result value: {res!r}",
                    flags=flags,
                    comment=comment,
                )
                continue

            if resp == expected_resp:
                rec.record_pass(gi, tc_id, f"{res}:{resp}")
            else:
                rec.record_fail(
                    gi,
                    tc_id,
                    expected=expected_resp,
                    actual=resp,
                    detail="ML-DSA-87 verification verdict mismatch",
                    flags=flags,
                    comment=comment,
                )

    return rec.finalize()


def run_wycheproof_mldsa_sign_seed(
    suite_meta: dict[str, Any], data: dict[str, Any], pool: RunnerPool
) -> dict[str, Any]:
    groups = data["testGroups"]
    rec = SuiteRecorder(
        suite_id=suite_meta["suite_id"],
        source="C2SP/wycheproof",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_mldsa87",
        total_upstream_groups=len(groups),
        total_upstream_vectors=int(data["numberOfTests"]),
    )
    proc = pool.get("acvp_runner_mldsa87")
    zero_rnd = "00" * 32

    for gi, g in enumerate(groups):
        seed_hex = (g.get("privateSeed") or "").lower()
        exp_pk_hex = (g.get("publicKey") or "").lower() if g.get("publicKey") else ""

        kg_resp = proc.call(f"MLDSA_KEYGEN {hex_tok(seed_hex)}")
        kg_parts = kg_resp.split()
        kg_ok = len(kg_parts) == 3 and kg_parts[0] == "OK"
        pk_got = norm_hex(kg_parts[1]) if kg_ok else ""
        sk_got = norm_hex(kg_parts[2]) if kg_ok else ""

        for t in g["tests"]:
            tc_id = int(t["tcId"])
            res = str(t["result"])
            flags = list(t.get("flags", []))
            comment = str(t.get("comment", ""))
            rnd_hex = t.get("rnd", zero_rnd).lower()
            exp_sig = t.get("sig", "").lower()

            if res == "invalid" and "IncorrectPrivateKeyLength" in flags:
                if kg_resp == "ERR bad_seed_len":
                    rec.record_pass(gi, tc_id, "invalid_seed:ERR_bad_seed_len")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected="ERR bad_seed_len",
                        actual=kg_resp[:80],
                        detail="ML-DSA-87 failed to reject invalid privateSeed length",
                        flags=flags,
                        comment=comment,
                    )
                continue

            if not kg_ok or (exp_pk_hex and pk_got != exp_pk_hex):
                rec.record_fail(
                    gi,
                    tc_id,
                    expected=f"OK <pk={exp_pk_hex[:24]}...> <sk>",
                    actual=kg_resp[:80],
                    detail="ML-DSA-87 keygen from privateSeed failed or pk mismatch",
                    flags=flags,
                    comment=comment,
                )
                continue

            if "msg" not in t and "mu" in t:
                mu_hex = t["mu"].lower()
                sign_resp = proc.call(f"MLDSA_SIGN_MU {sk_got} {hex_tok(mu_hex)} {hex_tok(rnd_hex)}")
            else:
                msg_hex = t.get("msg", "").lower()
                ctx_hex = t.get("ctx", "").lower()
                sign_resp = proc.call(
                    f"MLDSA_SIGN_EXT {sk_got} {hex_tok(msg_hex)} {hex_tok(ctx_hex)} {hex_tok(rnd_hex)}"
                )

            if res == "valid":
                s_parts = sign_resp.split()
                if len(s_parts) == 2 and s_parts[0] == "OK" and norm_hex(s_parts[1]) == exp_sig:
                    sig_hash = hashlib.sha256(bytes.fromhex(exp_sig)).hexdigest()
                    rec.record_pass(gi, tc_id, f"valid:sig_sha256={sig_hash}")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected=f"OK <sig={exp_sig[:32]}...>",
                        actual=sign_resp[:80],
                        detail="ML-DSA-87 sign-seed signature mismatch",
                        flags=flags,
                        comment=comment,
                    )
            elif res == "invalid":
                if sign_resp == "ERR sign_failed":
                    rec.record_pass(gi, tc_id, "invalid_rejected:ERR_sign_failed")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected="ERR sign_failed",
                        actual=sign_resp[:80],
                        detail="ML-DSA-87 sign-seed invalid vector not rejected",
                        flags=flags,
                        comment=comment,
                    )
            else:
                rec.record_fail(
                    gi,
                    tc_id,
                    expected="valid|invalid",
                    actual=res,
                    detail=f"Unexpected Wycheproof result value: {res!r}",
                    flags=flags,
                    comment=comment,
                )

    return rec.finalize()


def run_wycheproof_mldsa_sign_noseed(
    suite_meta: dict[str, Any], data: dict[str, Any], pool: RunnerPool
) -> dict[str, Any]:
    groups = data["testGroups"]
    rec = SuiteRecorder(
        suite_id=suite_meta["suite_id"],
        source="C2SP/wycheproof",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_mldsa87",
        total_upstream_groups=len(groups),
        total_upstream_vectors=int(data["numberOfTests"]),
    )
    proc = pool.get("acvp_runner_mldsa87")
    zero_rnd = "00" * 32

    for gi, g in enumerate(groups):
        sk_hex = (g.get("privateKey") or "").lower()
        for t in g["tests"]:
            tc_id = int(t["tcId"])
            res = str(t["result"])
            flags = list(t.get("flags", []))
            comment = str(t.get("comment", ""))
            rnd_hex = t.get("rnd", zero_rnd).lower()
            exp_sig = t.get("sig", "").lower()

            if "msg" not in t and "mu" in t:
                mu_hex = t["mu"].lower()
                sign_resp = proc.call(f"MLDSA_SIGN_MU {hex_tok(sk_hex)} {hex_tok(mu_hex)} {hex_tok(rnd_hex)}")
            else:
                msg_hex = t.get("msg", "").lower()
                ctx_hex = t.get("ctx", "").lower()
                sign_resp = proc.call(
                    f"MLDSA_SIGN_EXT {hex_tok(sk_hex)} {hex_tok(msg_hex)} {hex_tok(ctx_hex)} {hex_tok(rnd_hex)}"
                )

            if res == "valid":
                s_parts = sign_resp.split()
                if len(s_parts) == 2 and s_parts[0] == "OK" and norm_hex(s_parts[1]) == exp_sig:
                    sig_hash = hashlib.sha256(bytes.fromhex(exp_sig)).hexdigest()
                    rec.record_pass(gi, tc_id, f"valid:sig_sha256={sig_hash}")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected=f"OK <sig={exp_sig[:32]}...>",
                        actual=sign_resp[:80],
                        detail="ML-DSA-87 sign-noseed signature mismatch",
                        flags=flags,
                        comment=comment,
                    )
            elif res == "invalid":
                expected_err = "ERR bad_sk_len" if "IncorrectPrivateKeyLength" in flags else "ERR sign_failed"
                if sign_resp == expected_err:
                    rec.record_pass(gi, tc_id, f"invalid_rejected:{sign_resp}")
                else:
                    rec.record_fail(
                        gi,
                        tc_id,
                        expected=expected_err,
                        actual=sign_resp[:80],
                        detail="ML-DSA-87 sign-noseed invalid vector not rejected as expected",
                        flags=flags,
                        comment=comment,
                    )
            else:
                rec.record_fail(
                    gi,
                    tc_id,
                    expected="valid|invalid",
                    actual=res,
                    detail=f"Unexpected Wycheproof result value: {res!r}",
                    flags=flags,
                    comment=comment,
                )

    return rec.finalize()


# ============================================================================
# 3 NIST ACVP HKDF / TLS 1.3 KDF Suite Executors
# ============================================================================


def run_acvp_kda_hkdf(
    suite_meta: dict[str, Any],
    prompt: dict[str, Any],
    expected: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    groups = prompt["testGroups"]
    total_vectors = sum(len(g["tests"]) for g in groups)
    rec = SuiteRecorder(
        suite_id=suite_meta["suite_id"],
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_sha3_kdf",
        total_upstream_groups=len(groups),
        total_upstream_vectors=total_vectors,
    )
    proc = pool.get("acvp_runner_sha3_kdf")
    exp_by_tg = {int(g["tgId"]): {int(t["tcId"]): t for t in g["tests"]} for g in expected["testGroups"]}

    for g in groups:
        tg_id = int(g["tgId"])
        test_type = str(g["testType"])
        hybrid = bool(g.get("usesHybridSharedSecret", False))
        tests = g["tests"]

        if "kdfConfiguration" in g:
            kc = g["kdfConfiguration"]
            hmac_alg = str(kc.get("hmacAlg", ""))
            if hmac_alg != "SHA2-384":
                rec.record_skip(f"hmac_alg_out_of_scope_{hmac_alg}", len(tests))
                continue
            encoding = str(kc.get("fixedInfoEncoding", ""))
            pattern = str(kc.get("fixedInfoPattern", ""))
            if encoding != "concatenation":
                rec.record_skip(f"fixed_info_encoding_out_of_scope_{encoding}", len(tests))
                continue

            for t in tests:
                tc_id = int(t["tcId"])
                kp = t["kdfParameter"]
                l_bits = int(kp["l"])
                if (l_bits % 8) != 0:
                    rec.record_skip("non_byte_aligned_l_out_of_scope", 1)
                    continue
                okm_bytes = l_bits // 8
                salt_hex = str(kp.get("salt", "")).lower()
                z_hex = str(kp["z"]).lower()
                ikm_hex = (z_hex + str(kp["t"]).lower()) if hybrid else z_hex
                fixed_info = build_sp800_56c_fixed_info(
                    pattern=pattern,
                    encoding=encoding,
                    party_u=t.get("fixedInfoPartyU", {}),
                    party_v=t.get("fixedInfoPartyV", {}),
                    l_bits=l_bits,
                    kdf_param=kp,
                )
                info_hex = fixed_info.hex()

                resp = proc.call(f"HKDF_SHA384 {hex_tok(salt_hex)} {hex_tok(ikm_hex)} {hex_tok(info_hex)} {okm_bytes}")
                parts = resp.split()
                if len(parts) != 2 or parts[0] != "OK":
                    rec.record_fail(
                        tg_id,
                        tc_id,
                        expected=f"OK <dkm {okm_bytes}B>",
                        actual=resp[:80],
                        detail=f"KDA-HKDF single-expansion runner error ({test_type})",
                        group_key="tgId",
                    )
                    continue
                dkm_got = norm_hex(parts[1])
                et = exp_by_tg[tg_id][tc_id]

                if test_type == "AFT":
                    exp_dkm = str(et["dkm"]).lower()
                    if dkm_got == exp_dkm:
                        rec.record_pass(tg_id, tc_id, f"AFT:{dkm_got}")
                    else:
                        rec.record_fail(
                            tg_id,
                            tc_id,
                            expected=exp_dkm,
                            actual=dkm_got,
                            detail="KDA-HKDF single-expansion AFT DKM mismatch",
                            group_key="tgId",
                        )
                elif test_type == "VAL":
                    prompt_dkm = str(t["dkm"]).lower()
                    actual_passed = dkm_got == prompt_dkm
                    exp_passed = bool(et["testPassed"])
                    if actual_passed == exp_passed:
                        rec.record_pass(tg_id, tc_id, f"VAL:{int(actual_passed)}:{dkm_got[:32]}")
                    else:
                        rec.record_fail(
                            tg_id,
                            tc_id,
                            expected=f"testPassed={exp_passed}",
                            actual=f"testPassed={actual_passed} (dkm={dkm_got[:32]}...)",
                            detail="KDA-HKDF single-expansion VAL verdict mismatch",
                            group_key="tgId",
                        )
                else:
                    rec.record_skip(f"test_type_out_of_scope_{test_type}", 1)

        elif "kdfMultiExpansionConfiguration" in g:
            mc = g["kdfMultiExpansionConfiguration"]
            hmac_alg = str(mc.get("hmacAlg", ""))
            if hmac_alg != "SHA2-384":
                rec.record_skip(f"hmac_alg_out_of_scope_{hmac_alg}", len(tests))
                continue

            for t in tests:
                tc_id = int(t["tcId"])
                kp = t["kdfMultiExpansionParameter"]
                iter_params = kp["iterationParameters"]
                if any((int(it["l"]) % 8) != 0 for it in iter_params):
                    rec.record_skip("non_byte_aligned_l_out_of_scope", 1)
                    continue
                salt_hex = str(kp.get("salt", "")).lower()
                z_hex = str(kp["z"]).lower()
                ikm_hex = (z_hex + str(kp["t"]).lower()) if hybrid else z_hex

                ext_resp = proc.call(f"HKDF_EXTRACT {hex_tok(salt_hex)} {hex_tok(ikm_hex)}")
                ext_parts = ext_resp.split()
                if len(ext_parts) != 2 or ext_parts[0] != "OK":
                    rec.record_fail(
                        tg_id,
                        tc_id,
                        expected="OK <prk48>",
                        actual=ext_resp[:80],
                        detail="KDA-HKDF multi-expansion HKDF_EXTRACT failed",
                        group_key="tgId",
                    )
                    continue
                prk_hex = ext_parts[1]

                dkms_got: list[str] = []
                iter_failed = False
                for it in iter_params:
                    okm_bytes = int(it["l"]) // 8
                    fi_hex = str(it["fixedInfo"]).lower()
                    exp_resp = proc.call(f"HKDF_EXPAND {prk_hex} {hex_tok(fi_hex)} {okm_bytes}")
                    ep = exp_resp.split()
                    if len(ep) != 2 or ep[0] != "OK":
                        rec.record_fail(
                            tg_id,
                            tc_id,
                            expected=f"OK <dkm {okm_bytes}B>",
                            actual=exp_resp[:80],
                            detail="KDA-HKDF multi-expansion HKDF_EXPAND failed",
                            group_key="tgId",
                        )
                        iter_failed = True
                        break
                    dkms_got.append(norm_hex(ep[1]))
                if iter_failed:
                    continue

                et = exp_by_tg[tg_id][tc_id]
                if test_type == "AFT":
                    exp_dkms = [str(x).lower() for x in et["dkms"]]
                    if dkms_got == exp_dkms:
                        rec.record_pass(tg_id, tc_id, f"MULTI_AFT:{','.join(dkms_got)}")
                    else:
                        rec.record_fail(
                            tg_id,
                            tc_id,
                            expected=str(exp_dkms),
                            actual=str(dkms_got),
                            detail="KDA-HKDF multi-expansion AFT DKMs mismatch",
                            group_key="tgId",
                        )
                elif test_type == "VAL":
                    prompt_dkms = [str(x).lower() for x in t["dkms"]]
                    actual_passed = dkms_got == prompt_dkms
                    exp_passed = bool(et["testPassed"])
                    if actual_passed == exp_passed:
                        rec.record_pass(tg_id, tc_id, f"MULTI_VAL:{int(actual_passed)}:{prk_hex}")
                    else:
                        rec.record_fail(
                            tg_id,
                            tc_id,
                            expected=f"testPassed={exp_passed}",
                            actual=f"testPassed={actual_passed}",
                            detail="KDA-HKDF multi-expansion VAL verdict mismatch",
                            group_key="tgId",
                        )
                else:
                    rec.record_skip(f"test_type_out_of_scope_{test_type}", 1)
        else:
            rec.record_skip("unknown_kda_group_schema", len(tests))

    return rec.finalize()


def run_acvp_tls13_kdf(
    suite_meta: dict[str, Any],
    prompt: dict[str, Any],
    expected: dict[str, Any],
    pool: RunnerPool,
) -> dict[str, Any]:
    groups = prompt["testGroups"]
    total_vectors = sum(len(g["tests"]) for g in groups)
    rec = SuiteRecorder(
        suite_id=suite_meta["suite_id"],
        source="usnistgov/ACVP-Server",
        family=suite_meta["family"],
        case_study=suite_meta["case_study"],
        runner="acvp_runner_sha3_kdf",
        total_upstream_groups=len(groups),
        total_upstream_vectors=total_vectors,
    )
    proc = pool.get("acvp_runner_sha3_kdf")
    exp_by_tg = {int(g["tgId"]): {int(t["tcId"]): t for t in g["tests"]} for g in expected["testGroups"]}
    zero48 = "00" * 48

    def c_sha384(data_hex: str) -> str:
        resp = proc.call(f"SHA384 {hex_tok(data_hex)}")
        parts = resp.split()
        if len(parts) != 2 or parts[0] != "OK" or len(parts[1]) != 96:
            raise RuntimeError(f"SHA384 runner error: {resp!r}")
        return parts[1]

    def c_extract(salt_hex: str, ikm_hex: str) -> str:
        resp = proc.call(f"HKDF_EXTRACT {hex_tok(salt_hex)} {hex_tok(ikm_hex)}")
        parts = resp.split()
        if len(parts) != 2 or parts[0] != "OK" or len(parts[1]) != 96:
            raise RuntimeError(f"HKDF_EXTRACT runner error: {resp!r}")
        return parts[1]

    def c_expand(prk_hex: str, info_hex: str, out_len: int) -> str:
        resp = proc.call(f"HKDF_EXPAND {prk_hex} {hex_tok(info_hex)} {out_len}")
        parts = resp.split()
        if len(parts) != 2 or parts[0] != "OK" or len(parts[1]) != out_len * 2:
            raise RuntimeError(f"HKDF_EXPAND runner error: {resp!r}")
        return parts[1]

    def c_derive_secret(secret_hex: str, label: str, messages_hex: str) -> str:
        msg_hash = c_sha384(messages_hex)
        hkdf_label = build_tls13_hkdf_label(48, label, msg_hash)
        return c_expand(secret_hex, hkdf_label, 48)

    secret_fields = (
        "clientEarlyTrafficSecret",
        "earlyExporterMasterSecret",
        "clientHandshakeTrafficSecret",
        "serverHandshakeTrafficSecret",
        "clientApplicationTrafficSecret",
        "serverApplicationTrafficSecret",
        "exporterMasterSecret",
        "resumptionMasterSecret",
    )

    for g in groups:
        tg_id = int(g["tgId"])
        hmac_alg = str(g["hmacAlg"])
        running_mode = str(g.get("runningMode", ""))
        tests = g["tests"]
        if hmac_alg != "SHA2-384":
            rec.record_skip(f"hmac_alg_out_of_scope_{hmac_alg}", len(tests))
            continue

        for t in tests:
            tc_id = int(t["tcId"])
            psk = str(t.get("psk") or zero48).lower()
            dhe = str(t.get("dhe") or zero48).lower()
            ch = str(t["helloClientRandom"]).lower()
            sh = str(t["helloServerRandom"]).lower()
            sf = str(t["finishedServerRandom"]).lower()
            cf = str(t["finishedClientRandom"]).lower()

            early_secret = c_extract(zero48, psk)
            cets = c_derive_secret(early_secret, "c e traffic", ch)
            eems = c_derive_secret(early_secret, "e exp master", ch)
            derived1 = c_derive_secret(early_secret, "derived", "")

            hs_secret = c_extract(derived1, dhe)
            chts = c_derive_secret(hs_secret, "c hs traffic", ch + sh)
            shts = c_derive_secret(hs_secret, "s hs traffic", ch + sh)
            derived2 = c_derive_secret(hs_secret, "derived", "")

            master_secret = c_extract(derived2, zero48)
            cats = c_derive_secret(master_secret, "c ap traffic", ch + sh + sf)
            sats = c_derive_secret(master_secret, "s ap traffic", ch + sh + sf)
            ems = c_derive_secret(master_secret, "exp master", ch + sh + sf)
            rms = c_derive_secret(master_secret, "res master", ch + sh + sf + cf)

            actual_map = {
                "clientEarlyTrafficSecret": cets,
                "earlyExporterMasterSecret": eems,
                "clientHandshakeTrafficSecret": chts,
                "serverHandshakeTrafficSecret": shts,
                "clientApplicationTrafficSecret": cats,
                "serverApplicationTrafficSecret": sats,
                "exporterMasterSecret": ems,
                "resumptionMasterSecret": rms,
            }
            et = exp_by_tg[tg_id][tc_id]
            mismatches = [k for k in secret_fields if actual_map[k] != str(et[k]).lower()]
            if not mismatches:
                joined = "|".join(actual_map[k] for k in secret_fields)
                rec.record_pass(tg_id, tc_id, f"{running_mode}:{hashlib.sha256(joined.encode('ascii')).hexdigest()}")
            else:
                rec.record_fail(
                    tg_id,
                    tc_id,
                    expected=str({k: str(et[k]).lower() for k in mismatches}),
                    actual=str({k: actual_map[k] for k in mismatches}),
                    detail=f"TLS 1.3 RFC 8446 key schedule mismatch ({running_mode}): {mismatches}",
                    group_key="tgId",
                )

    return rec.finalize()


# ============================================================================
# Suite Dispatch & Parity Orchestration
# ============================================================================

WYCHEPROOF_DISPATCH = {
    "Wycheproof-AES-GCM": run_wycheproof_aes_gcm,
    "Wycheproof-HKDF-SHA-384": run_wycheproof_hkdf_sha384,
    "Wycheproof-HMAC-SHA-384": run_wycheproof_hmac_sha384,
    "Wycheproof-ECDSA-P384-SHA384-P1363": run_wycheproof_ecdsa_p384_p1363,
    "Wycheproof-ECDSA-P384-SHAKE256-P1363": run_wycheproof_ecdsa_p384_p1363,
    "Wycheproof-ML-KEM-1024": run_wycheproof_mlkem_test,
    "Wycheproof-ML-KEM-1024-KeyGen-Seed": run_wycheproof_mlkem_keygen_seed,
    "Wycheproof-ML-KEM-1024-Encaps": run_wycheproof_mlkem_encaps,
    "Wycheproof-ML-KEM-1024-SemiExpanded-Decaps": run_wycheproof_mlkem_semi_expanded_decaps,
    "Wycheproof-ML-DSA-87-Verify": run_wycheproof_mldsa_verify,
    "Wycheproof-ML-DSA-87-Sign-Seed": run_wycheproof_mldsa_sign_seed,
    "Wycheproof-ML-DSA-87-Sign-NoSeed": run_wycheproof_mldsa_sign_noseed,
}


def execute_all_suites_for_toolchain(
    manifest: dict[str, Any],
    cache_dir: pathlib.Path,
    binaries: dict[str, pathlib.Path],
    spec: ToolchainSpec,
    selected_suites: set[str] | None = None,
) -> list[dict[str, Any]]:
    pool = RunnerPool(binaries, spec)
    results: list[dict[str, Any]] = []
    try:
        for suite_meta in manifest["wycheproof_suites"]:
            sid = suite_meta["suite_id"]
            if selected_suites is not None and sid not in selected_suites:
                continue
            data = json.loads((cache_dir / "wycheproof" / suite_meta["filename"]).read_text(encoding="utf-8"))
            fn = WYCHEPROOF_DISPATCH[sid]
            sr = fn(suite_meta, data, pool)
            results.append(sr)
            print(
                f"[{spec.id}] {sid:42s} exec={sr['executed_total']:4d} "
                f"pass={sr['executed_passed']:4d} fail={sr['executed_failed']:3d} "
                f"skip={sr['skipped_total']:4d} digest={sr['verdict_digest'][:12]} "
                f"({sr['elapsed_seconds']:.2f}s)",
                flush=True,
            )

        for suite_meta in manifest["acvp_hkdf_suites"]:
            sid = suite_meta["suite_id"]
            if selected_suites is not None and sid not in selected_suites:
                continue
            sdir = cache_dir / "acvp_hkdf" / sid
            prompt = json.loads((sdir / "prompt.json").read_text(encoding="utf-8"))
            expected = json.loads((sdir / "expectedResults.json").read_text(encoding="utf-8"))
            if sid == "TLS-v1.3-KDF-RFC8446":
                sr = run_acvp_tls13_kdf(suite_meta, prompt, expected, pool)
            else:
                sr = run_acvp_kda_hkdf(suite_meta, prompt, expected, pool)
            results.append(sr)
            print(
                f"[{spec.id}] {sid:42s} exec={sr['executed_total']:4d} "
                f"pass={sr['executed_passed']:4d} fail={sr['executed_failed']:3d} "
                f"skip={sr['skipped_total']:4d} digest={sr['verdict_digest'][:12]} "
                f"({sr['elapsed_seconds']:.2f}s)",
                flush=True,
            )
    finally:
        pool.close_all()
    return results


def summarize_suite_results(suite_results: list[dict[str, Any]]) -> dict[str, Any]:
    agg_skipped: dict[str, int] = {}
    overall_h = hashlib.sha256()
    for sr in suite_results:
        for reason, cnt in sr["skipped_by_reason"].items():
            agg_skipped[reason] = agg_skipped.get(reason, 0) + cnt
        overall_h.update(f"{sr['suite_id']}|{sr['verdict_digest']}\n".encode("ascii"))

    return {
        "total_suites": len(suite_results),
        "wycheproof_suites": sum(1 for sr in suite_results if sr["source"] == "C2SP/wycheproof"),
        "acvp_hkdf_suites": sum(1 for sr in suite_results if sr["source"] == "usnistgov/ACVP-Server"),
        "total_upstream_groups": sum(sr["total_upstream_groups"] for sr in suite_results),
        "total_upstream_vectors": sum(sr["total_upstream_vectors"] for sr in suite_results),
        "total_executed": sum(sr["executed_total"] for sr in suite_results),
        "total_passed": sum(sr["executed_passed"] for sr in suite_results),
        "total_failed": sum(sr["executed_failed"] for sr in suite_results),
        "total_skipped": sum(sr["skipped_total"] for sr in suite_results),
        "total_unaccounted": sum(sr["unaccounted_vectors"] for sr in suite_results),
        "skipped_by_reason": dict(sorted(agg_skipped.items())),
        "overall_verdict_digest": overall_h.hexdigest(),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Execute full offline C2SP Wycheproof & NIST ACVP HKDF/TLS 1.3 KDF conformance and CompCert parity."
    )
    parser.add_argument("--repo-root", type=pathlib.Path, default=REPO_ROOT)
    parser.add_argument("--manifest", type=pathlib.Path, default=None)
    parser.add_argument("--cache-dir", type=pathlib.Path, default=None)
    parser.add_argument("--reports-dir", type=pathlib.Path, default=None)
    parser.add_argument(
        "--toolchains",
        type=str,
        default="gcc_asan_ubsan,compcert_x86_64",
        help="Comma-separated toolchains to compile and execute.",
    )
    parser.add_argument("--suites", type=str, default="", help="Optional comma-separated suite IDs subset.")
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    manifest_path = (args.manifest or (repo_root / "acvp-conformance" / "WYCHEPROOF_HKDF_MANIFEST.json")).resolve()
    cache_dir = (args.cache_dir or (repo_root / "acvp-conformance" / "corpus_cache")).resolve()
    reports_dir = (args.reports_dir or (repo_root / "acvp-conformance" / "reports")).resolve()
    reports_dir.mkdir(parents=True, exist_ok=True)

    toolchain_ids = [t.strip() for t in args.toolchains.split(",") if t.strip()]
    for tid in toolchain_ids:
        if tid not in TOOLCHAINS:
            raise SystemExit(f"Unknown toolchain: {tid}")
    selected_suites = {s.strip() for s in args.suites.split(",") if s.strip()} or None

    t_overall = time.monotonic()

    # 1. Fail-closed manifest verification
    manifest, manifest_sha, manifest_ver = verify_manifest_fail_closed(manifest_path, cache_dir)
    print(
        f"[manifest] VERIFIED OK: {manifest_ver['verified_wycheproof_files']} Wycheproof JSON + "
        f"{manifest_ver['verified_acvp_hkdf_files']} ACVP HKDF JSON files (sha256={manifest_sha[:16]}...)",
        flush=True,
    )

    with tempfile.TemporaryDirectory(prefix="wp_hkdf_build_") as td:
        build_root = pathlib.Path(td)
        toolchain_meta: dict[str, Any] = {}
        per_toolchain_results: dict[str, list[dict[str, Any]]] = {}

        for tid in toolchain_ids:
            spec = TOOLCHAINS[tid]
            print(f"[build] Compiling 5 runners under {tid} ({spec.compiler})...", flush=True)
            bins, meta = compile_toolchain_runners(repo_root, spec, build_root / tid)
            toolchain_meta[tid] = meta
            print(f"[build] {tid}: {meta['compiler_version']}", flush=True)

            print(f"[run] Executing Wycheproof + ACVP HKDF suites under {tid}...", flush=True)
            per_toolchain_results[tid] = execute_all_suites_for_toolchain(
                manifest=manifest,
                cache_dir=cache_dir,
                binaries=bins,
                spec=spec,
                selected_suites=selected_suites,
            )

    primary_tid = toolchain_ids[0]
    secondary_tid = toolchain_ids[1] if len(toolchain_ids) > 1 else primary_tid
    primary_suites = per_toolchain_results[primary_tid]
    secondary_suites = per_toolchain_results[secondary_tid]
    primary_summary = summarize_suite_results(primary_suites)
    secondary_summary = summarize_suite_results(secondary_suites)

    sec_by_id = {sr["suite_id"]: sr for sr in secondary_suites}
    parity_comparisons: list[dict[str, Any]] = []
    parity_all_bit_exact = True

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

    parity_by_id = {c["suite_id"]: c for c in parity_comparisons}
    suites_for_report: list[dict[str, Any]] = []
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

    total_elapsed = round(time.monotonic() - t_overall, 3)
    now_utc = datetime.datetime.now(datetime.UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
    overall_ok = (
        primary_summary["total_failed"] == 0
        and primary_summary["total_unaccounted"] == 0
        and secondary_summary["total_failed"] == 0
        and secondary_summary["total_unaccounted"] == 0
        and parity_all_bit_exact
    )

    report: dict[str, Any] = {
        "schema_version": "1.0",
        "status": "passed" if overall_ok else "failed",
        "generated_utc": now_utc,
        "manifest_verification": manifest_ver,
        "upstream_provenance": {
            "wycheproof": manifest["upstream_wycheproof"],
            "acvp_server": manifest["upstream_acvp_server"],
        },
        "environment": {
            "platform": platform.platform(),
            "machine": platform.machine(),
            "python_version": platform.python_version(),
            "toolchains": toolchain_meta,
        },
        "summary": {
            **primary_summary,
            "primary_toolchain": primary_tid,
            "parity_toolchain": secondary_tid,
            "all_toolchains_bit_exact_parity": parity_all_bit_exact,
            "elapsed_seconds": total_elapsed,
        },
        "compcert_parity": {
            "reference_toolchain": primary_tid,
            "target_toolchain": secondary_tid,
            "suites_compared": len(parity_comparisons),
            "suites_bit_exact": sum(1 for c in parity_comparisons if c["bit_exact"]),
            "all_bit_exact": parity_all_bit_exact,
            "reference_overall_verdict_digest": primary_summary["overall_verdict_digest"],
            "target_overall_verdict_digest": secondary_summary["overall_verdict_digest"],
            "per_suite": parity_comparisons,
        },
        "suites": suites_for_report,
    }

    report_path = reports_dir / "wycheproof_hkdf_report.json"
    report_path.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

    print(
        f"[summary] status={report['status']} "
        f"suites={primary_summary['total_suites']} "
        f"executed={primary_summary['total_executed']} "
        f"passed={primary_summary['total_passed']} "
        f"failed={primary_summary['total_failed']} "
        f"skipped={primary_summary['total_skipped']} "
        f"unaccounted={primary_summary['total_unaccounted']} "
        f"parity={parity_all_bit_exact} "
        f"elapsed={total_elapsed}s",
        flush=True,
    )
    print(f"[report] wrote {report_path}", flush=True)
    return 0 if overall_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
