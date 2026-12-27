#!/usr/bin/env python3
"""Offline Docker orchestrator for OpenSSL 3.5.7 differential fuzzing.

Follows repository Docker VMM hygiene rules strictly:
  - ZERO host bind mounts (`-v` is never used on Windows OneDrive paths).
  - Strictly offline (`--network=none`).
  - Uses `docker create --network=none --name acvp-diff-fuzz-<pid>` +
    `docker cp -` tar stream + `docker start -a` + `docker cp` + `docker rm -f`,
    bounded with `timeout -k 10 1200` inside the ephemeral container.
  - Copies back `openssl_diff_fuzz_report.json` into `acvp-conformance/reports/`
    and normalizes LF line endings.
"""

from __future__ import annotations

import argparse
import io
import json
import os
import pathlib
import subprocess
import sys
import tarfile
import time

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
CONFORMANCE_DIR = REPO_ROOT / "acvp-conformance"
DEFAULT_REPORT_PATH = CONFORMANCE_DIR / "reports" / "openssl_diff_fuzz_report.json"
DEFAULT_IMAGE = "framac-certc:local"
DEFAULT_TIMEOUT_SECONDS = 1200
DEFAULT_SYM_SEED = "0x5a3c9e71b2d4f019"
DEFAULT_ASYM_SEED = "0x7c41d82e9f05a3b1"
DEFAULT_TOOLCHAINS = "gcc_asan_ubsan,clang_ubsan_trap,compcert_x86_64"

# Exact repository subpaths copied into /tmp/work inside the offline container.
COPY_SUBPATHS: tuple[str, ...] = (
    "acvp-conformance/fuzz",
    "acvp-conformance/scripts/run_openssl_diff_fuzz.py",
    "aes256-gcm-case-study/c",
    "aes128-case-study/c",
    "sha3-kdf-case-study/c",
    "p384-case-study/c",
    "mlkem1024-case-study/c",
    "mldsa87-case-study/c",
)

IGNORED_NAMES: frozenset[str] = frozenset({"__pycache__", ".pytest_cache", ".mypy_cache"})


def iter_files_to_stage(repo_root: pathlib.Path) -> list[tuple[pathlib.Path, str]]:
    staged: list[tuple[pathlib.Path, str]] = []
    for rel_str in COPY_SUBPATHS:
        src = repo_root / rel_str
        if not src.exists():
            raise FileNotFoundError(f"Required input path missing: {src}")
        if src.is_file():
            staged.append((src, f"work/{rel_str}"))
            continue
        for item in sorted(src.rglob("*")):
            if any(part in IGNORED_NAMES for part in item.parts):
                continue
            if item.is_file():
                rel_posix = item.relative_to(repo_root).as_posix()
                staged.append((item, f"work/{rel_posix}"))
    return staged


def stream_workspace_tar_to_container(repo_root: pathlib.Path, container_name: str) -> int:
    """Stream required files into /tmp/work inside the container via `docker cp -`."""
    files = iter_files_to_stage(repo_root)
    proc = subprocess.Popen(
        ["docker", "cp", "-", f"{container_name}:/tmp"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    assert proc.stdin is not None
    total_bytes = 0
    try:
        with tarfile.open(fileobj=proc.stdin, mode="w|", format=tarfile.PAX_FORMAT) as tf:
            for host_path, arcname in files:
                data = host_path.read_bytes()
                info = tarfile.TarInfo(name=arcname)
                info.size = len(data)
                info.mode = 0o755 if host_path.suffix == ".py" else 0o644
                info.mtime = int(host_path.stat().st_mtime)
                tf.addfile(info, io.BytesIO(data))
                total_bytes += len(data)
    finally:
        if not proc.stdin.closed:
            proc.stdin.close()

    stdout_bytes, stderr_bytes = proc.communicate(timeout=300)
    if proc.returncode != 0:
        raise RuntimeError(
            f"docker cp into {container_name}:/tmp failed (rc={proc.returncode}):\n"
            f"STDOUT: {stdout_bytes.decode('utf-8', errors='replace')}\n"
            f"STDERR: {stderr_bytes.decode('utf-8', errors='replace')}"
        )
    return total_bytes


def run_docker_diff_fuzz(
    repo_root: pathlib.Path,
    image: str,
    timeout_seconds: int,
    timeout_per_run: int,
    sym_seed: str,
    asym_seed: str,
    scale: float,
    toolchains: str,
    jobs: int,
    report_path: pathlib.Path,
) -> int:
    report_path.parent.mkdir(parents=True, exist_ok=True)
    container_name = f"acvp-diff-fuzz-{os.getpid()}"
    container_report_path = "/tmp/diff_fuzz_reports/openssl_diff_fuzz_report.json"

    inner_cmd: list[str] = [
        "timeout",
        "-k",
        "10",
        str(timeout_seconds),
        "python3",
        "/tmp/work/acvp-conformance/scripts/run_openssl_diff_fuzz.py",
        "--repo-root",
        "/tmp/work",
        "--report-path",
        container_report_path,
        "--sym-seed",
        sym_seed,
        "--asym-seed",
        asym_seed,
        "--scale",
        f"{scale:.6g}",
        "--toolchains",
        toolchains,
        "--timeout-per-run",
        str(timeout_per_run),
        "--jobs",
        str(jobs),
    ]

    create_cmd = [
        "docker",
        "create",
        "--network=none",
        "--name",
        container_name,
        image,
        *inner_cmd,
    ]

    t0 = time.monotonic()
    created = False
    try:
        # Remove any stale container with the same PID name defensively
        subprocess.run(
            ["docker", "rm", "-f", container_name],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        print(f"[docker] Creating offline container {container_name} from {image}...", flush=True)
        c_res = subprocess.run(create_cmd, capture_output=True, text=True, timeout=60, check=False)
        if c_res.returncode != 0:
            raise RuntimeError(f"docker create failed (rc={c_res.returncode}):\n{c_res.stderr or c_res.stdout}")
        created = True

        staged_bytes = stream_workspace_tar_to_container(repo_root, container_name)
        print(
            f"[docker] Staged {staged_bytes / (1024 * 1024):.2f} MiB into {container_name}:/tmp/work",
            flush=True,
        )

        print(
            f"[docker] Starting {container_name} (network=none, timeout={timeout_seconds}s, scale={scale:g})...",
            flush=True,
        )
        start_res = subprocess.run(
            ["docker", "start", "-a", container_name],
            timeout=timeout_seconds + 60,
            check=False,
        )

        # Always retrieve report even on non-zero exit so failures are preserved verbatim
        cp_res = subprocess.run(
            ["docker", "cp", f"{container_name}:{container_report_path}", str(report_path)],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        if cp_res.returncode == 0 and report_path.is_file():
            parsed = json.loads(report_path.read_text(encoding="utf-8"))
            report_path.write_bytes((json.dumps(parsed, indent=2) + "\n").encode("utf-8"))
            print(f"[docker] Retrieved {report_path} (status={parsed.get('status')})", flush=True)
        else:
            print(
                f"[docker] Warning: could not copy report from container: {(cp_res.stderr or cp_res.stdout).strip()}",
                file=sys.stderr,
                flush=True,
            )

        elapsed = round(time.monotonic() - t0, 2)
        print(f"[docker] Container finished with rc={start_res.returncode} in {elapsed}s", flush=True)
        return start_res.returncode
    finally:
        if created:
            subprocess.run(
                ["docker", "rm", "-f", container_name],
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=("Run OpenSSL 3.5.7 differential fuzzing strictly offline inside Docker without host bind mounts.")
    )
    parser.add_argument("--repo-root", type=pathlib.Path, default=REPO_ROOT, help="Repository root path.")
    parser.add_argument("--image", type=str, default=DEFAULT_IMAGE, help="Offline Docker image tag.")
    parser.add_argument(
        "--timeout",
        type=int,
        default=DEFAULT_TIMEOUT_SECONDS,
        help="Container execution timeout in seconds (default: 1200).",
    )
    parser.add_argument(
        "--timeout-per-run",
        type=int,
        default=600,
        help="Per-binary execution timeout in seconds (default: 600).",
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
        help="Iteration scale factor forwarded to both fuzz binaries (default: 1.0).",
    )
    parser.add_argument(
        "--toolchains",
        type=str,
        default=DEFAULT_TOOLCHAINS,
        help="Comma-separated toolchain IDs to build and compare.",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=6,
        help="Max concurrent toolchain/binary executions inside container (default: 6).",
    )
    parser.add_argument(
        "--report-path",
        type=pathlib.Path,
        default=DEFAULT_REPORT_PATH,
        help="Host destination path for openssl_diff_fuzz_report.json.",
    )
    args = parser.parse_args(argv)

    return run_docker_diff_fuzz(
        repo_root=args.repo_root.resolve(),
        image=args.image,
        timeout_seconds=args.timeout,
        timeout_per_run=args.timeout_per_run,
        sym_seed=args.sym_seed,
        asym_seed=args.asym_seed,
        scale=args.scale,
        toolchains=args.toolchains,
        jobs=args.jobs,
        report_path=args.report_path.resolve(),
    )


if __name__ == "__main__":
    raise SystemExit(main())
