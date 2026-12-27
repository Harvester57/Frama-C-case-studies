#!/usr/bin/env python3
"""Offline Docker orchestrator for C2SP Wycheproof & NIST ACVP HKDF/TLS 1.3 KDF conformance.

Follows repository Docker VMM hygiene rules strictly:
  - ZERO host bind mounts (`-v` is never used on Windows OneDrive paths).
  - Strictly offline (`--network=none`).
  - Uses `docker create --network=none` + `docker cp` + `docker start -a` +
    `docker cp` + `docker rm -f` with `timeout -k 10 <seconds>` inside the
    ephemeral container (unique container name `acvp-wp-hkdf-*`).
  - Pre-verifies `acvp-conformance/WYCHEPROOF_HKDF_MANIFEST.json` locally
    fail-closed before launching Docker.
  - Copies back `wycheproof_hkdf_report.json` into `acvp-conformance/reports/`.
"""

from __future__ import annotations

import argparse
import io
import json
import pathlib
import subprocess
import sys
import tarfile
import time
import uuid

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
CONFORMANCE_DIR = REPO_ROOT / "acvp-conformance"
DEFAULT_REPORTS_DIR = CONFORMANCE_DIR / "reports"
DEFAULT_IMAGE = "framac-certc:local"

# Exact repository subpaths copied into /tmp/work inside the offline container.
COPY_SUBPATHS: tuple[str, ...] = (
    "acvp-conformance/WYCHEPROOF_HKDF_MANIFEST.json",
    "acvp-conformance/c",
    "acvp-conformance/scripts/run_wycheproof_hkdf.py",
    "acvp-conformance/corpus_cache/wycheproof",
    "acvp-conformance/corpus_cache/acvp_hkdf",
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


def verify_host_manifest(repo_root: pathlib.Path) -> None:
    fetch_script = repo_root / "acvp-conformance" / "scripts" / "fetch_wycheproof_hkdf_corpus.py"
    res = subprocess.run(
        [sys.executable, str(fetch_script), "--verify-only"],
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(
            f"Host fail-closed manifest verification failed (rc={res.returncode}):\n{res.stdout}\n{res.stderr}"
        )
    print(res.stdout.strip(), flush=True)


def run_docker_wycheproof_hkdf(
    repo_root: pathlib.Path,
    image: str,
    timeout_seconds: int,
    suites: str,
    reports_dir: pathlib.Path,
) -> int:
    verify_host_manifest(repo_root)
    reports_dir.mkdir(parents=True, exist_ok=True)

    container_name = f"acvp-wp-hkdf-{uuid.uuid4().hex[:10]}"
    inner_cmd: list[str] = [
        "timeout",
        "-k",
        "10",
        str(timeout_seconds),
        "python3",
        "/tmp/work/acvp-conformance/scripts/run_wycheproof_hkdf.py",
        "--repo-root",
        "/tmp/work",
        "--reports-dir",
        "/tmp/wp_hkdf_reports",
    ]
    if suites:
        inner_cmd.extend(["--suites", suites])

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
        print(f"[docker] Creating offline container {container_name} from {image}...", flush=True)
        c_res = subprocess.run(create_cmd, capture_output=True, text=True, timeout=60, check=False)
        if c_res.returncode != 0:
            raise RuntimeError(f"docker create failed (rc={c_res.returncode}):\n{c_res.stderr or c_res.stdout}")
        created = True

        staged_bytes = stream_workspace_tar_to_container(repo_root, container_name)
        print(f"[docker] Staged {staged_bytes / (1024 * 1024):.2f} MiB into {container_name}:/tmp/work", flush=True)

        print(f"[docker] Starting {container_name} (network=none, timeout={timeout_seconds}s)...", flush=True)
        start_res = subprocess.run(
            ["docker", "start", "-a", container_name],
            timeout=timeout_seconds + 60,
            check=False,
        )

        # Always attempt to retrieve the report (even on failure, so failures are preserved verbatim!)
        src_in_c = f"{container_name}:/tmp/wp_hkdf_reports/wycheproof_hkdf_report.json"
        dst_host = reports_dir / "wycheproof_hkdf_report.json"
        cp_res = subprocess.run(
            ["docker", "cp", src_in_c, str(dst_host)],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        if cp_res.returncode == 0 and dst_host.is_file():
            parsed = json.loads(dst_host.read_text(encoding="utf-8"))
            dst_host.write_bytes((json.dumps(parsed, indent=2) + "\n").encode("utf-8"))
            print(f"[docker] Retrieved {dst_host} (status={parsed.get('status')})", flush=True)
        else:
            print(
                f"[docker] Warning: could not copy wycheproof_hkdf_report.json from container: "
                f"{(cp_res.stderr or cp_res.stdout).strip()}",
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
        description="Run Wycheproof & NIST ACVP HKDF/TLS 1.3 KDF conformance offline inside Docker without bind mounts."
    )
    parser.add_argument("--repo-root", type=pathlib.Path, default=REPO_ROOT)
    parser.add_argument("--image", type=str, default=DEFAULT_IMAGE)
    parser.add_argument("--timeout", type=int, default=1200)
    parser.add_argument("--suites", type=str, default="")
    parser.add_argument("--reports-dir", type=pathlib.Path, default=DEFAULT_REPORTS_DIR)
    args = parser.parse_args(argv)

    return run_docker_wycheproof_hkdf(
        repo_root=args.repo_root.resolve(),
        image=args.image,
        timeout_seconds=args.timeout,
        suites=args.suites,
        reports_dir=args.reports_dir.resolve(),
    )


if __name__ == "__main__":
    raise SystemExit(main())
