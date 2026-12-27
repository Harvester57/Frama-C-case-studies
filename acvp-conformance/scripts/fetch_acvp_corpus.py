#!/usr/bin/env python3
"""Fetch and cryptographically verify pinned NIST ACVP and CAVP test corpora.

Downloads the exact pinned upstream files from:
  1. usnistgov/ACVP-Server (gen-val/json-files/<suite>/{prompt,expectedResults}.json)
     at the pinned commit SHA recorded in acvp-conformance/ACVP_MANIFEST.json.
  2. NIST CSRC CAVP SP 800-38D AES-256-GCM test vectors (gcmtestvectors.zip ->
     gcmEncryptExtIV256.rsp and gcmDecrypt256.rsp), because upstream
     usnistgov/ACVP-Server gen-val/json-files/ACVP-AES-GCM-1.0 registers only
     keyLen == 128 (0 AES-256-GCM vectors).

In normal mode, strictly verifies every file's byte length and SHA-256 digest
against acvp-conformance/ACVP_MANIFEST.json (fail-closed on any mismatch).
Pass --update-manifest only when intentionally bootstrapping or refreshing pins.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import pathlib
import sys
import urllib.request
import zipfile
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
CONFORMANCE_DIR = REPO_ROOT / "acvp-conformance"
MANIFEST_PATH = CONFORMANCE_DIR / "ACVP_MANIFEST.json"
CACHE_DIR = CONFORMANCE_DIR / "corpus_cache"

UPSTREAM_REPO = "usnistgov/ACVP-Server"
UPSTREAM_TAG = "v1.1.0.44"
UPSTREAM_COMMIT_SHA = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"

CAVP_GCM_ZIP_URL = (
    "https://csrc.nist.gov/CSRC/media/Projects/"
    "Cryptographic-Algorithm-Validation-Program/documents/mac/gcmtestvectors.zip"
)
CAVP_GCM_MEMBERS: tuple[str, ...] = (
    "gcmEncryptExtIV256.rsp",
    "gcmDecrypt256.rsp",
)

ACVP_SUITES: tuple[dict[str, str], ...] = (
    {"suite_id": "ACVP-AES-GCM-1.0", "family": "aes_gcm", "case_study": "aes256-gcm-case-study"},
    {"suite_id": "ACVP-AES-ECB-1.0", "family": "aes_ecb", "case_study": "aes256-gcm-case-study+aes128-case-study"},
    {"suite_id": "SHA3-256-2.0", "family": "sha3_shake", "case_study": "sha3-kdf-case-study"},
    {"suite_id": "SHA3-384-2.0", "family": "sha3_shake", "case_study": "sha3-kdf-case-study"},
    {"suite_id": "SHA3-512-2.0", "family": "sha3_shake", "case_study": "sha3-kdf-case-study"},
    {"suite_id": "SHAKE-128-1.0", "family": "sha3_shake", "case_study": "sha3-kdf-case-study"},
    {"suite_id": "SHAKE-256-1.0", "family": "sha3_shake", "case_study": "sha3-kdf-case-study"},
    {"suite_id": "SHAKE-128-FIPS202", "family": "sha3_shake", "case_study": "sha3-kdf-case-study"},
    {"suite_id": "SHAKE-256-FIPS202", "family": "sha3_shake", "case_study": "sha3-kdf-case-study"},
    {"suite_id": "SHA2-384-1.0", "family": "sha384", "case_study": "sha3-kdf-case-study"},
    {"suite_id": "HMAC-SHA2-384-1.0", "family": "hmac_sha384", "case_study": "sha3-kdf-case-study"},
    {"suite_id": "HMAC-SHA2-384-2.0", "family": "hmac_sha384", "case_study": "sha3-kdf-case-study"},
    {"suite_id": "ML-KEM-keyGen-FIPS203", "family": "mlkem1024", "case_study": "mlkem1024-case-study"},
    {"suite_id": "ML-KEM-encapDecap-FIPS203", "family": "mlkem1024", "case_study": "mlkem1024-case-study"},
    {"suite_id": "ML-DSA-keyGen-FIPS204", "family": "mldsa87", "case_study": "mldsa87-case-study"},
    {"suite_id": "ML-DSA-sigGen-FIPS204", "family": "mldsa87", "case_study": "mldsa87-case-study"},
    {"suite_id": "ML-DSA-sigVer-FIPS204", "family": "mldsa87", "case_study": "mldsa87-case-study"},
    {"suite_id": "ECDSA-KeyGen-FIPS186-5", "family": "ecdsa_p384", "case_study": "p384-case-study"},
    {"suite_id": "ECDSA-KeyVer-FIPS186-5", "family": "ecdsa_p384", "case_study": "p384-case-study"},
    {"suite_id": "ECDSA-KeyVer-1.0", "family": "ecdsa_p384", "case_study": "p384-case-study"},
    {"suite_id": "ECDSA-SigGen-FIPS186-5", "family": "ecdsa_p384", "case_study": "p384-case-study+sha3-kdf-case-study"},
    {"suite_id": "ECDSA-SigVer-FIPS186-5", "family": "ecdsa_p384", "case_study": "p384-case-study+sha3-kdf-case-study"},
    {"suite_id": "ECDSA-SigVer-1.0", "family": "ecdsa_p384", "case_study": "p384-case-study+sha3-kdf-case-study"},
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def http_get_bytes(url: str) -> bytes:
    req = urllib.request.Request(url, headers={"User-Agent": "frama-c-case-studies-acvp-conformance/1.0"})
    with urllib.request.urlopen(req, timeout=120) as resp:
        return resp.read()


def count_json_groups_and_cases(data: bytes) -> tuple[int, int]:
    obj = json.loads(data.decode("utf-8"))
    groups = obj.get("testGroups", [])
    total_groups = len(groups)
    total_cases = sum(len(g.get("tests", [])) for g in groups)
    return total_groups, total_cases


def count_cavp_rsp_groups_and_cases(data: bytes) -> tuple[int, int]:
    text = data.decode("utf-8", errors="replace")
    groups = 0
    cases = 0
    in_header = False
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if line.startswith("[") and line.endswith("]"):
            if not in_header:
                groups += 1
                in_header = True
        elif line.startswith("Count ="):
            cases += 1
            in_header = False
        elif line == "":
            in_header = False
    return groups, cases


def build_and_fetch_manifest(cache_dir: pathlib.Path, manifest_path: pathlib.Path) -> dict[str, Any]:
    acvp_entries: list[dict[str, Any]] = []
    for meta in ACVP_SUITES:
        suite_id = meta["suite_id"]
        suite_dir = cache_dir / "acvp" / suite_id
        suite_dir.mkdir(parents=True, exist_ok=True)
        files_meta: dict[str, dict[str, Any]] = {}
        for fname in ("prompt.json", "expectedResults.json"):
            rel = f"{suite_id}/{fname}"
            url = f"https://raw.githubusercontent.com/{UPSTREAM_REPO}/{UPSTREAM_COMMIT_SHA}/gen-val/json-files/{rel}"
            dest = suite_dir / fname
            data = http_get_bytes(url)
            dest.write_bytes(data)
            groups, cases = count_json_groups_and_cases(data)
            files_meta[fname] = {
                "upstream_relpath": rel,
                "url": url,
                "bytes": len(data),
                "sha256": sha256_bytes(data),
                "test_groups": groups,
                "test_cases": cases,
            }
            print(
                f"[fetch] {rel}: {len(data):,} B, {groups} groups, {cases} cases, sha256={files_meta[fname]['sha256'][:16]}..."
            )
        if files_meta["prompt.json"]["test_groups"] != files_meta["expectedResults.json"]["test_groups"]:
            raise RuntimeError(f"Group count mismatch in {suite_id}")
        if files_meta["prompt.json"]["test_cases"] != files_meta["expectedResults.json"]["test_cases"]:
            raise RuntimeError(f"Case count mismatch in {suite_id}")
        acvp_entries.append(
            {
                "suite_id": suite_id,
                "family": meta["family"],
                "case_study": meta["case_study"],
                "test_groups": files_meta["prompt.json"]["test_groups"],
                "test_cases": files_meta["prompt.json"]["test_cases"],
                "files": files_meta,
            }
        )

    # Fetch NIST CSRC CAVP SP 800-38D AES-256-GCM archive
    cavp_dir = cache_dir / "cavp_gcm"
    cavp_dir.mkdir(parents=True, exist_ok=True)
    zip_data = http_get_bytes(CAVP_GCM_ZIP_URL)
    zip_sha = sha256_bytes(zip_data)
    cavp_files: dict[str, dict[str, Any]] = {}
    with zipfile.ZipFile(io.BytesIO(zip_data)) as zf:
        for member in CAVP_GCM_MEMBERS:
            member_bytes = zf.read(member)
            dest = cavp_dir / member
            dest.write_bytes(member_bytes)
            groups, cases = count_cavp_rsp_groups_and_cases(member_bytes)
            cavp_files[member] = {
                "archive_member": member,
                "bytes": len(member_bytes),
                "sha256": sha256_bytes(member_bytes),
                "test_groups": groups,
                "test_cases": cases,
            }
            print(
                f"[fetch] cavp/{member}: {len(member_bytes):,} B, {groups} groups, {cases} cases, sha256={cavp_files[member]['sha256'][:16]}..."
            )

    manifest: dict[str, Any] = {
        "schema_version": "1.0",
        "description": (
            "Pinned upstream NIST ACVP-Server JSON corpus and NIST CSRC CAVP SP 800-38D "
            "AES-256-GCM corpus for full C99 conformance validation."
        ),
        "upstream_acvp_server": {
            "repo": UPSTREAM_REPO,
            "url": f"https://github.com/{UPSTREAM_REPO}",
            "tag": UPSTREAM_TAG,
            "commit_sha": UPSTREAM_COMMIT_SHA,
            "base_path": "gen-val/json-files",
        },
        "upstream_cavp_gcm": {
            "source": "NIST CSRC Cryptographic Algorithm Validation Program (SP 800-38D GCMVS)",
            "url": CAVP_GCM_ZIP_URL,
            "archive_bytes": len(zip_data),
            "archive_sha256": zip_sha,
            "rationale": (
                "usnistgov/ACVP-Server gen-val/json-files/ACVP-AES-GCM-1.0 registers only "
                "keyLen=128 (60 vectors, 0 AES-256-GCM vectors). Official NIST CAVP "
                "gcmEncryptExtIV256.rsp and gcmDecrypt256.rsp supply complete authoritative "
                "SP 800-38D AES-256-GCM encrypt and decrypt conformance vectors."
            ),
            "files": cavp_files,
        },
        "acvp_suites": acvp_entries,
    }
    manifest_text = json.dumps(manifest, indent=2) + "\n"
    manifest_path.write_bytes(manifest_text.encode("utf-8"))
    print(f"[manifest] wrote {manifest_path}")
    return manifest


def verify_or_fetch_from_manifest(
    cache_dir: pathlib.Path,
    manifest_path: pathlib.Path,
    verify_only: bool,
) -> None:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    # 1. Verify / fetch ACVP JSON files
    for suite in manifest["acvp_suites"]:
        suite_id = suite["suite_id"]
        suite_dir = cache_dir / "acvp" / suite_id
        suite_dir.mkdir(parents=True, exist_ok=True)
        for fname, fmeta in suite["files"].items():
            dest = suite_dir / fname
            if not dest.exists():
                if verify_only:
                    raise FileNotFoundError(f"Missing cached file (verify-only mode): {dest}")
                data = http_get_bytes(fmeta["url"])
                dest.write_bytes(data)
            actual_size = dest.stat().st_size
            actual_sha = sha256_file(dest)
            if actual_size != fmeta["bytes"] or actual_sha != fmeta["sha256"]:
                raise RuntimeError(
                    f"Integrity mismatch for {suite_id}/{fname}: "
                    f"expected ({fmeta['bytes']} B, {fmeta['sha256']}), "
                    f"got ({actual_size} B, {actual_sha})"
                )

    # 2. Verify / fetch NIST CAVP GCM .rsp files
    cavp = manifest["upstream_cavp_gcm"]
    cavp_dir = cache_dir / "cavp_gcm"
    cavp_dir.mkdir(parents=True, exist_ok=True)
    missing_cavp = [m for m in cavp["files"] if not (cavp_dir / m).exists()]
    if missing_cavp:
        if verify_only:
            raise FileNotFoundError(f"Missing cached CAVP files (verify-only mode): {missing_cavp}")
        zip_data = http_get_bytes(cavp["url"])
        actual_zip_sha = sha256_bytes(zip_data)
        if len(zip_data) != cavp["archive_bytes"] or actual_zip_sha != cavp["archive_sha256"]:
            raise RuntimeError(
                f"Archive integrity mismatch for {cavp['url']}: "
                f"expected ({cavp['archive_bytes']} B, {cavp['archive_sha256']}), "
                f"got ({len(zip_data)} B, {actual_zip_sha})"
            )
        with zipfile.ZipFile(io.BytesIO(zip_data)) as zf:
            for member in cavp["files"]:
                (cavp_dir / member).write_bytes(zf.read(member))

    for member, fmeta in cavp["files"].items():
        dest = cavp_dir / member
        actual_size = dest.stat().st_size
        actual_sha = sha256_file(dest)
        if actual_size != fmeta["bytes"] or actual_sha != fmeta["sha256"]:
            raise RuntimeError(
                f"Integrity mismatch for cavp/{member}: "
                f"expected ({fmeta['bytes']} B, {fmeta['sha256']}), "
                f"got ({actual_size} B, {actual_sha})"
            )

    total_acvp_files = sum(len(s["files"]) for s in manifest["acvp_suites"])
    total_cavp_files = len(cavp["files"])
    print(
        f"[verify] OK: {total_acvp_files} ACVP JSON files + {total_cavp_files} CAVP RSP files match {manifest_path.name}"
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Fetch and verify pinned NIST ACVP/CAVP corpus files.")
    parser.add_argument(
        "--cache-dir", type=pathlib.Path, default=CACHE_DIR, help="Directory to store cached corpus files."
    )
    parser.add_argument("--manifest", type=pathlib.Path, default=MANIFEST_PATH, help="Path to ACVP_MANIFEST.json.")
    parser.add_argument(
        "--update-manifest", action="store_true", help="Download upstream files and rewrite ACVP_MANIFEST.json."
    )
    parser.add_argument("--verify-only", action="store_true", help="Verify cached files offline without downloading.")
    args = parser.parse_args(argv)

    if args.update_manifest:
        if args.verify_only:
            raise SystemExit("Cannot combine --update-manifest with --verify-only")
        build_and_fetch_manifest(args.cache_dir, args.manifest)
    else:
        verify_or_fetch_from_manifest(args.cache_dir, args.manifest, verify_only=args.verify_only)
    return 0


if __name__ == "__main__":
    sys.exit(main())
