#!/usr/bin/env python3
"""Fetch and cryptographically verify pinned C2SP Wycheproof and NIST ACVP HKDF/TLS1.3-KDF corpora.

Downloads and verifies:
  1. 12 C2SP/wycheproof testvectors_v1 JSON suites covering AES-256-GCM, HKDF-SHA-384,
     HMAC-SHA-384, ECDSA P-384 (SHA-384 & SHAKE-256 P1363), ML-KEM-1024, and ML-DSA-87.
  2. 3 NIST usnistgov/ACVP-Server (v1.1.0.44) HKDF / TLS 1.3 KDF suites:
     KDA-HKDF-Sp800-56Cr1, KDA-HKDF-Sp800-56Cr2, and TLS-v1.3-KDF-RFC8446.

In normal mode, fails closed on any byte-size or SHA-256 mismatch against
acvp-conformance/WYCHEPROOF_HKDF_MANIFEST.json.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import sys
import urllib.request
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
CONFORMANCE_DIR = REPO_ROOT / "acvp-conformance"
MANIFEST_PATH = CONFORMANCE_DIR / "WYCHEPROOF_HKDF_MANIFEST.json"
CACHE_DIR = CONFORMANCE_DIR / "corpus_cache"

WYCHEPROOF_REPO = "C2SP/wycheproof"
WYCHEPROOF_COMMIT_SHA = "cb2308fa39a7451e03405ef4796d62dc9924d82d"

ACVP_REPO = "usnistgov/ACVP-Server"
ACVP_TAG = "v1.1.0.44"
ACVP_COMMIT_SHA = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"

WYCHEPROOF_SUITES: tuple[dict[str, str], ...] = (
    {
        "suite_id": "Wycheproof-AES-GCM",
        "filename": "aes_gcm_test.json",
        "family": "aes_gcm",
        "case_study": "aes256-gcm-case-study",
    },
    {
        "suite_id": "Wycheproof-HKDF-SHA-384",
        "filename": "hkdf_sha384_test.json",
        "family": "hkdf_sha384",
        "case_study": "sha3-kdf-case-study",
    },
    {
        "suite_id": "Wycheproof-HMAC-SHA-384",
        "filename": "hmac_sha384_test.json",
        "family": "hmac_sha384",
        "case_study": "sha3-kdf-case-study",
    },
    {
        "suite_id": "Wycheproof-ECDSA-P384-SHA384-P1363",
        "filename": "ecdsa_secp384r1_sha384_p1363_test.json",
        "family": "ecdsa_p384",
        "case_study": "p384-case-study+sha3-kdf-case-study",
    },
    {
        "suite_id": "Wycheproof-ECDSA-P384-SHAKE256-P1363",
        "filename": "ecdsa_secp384r1_shake256_p1363_test.json",
        "family": "ecdsa_p384",
        "case_study": "p384-case-study+sha3-kdf-case-study",
    },
    {
        "suite_id": "Wycheproof-ML-KEM-1024",
        "filename": "mlkem_1024_test.json",
        "family": "mlkem1024",
        "case_study": "mlkem1024-case-study",
    },
    {
        "suite_id": "Wycheproof-ML-KEM-1024-KeyGen-Seed",
        "filename": "mlkem_1024_keygen_seed_test.json",
        "family": "mlkem1024",
        "case_study": "mlkem1024-case-study",
    },
    {
        "suite_id": "Wycheproof-ML-KEM-1024-Encaps",
        "filename": "mlkem_1024_encaps_test.json",
        "family": "mlkem1024",
        "case_study": "mlkem1024-case-study",
    },
    {
        "suite_id": "Wycheproof-ML-KEM-1024-SemiExpanded-Decaps",
        "filename": "mlkem_1024_semi_expanded_decaps_test.json",
        "family": "mlkem1024",
        "case_study": "mlkem1024-case-study",
    },
    {
        "suite_id": "Wycheproof-ML-DSA-87-Verify",
        "filename": "mldsa_87_verify_test.json",
        "family": "mldsa87",
        "case_study": "mldsa87-case-study",
    },
    {
        "suite_id": "Wycheproof-ML-DSA-87-Sign-Seed",
        "filename": "mldsa_87_sign_seed_test.json",
        "family": "mldsa87",
        "case_study": "mldsa87-case-study",
    },
    {
        "suite_id": "Wycheproof-ML-DSA-87-Sign-NoSeed",
        "filename": "mldsa_87_sign_noseed_test.json",
        "family": "mldsa87",
        "case_study": "mldsa87-case-study",
    },
)

ACVP_HKDF_SUITES: tuple[dict[str, str], ...] = (
    {"suite_id": "KDA-HKDF-Sp800-56Cr1", "family": "hkdf_sha384", "case_study": "sha3-kdf-case-study"},
    {"suite_id": "KDA-HKDF-Sp800-56Cr2", "family": "hkdf_sha384", "case_study": "sha3-kdf-case-study"},
    {"suite_id": "TLS-v1.3-KDF-RFC8446", "family": "tls13_hkdf_sha384", "case_study": "sha3-kdf-case-study"},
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
    req = urllib.request.Request(url, headers={"User-Agent": "frama-c-case-studies-wycheproof-hkdf/1.0"})
    with urllib.request.urlopen(req, timeout=120) as resp:
        return resp.read()


def count_json_groups_and_cases(data: bytes) -> tuple[int, int]:
    obj = json.loads(data.decode("utf-8"))
    groups = obj.get("testGroups", [])
    return len(groups), sum(len(g.get("tests", [])) for g in groups)


def build_and_fetch_manifest(cache_dir: pathlib.Path, manifest_path: pathlib.Path) -> dict[str, Any]:
    wp_dir = cache_dir / "wycheproof"
    wp_dir.mkdir(parents=True, exist_ok=True)
    wp_entries: list[dict[str, Any]] = []
    for meta in WYCHEPROOF_SUITES:
        fname = meta["filename"]
        rel = f"testvectors_v1/{fname}"
        url = f"https://raw.githubusercontent.com/{WYCHEPROOF_REPO}/{WYCHEPROOF_COMMIT_SHA}/{rel}"
        data = http_get_bytes(url)
        dest = wp_dir / fname
        dest.write_bytes(data)
        groups, cases = count_json_groups_and_cases(data)
        obj = json.loads(data.decode("utf-8"))
        if obj.get("numberOfTests") != cases:
            raise RuntimeError(f"Wycheproof count mismatch in {fname}: header={obj.get('numberOfTests')} vs {cases}")
        entry = {
            "suite_id": meta["suite_id"],
            "filename": fname,
            "family": meta["family"],
            "case_study": meta["case_study"],
            "upstream_relpath": rel,
            "url": url,
            "algorithm": obj.get("algorithm", ""),
            "schema": obj.get("schema", ""),
            "bytes": len(data),
            "sha256": sha256_bytes(data),
            "test_groups": groups,
            "test_cases": cases,
        }
        wp_entries.append(entry)
        print(
            f"[fetch] wycheproof/{fname}: {len(data):,} B, {groups} groups, {cases} cases, sha256={entry['sha256'][:16]}..."
        )

    acvp_entries: list[dict[str, Any]] = []
    for meta in ACVP_HKDF_SUITES:
        suite_id = meta["suite_id"]
        suite_dir = cache_dir / "acvp_hkdf" / suite_id
        suite_dir.mkdir(parents=True, exist_ok=True)
        files_meta: dict[str, dict[str, Any]] = {}
        for fname in ("prompt.json", "expectedResults.json"):
            rel = f"{suite_id}/{fname}"
            url = f"https://raw.githubusercontent.com/{ACVP_REPO}/{ACVP_COMMIT_SHA}/gen-val/json-files/{rel}"
            data = http_get_bytes(url)
            (suite_dir / fname).write_bytes(data)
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
                f"[fetch] acvp_hkdf/{rel}: {len(data):,} B, {groups} groups, {cases} cases, sha256={files_meta[fname]['sha256'][:16]}..."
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

    manifest: dict[str, Any] = {
        "schema_version": "1.0",
        "description": (
            "Pinned C2SP/wycheproof adversarial test corpus and NIST ACVP-Server HKDF / TLS 1.3 KDF "
            "corpus for full verified C99 conformance validation."
        ),
        "upstream_wycheproof": {
            "repo": WYCHEPROOF_REPO,
            "url": f"https://github.com/{WYCHEPROOF_REPO}",
            "commit_sha": WYCHEPROOF_COMMIT_SHA,
            "base_path": "testvectors_v1",
        },
        "upstream_acvp_server": {
            "repo": ACVP_REPO,
            "url": f"https://github.com/{ACVP_REPO}",
            "tag": ACVP_TAG,
            "commit_sha": ACVP_COMMIT_SHA,
            "base_path": "gen-val/json-files",
        },
        "wycheproof_suites": wp_entries,
        "acvp_hkdf_suites": acvp_entries,
    }
    manifest_path.write_bytes((json.dumps(manifest, indent=2) + "\n").encode("utf-8"))
    print(f"[manifest] wrote {manifest_path}")
    return manifest


def verify_or_fetch_from_manifest(
    cache_dir: pathlib.Path,
    manifest_path: pathlib.Path,
    verify_only: bool,
) -> None:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    wp_dir = cache_dir / "wycheproof"
    wp_dir.mkdir(parents=True, exist_ok=True)
    for suite in manifest["wycheproof_suites"]:
        dest = wp_dir / suite["filename"]
        if not dest.exists():
            if verify_only:
                raise FileNotFoundError(f"Missing cached Wycheproof file: {dest}")
            dest.write_bytes(http_get_bytes(suite["url"]))
        actual_size = dest.stat().st_size
        actual_sha = sha256_file(dest)
        if actual_size != suite["bytes"] or actual_sha != suite["sha256"]:
            raise RuntimeError(
                f"Integrity mismatch for wycheproof/{suite['filename']}: "
                f"expected ({suite['bytes']} B, {suite['sha256']}), got ({actual_size} B, {actual_sha})"
            )

    for suite in manifest["acvp_hkdf_suites"]:
        sid = suite["suite_id"]
        sdir = cache_dir / "acvp_hkdf" / sid
        sdir.mkdir(parents=True, exist_ok=True)
        for fname, fmeta in suite["files"].items():
            dest = sdir / fname
            if not dest.exists():
                if verify_only:
                    raise FileNotFoundError(f"Missing cached ACVP HKDF file: {dest}")
                dest.write_bytes(http_get_bytes(fmeta["url"]))
            actual_size = dest.stat().st_size
            actual_sha = sha256_file(dest)
            if actual_size != fmeta["bytes"] or actual_sha != fmeta["sha256"]:
                raise RuntimeError(
                    f"Integrity mismatch for acvp_hkdf/{sid}/{fname}: "
                    f"expected ({fmeta['bytes']} B, {fmeta['sha256']}), got ({actual_size} B, {actual_sha})"
                )

    print(
        f"[verify] OK: {len(manifest['wycheproof_suites'])} Wycheproof JSON files + "
        f"{sum(len(s['files']) for s in manifest['acvp_hkdf_suites'])} ACVP HKDF JSON files match {manifest_path.name}"
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Fetch and verify pinned Wycheproof + ACVP HKDF corpus.")
    parser.add_argument("--cache-dir", type=pathlib.Path, default=CACHE_DIR)
    parser.add_argument("--manifest", type=pathlib.Path, default=MANIFEST_PATH)
    parser.add_argument("--update-manifest", action="store_true")
    parser.add_argument("--verify-only", action="store_true")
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
