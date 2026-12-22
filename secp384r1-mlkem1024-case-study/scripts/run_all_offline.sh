#!/usr/bin/env bash
# Master offline certification runner for secp384r1-mlkem1024-case-study inside
# framac-certc:local (--network=none).
# Executes all 6 verification pillars end-to-end and emits:
#   - reports/spec_sync_report.json
#   - reports/rocq_report.json
#   - reports/wp_replay_report.json
#   - reports/mutants_report.json
#   - reports/compcert_cert_report.json + reports/certs/*.cert.{json,html}
#   - reports/secp384r1_mlkem1024_case_study_report.json
#   - reports/SHA256SUMS.json
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CASE_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
REPORTS_DIR="${CASE_DIR}/reports"
mkdir -p "${REPORTS_DIR}"

START_TS="$(python3 -c 'import time; print(time.monotonic())')"

echo "=== [1/6] Multi-Source Provenance + 4-Way Spec Sync + Python RFC 10024 / RFC 8446 Evaluator ==="
python3 "${SCRIPT_DIR}/check_spec_sync.py" --out "${REPORTS_DIR}/spec_sync_report.json"

echo "=== [2/6] Rocq 9.2 P-384 ECDH, RFC 10024 Hybrid KEM, TLS 1.3 HKDF-SHA-384 & Negative-Witness Proofs ==="
bash "${CASE_DIR}/rocq/verify.sh" "${REPORTS_DIR}/rocq_report.json"

echo "=== [3/6] Verified Frama-C 35.0 WP + RTE Replay (3 Core C TUs, 12 Canonical .mlw) ==="
bash "${SCRIPT_DIR}/run_wp_replay.sh" "${REPORTS_DIR}/wp_replay_report.json"

echo "=== [4/6] Adversarial 8-Mutant Fail-Closed Rejection Suite ==="
python3 "${SCRIPT_DIR}/run_mutants.py" --out "${REPORTS_DIR}/mutants_report.json"

echo "=== [5/6] CompCert 3.18 3-Arch Certification & fc-certc Assurance Certificates ==="
python3 "${SCRIPT_DIR}/run_compcert_cert.py" --out "${REPORTS_DIR}/compcert_cert_report.json"

echo "=== [6/6] Aggregating Master Report & Pinning SHA256SUMS.json ==="
END_TS="$(python3 -c 'import time; print(time.monotonic())')"

python3 - "${REPORTS_DIR}" "${START_TS}" "${END_TS}" <<'PY'
import datetime as dt
import json
import pathlib
import sys

reports_dir = pathlib.Path(sys.argv[1])
elapsed_s = round(float(sys.argv[3]) - float(sys.argv[2]), 3)

spec_sync = json.loads((reports_dir / "spec_sync_report.json").read_text(encoding="utf-8"))
rocq = json.loads((reports_dir / "rocq_report.json").read_text(encoding="utf-8"))
wp = json.loads((reports_dir / "wp_replay_report.json").read_text(encoding="utf-8"))
mutants = json.loads((reports_dir / "mutants_report.json").read_text(encoding="utf-8"))
compcert = json.loads((reports_dir / "compcert_cert_report.json").read_text(encoding="utf-8"))

all_passed = all(
    r.get("status") == "passed"
    for r in (spec_sync, rocq, wp, mutants, compcert)
)

ref_prov = (
    spec_sync.get("provenance_manifest")
    or spec_sync.get("reference_provenance")
    or spec_sync.get("acvp_manifest")
    or {}
)

master = {
    "schema_version": "1.0",
    "case_study": "secp384r1-mlkem1024-case-study",
    "timestamp_utc": dt.datetime.now(dt.UTC).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "status": "passed" if all_passed else "failed",
    "total_elapsed_seconds": elapsed_s,
    "reference_provenance": ref_prov,
    "pillars": {
        "spec_sync": spec_sync,
        "rocq": rocq,
        "wp_replay": wp,
        "mutants": mutants,
        "compcert_cert": compcert,
    },
}
out_path = reports_dir / "secp384r1_mlkem1024_case_study_report.json"
out_path.write_bytes((json.dumps(master, indent=2) + "\n").encode("utf-8"))
print(f"[master] Wrote {out_path.name}: status={master['status']} ({elapsed_s}s).")
if not all_passed:
    raise SystemExit(1)
PY

python3 "${SCRIPT_DIR}/check_spec_sync.py" --write-sums
python3 "${SCRIPT_DIR}/check_spec_sync.py" --verify-sums
echo "=== ALL 6 PILLARS PASSED ==="
