#!/usr/bin/env bash
# Offline verification of aes128-case-study/rocq (Rocq 9.2, Track B):
#   - GF(2^8) field laws (0x11b) and AES MDS InvMixWord(MixWord(w)) = w
#   - Exhaustive 256-entry S-Box and InvSBox algebraic equivalence + bijection
#   - End-to-end AES-128 invertibility over all 2^256 (block, key) pairs
#   - FIPS-197 Appendix B, Appendix C.1, and Foundation AES128Example theorems
#   - Concrete negative-witness theorems
#   - Exhaustive Print Assumptions audit ("Closed under the global context")
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_JSON="${1:-${SCRIPT_DIR}/../reports/rocq_report.json}"
mkdir -p "$(dirname "${OUT_JSON}")"

ROCQ_FILES=(
  Gf256.v
  AesSboxProof.v
  Aes128Spec.v
  AesNegativeWitnesses.v
  Audit.v
)

EXPECTED_THEOREMS=(
  gf_add_comm
  gf_add_assoc
  gf_add_cancel
  gf_mul_comm
  gf_mul_assoc
  gf_mul_distrib_l
  gf_mul_distrib_r
  gf_mul_inv_r
  gf_inv_involutive
  gf_mul2_eq
  gf_mul3_eq
  gf_mul9_eq
  gf_mul11_eq
  gf_mul13_eq
  gf_mul14_eq
  inv_mix_word_mix_word_id
  mix_word_inv_mix_word_id
  sbox_table_eq_alg
  inv_sbox_table_eq_alg
  inv_sbox_sbox_id
  sbox_inv_sbox_id
  aes128_decrypt_encrypt_id
  aes128_encrypt_decrypt_id
  fips197_appendix_b_encrypt
  fips197_appendix_b_decrypt
  fips197_appendix_c1_encrypt
  fips197_appendix_c1_decrypt
  foundation_aes128_example_b1_encrypt
  foundation_aes128_example_b1_decrypt
  negative_witness_bad_rcon
  negative_witness_bad_shift_rows
  negative_witness_bad_xtime
  negative_witness_bad_sbox_alg
  negative_witness_bad_sbox_bijection
)

WORK_DIR="$(mktemp -d /tmp/aes128-rocq-verify.XXXXXX)"
BUILD_LOG="${WORK_DIR}/dune_build.log"
AUDIT_LOG="${WORK_DIR}/audit.log"
trap 'rm -rf "${WORK_DIR}"' EXIT

echo "[1/3] Rocq source hygiene audit..."
python3 - "${SCRIPT_DIR}" "${ROCQ_FILES[@]}" <<'PY'
import pathlib, re, sys

root = pathlib.Path(sys.argv[1])
files = sys.argv[2:]

for cache_ext in (".lia.cache", ".nia.cache", ".nra.cache"):
    found = list(root.rglob(f"*{cache_ext}"))
    if found:
        raise SystemExit(f"Forbidden solver cache file(s) found: {found}")

def strip_comments(src: str) -> str:
    out = []
    i, depth, n = 0, 0, len(src)
    while i < n:
        if i + 1 < n and src[i] == "(" and src[i + 1] == "*":
            depth += 1
            i += 2
        elif i + 1 < n and src[i] == "*" and src[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)

forbidden = re.compile(r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures|Variable|Variables|Hypothesis|Hypotheses)\b")
for fname in files:
    p = root / fname
    raw = p.read_bytes()
    if b"\r\n" in raw:
        raise SystemExit(f"CRLF line endings found in {fname}")
    text = raw.decode("utf-8")
    stripped = strip_comments(text)
    m = forbidden.search(stripped)
    if m:
        raise SystemExit(f"Forbidden proof hole or axiom '{m.group(1)}' in {fname}")
print(f"Source hygiene OK across {len(files)} Rocq files.")
PY

echo "[2/3] Clean Rocq 9.2 dune build (bounded 180s)..."
mkdir -p "${WORK_DIR}/src"
cp "${SCRIPT_DIR}/dune-project" "${SCRIPT_DIR}/dune" "${WORK_DIR}/src/"
for f in "${ROCQ_FILES[@]}"; do
  cp "${SCRIPT_DIR}/${f}" "${WORK_DIR}/src/"
done

START_TS="$(python3 -c 'import time; print(time.monotonic())')"
(
  cd "${WORK_DIR}/src"
  timeout -k 10 180 opam exec -- dune build > "${BUILD_LOG}" 2>&1
)
END_TS="$(python3 -c 'import time; print(time.monotonic())')"

echo "[3/3] Exhaustive Print Assumptions audit..."
(
  cd "${WORK_DIR}/src"
  timeout -k 10 60 opam exec -- rocq compile -Q _build/default Aes128Verified Audit.v > "${AUDIT_LOG}" 2>&1
)

python3 - "${OUT_JSON}" "${AUDIT_LOG}" "${START_TS}" "${END_TS}" "${EXPECTED_THEOREMS[@]}" <<'PY'
import json, pathlib, subprocess, sys

out_json = pathlib.Path(sys.argv[1])
audit_log = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
elapsed_s = round(float(sys.argv[4]) - float(sys.argv[3]), 3)
theorems = sys.argv[5:]

closed_lines = [ln.strip() for ln in audit_log.splitlines() if ln.strip() == "Closed under the global context"]
axioms_lines = [ln.strip() for ln in audit_log.splitlines() if "Axioms:" in ln]

if axioms_lines:
    raise SystemExit(f"Unexpected axioms detected in Print Assumptions:\n{audit_log}")
if len(closed_lines) != len(theorems):
    raise SystemExit(
        f"Expected {len(theorems)} 'Closed under the global context' verdicts, "
        f"found {len(closed_lines)}.\nOutput:\n{audit_log}"
    )

rocq_ver = subprocess.check_output(
    ["opam", "exec", "--", "rocq", "--version"], text=True
).splitlines()[0].strip()

report = {
    "track": "B",
    "tool": "rocq",
    "rocq_version": rocq_ver,
    "theory": "Aes128Verified",
    "status": "passed",
    "admitted_count": 0,
    "custom_axiom_count": 0,
    "all_closed_under_global_context": True,
    "theorems_audited": len(theorems),
    "theorems": theorems,
    "build_seconds": elapsed_s,
}
out_json.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
print(f"Rocq audit PASSED: {len(theorems)}/{len(theorems)} theorems Closed under the global context ({elapsed_s}s).")
PY
