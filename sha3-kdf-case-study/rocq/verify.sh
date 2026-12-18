#!/usr/bin/env bash
# Offline verification of sha3-kdf-case-study/rocq (Rocq 9.2, Track B):
#   - FIPS 202 Keccak-f[1600] bit/lane isomorphism, step & permutation bijectivity,
#     pad10*1 injectivity, SHA-3/SHAKE domain separation, output lengths, and NIST KATs
#   - FIPS 180-4 SHA-384 padding, determinism, 48-byte output length, and NIST KATs
#   - FIPS 198-1 HMAC-SHA-384, branchless ct_memeq, secure_zero, RFC 5869 HKDF-SHA-384,
#     and RFC 4231 / RFC 5869 KATs
#   - 8 concrete negative-witness refutation theorems
#   - Exhaustive Print Assumptions audit ("Closed under the global context")
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_JSON="${1:-${SCRIPT_DIR}/../reports/rocq_report.json}"
mkdir -p "$(dirname "${OUT_JSON}")"

ROCQ_FILES=(
  KeccakSpec.v
  Sha384Spec.v
  HmacHkdfSpec.v
  NegativeWitnesses.v
  Audit.v
)

EXPECTED_THEOREMS=(
  lane_of_bits_inv
  bits_of_lane_inv
  keccak_theta_bijective
  keccak_rho_bijective
  keccak_pi_bijective
  keccak_chi_bijective
  keccak_iota_bijective
  keccak_round_bijective
  keccak_f1600_bijective
  pad10star1_injective
  sha3_shake_domain_disjoint
  sha3_256_len_32
  sha3_384_len_48
  sha3_512_len_64
  shake128_len
  shake256_len
  sha3_256_empty_kat
  sha3_256_abc_kat
  sha3_384_abc_kat
  sha3_512_abc_kat
  shake128_abc_kat
  shake256_abc_kat
  sha384_pad_length_multiple_128
  sha384_pad_injective
  sha384_output_len_48
  sha384_deterministic
  sha384_empty_kat
  sha384_abc_kat
  sha384_multiblock_kat
  hmac_key_norm_len_128
  hmac_ipad_neq_opad
  hmac_output_len_48
  ct_memeq_binary
  ct_memeq_correct
  secure_zero_len
  secure_zero_all_zero
  hkdf_extract_len_48
  hkdf_expand_len_exact
  hkdf_expand_rejects_overflow
  hmac_sha384_rfc4231_tc1_kat
  hmac_sha384_rfc4231_tc2_kat
  hmac_sha384_rfc4231_tc6_long_key_kat
  hkdf_sha384_tc1_kat
  hkdf_sha384_tc2_multiblock_kat
  hkdf_sha384_tc3_empty_salt_info_kat
  negative_witness_keccak_bad_rc
  negative_witness_keccak_bad_rho
  negative_witness_sha3_shake_domain_swap
  negative_witness_keccak_dropped_pad_end
  negative_witness_sha384_bad_k
  negative_witness_hmac_ipad_eq_opad
  negative_witness_hkdf_counter_zero
  negative_witness_broken_ct_memeq
)

WORK_DIR="$(mktemp -d /tmp/sha3-kdf-rocq-verify.XXXXXX)"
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

always_forbidden = re.compile(r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures)\b")
sec_stmt = re.compile(r"\b(Section|End|Variable|Variables|Hypothesis|Hypotheses)\b")

for fname in files:
    p = root / fname
    raw = p.read_bytes()
    if b"\r\n" in raw:
        raise SystemExit(f"CRLF line endings found in {fname}")
    text = raw.decode("utf-8")
    stripped = strip_comments(text)
    m = always_forbidden.search(stripped)
    if m:
        raise SystemExit(f"Forbidden proof hole or axiom '{m.group(1)}' in {fname}")
    sec_depth = 0
    for tok in sec_stmt.finditer(stripped):
        w = tok.group(1)
        if w == "Section":
            sec_depth += 1
        elif w == "End":
            sec_depth -= 1
            if sec_depth < 0:
                raise SystemExit(f"Unmatched End in {fname}")
        else:
            if sec_depth <= 0:
                raise SystemExit(f"Top-level axiom-like '{w}' outside Section in {fname}")
    if sec_depth != 0:
        raise SystemExit(f"Unclosed Section in {fname}")
print(f"Source hygiene OK across {len(files)} Rocq files.")
PY

echo "[2/3] Clean Rocq 9.2 dune build (bounded 540s)..."
mkdir -p "${WORK_DIR}/src"
cp "${SCRIPT_DIR}/dune-project" "${SCRIPT_DIR}/dune" "${WORK_DIR}/src/"
for f in "${ROCQ_FILES[@]}"; do
  cp "${SCRIPT_DIR}/${f}" "${WORK_DIR}/src/"
done

START_TS="$(python3 -c 'import time; print(time.monotonic())')"
(
  cd "${WORK_DIR}/src"
  if ! timeout -k 10 540 opam exec -- dune build > "${BUILD_LOG}" 2>&1; then
    tail -n 60 "${BUILD_LOG}" >&2
    exit 1
  fi
)
END_TS="$(python3 -c 'import time; print(time.monotonic())')"

echo "[3/3] Exhaustive Print Assumptions audit..."
(
  cd "${WORK_DIR}/src"
  if ! timeout -k 10 90 opam exec -- rocq compile -Q _build/default Sha3KdfVerified Audit.v > "${AUDIT_LOG}" 2>&1; then
    tail -n 60 "${AUDIT_LOG}" >&2
    exit 1
  fi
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

neg_witnesses = [t for t in theorems if t.startswith("negative_witness_")]
if len(neg_witnesses) < 8:
    raise SystemExit(f"Expected >= 8 negative witnesses, found {len(neg_witnesses)}")

rocq_ver = subprocess.check_output(
    ["opam", "exec", "--", "rocq", "--version"], text=True
).splitlines()[0].strip()

report = {
    "track": "B",
    "tool": "rocq",
    "rocq_version": rocq_ver,
    "theory": "Sha3KdfVerified",
    "status": "passed",
    "admitted_count": 0,
    "custom_axiom_count": 0,
    "all_closed_under_global_context": True,
    "theorems_audited": len(theorems),
    "negative_witness_count": len(neg_witnesses),
    "theorems": theorems,
    "build_seconds": elapsed_s,
}
out_json.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
print(
    f"Rocq audit PASSED: {len(theorems)}/{len(theorems)} theorems "
    f"({len(neg_witnesses)} negative witnesses) Closed under the global context ({elapsed_s}s)."
)
PY
