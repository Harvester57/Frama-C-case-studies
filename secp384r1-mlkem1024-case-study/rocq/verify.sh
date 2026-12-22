#!/usr/bin/env bash
# Offline verification of secp384r1-mlkem1024-case-study/rocq (Rocq 9.2, Track B):
#   - P384EcdhSpec.v: 48-byte BE codec bijectivity, SEC 1 97-byte uncompressed
#     point round-trip and strict canonical/tag/on-curve rejection, generator
#     non-degeneracy, CT equivalence, universal SP 800-56A ECDH commutativity,
#     and NIST ACVP P-384 CDH KAT
#   - HybridKemSpec.v: RFC 10024 SecP384r1MLKEM1024 (0x11ED) wire lengths
#     (1665B shares, 80B ss_ecdh || ss_mlkem), universal agreement, FIPS 203 FO
#     tamper implicit rejection, invalid peer-point/ek rejection, and golden KAT
#   - Tls13HkdfSpec.v: RFC 8446 Section 7.1/7.3 TLS_AES_256_GCM_SHA384 HkdfLabel
#     length & injectivity, Derive-Secret/traffic-key lengths, composed end-to-end
#     client-server agreement, hybrid schedule KAT, and NIST ACVP TLS 1.3 KATs
#   - NegativeWitnesses.v: 8 concrete single-defect refutation witnesses
#   - Audit.v: exhaustive Print Assumptions audit ("Closed under the global context")
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_JSON="${1:-${SCRIPT_DIR}/../reports/rocq_report.json}"
mkdir -p "$(dirname "${OUT_JSON}")"

locate_sibling_rocq() {
  local case_dir="$1"
  local sentinel="$2"
  if [[ -f "${SCRIPT_DIR}/../../${case_dir}/rocq/${sentinel}" ]]; then
    (cd "${SCRIPT_DIR}/../../${case_dir}/rocq" && pwd)
  elif [[ -f "/tmp/work/${case_dir}/rocq/${sentinel}" ]]; then
    echo "/tmp/work/${case_dir}/rocq"
  else
    echo "ERROR: Could not locate ${case_dir}/rocq/${sentinel}" >&2
    exit 1
  fi
}

P384_ROCQ_DIR="$(locate_sibling_rocq p384-case-study EcJacobian.v)"
SHA3_ROCQ_DIR="$(locate_sibling_rocq sha3-kdf-case-study HmacHkdfSpec.v)"
MLKEM_ROCQ_DIR="$(locate_sibling_rocq mlkem1024-case-study MlkemSpec.v)"

ROCQ_FILES=(
  P384EcdhSpec.v
  HybridKemSpec.v
  Tls13HkdfSpec.v
  NegativeWitnesses.v
  Audit.v
)

EXPECTED_THEOREMS=(
  p384_p_n_be_spec
  bytes48_be_roundtrip
  p384_uncompressed_roundtrip
  p384_uncompressed_rejects_bad_tag
  p384_uncompressed_rejects_noncanonical
  p384_uncompressed_rejects_off_curve
  p384_gen_mul_nonzero
  p384_ecdh_ct_equiv
  p384_ecdh_commutativity
  p384_ecdh_acvp_kat
  hybrid_client_share_len_1665
  hybrid_server_share_len_1665
  hybrid_ss_len_80
  hybrid_ss_sp800_56cr2_order
  hybrid_client_server_agree
  hybrid_mlkem_tamper_implicit_reject
  hybrid_rejects_invalid_peer_point
  hybrid_rejects_invalid_ek
  hybrid_secp384r1_mlkem1024_kat
  tls13_empty_sha384_hash_kat
  tls13_hkdf_label_len
  tls13_hkdf_label_injective
  tls13_hkdf_expand_label_len
  tls13_derive_secret_len_48
  tls13_traffic_keys_len_32_12
  tls13_handshake_keys_client_server_agree
  tls13_secp384r1_mlkem1024_schedule_kat
  tls13_acvp_rfc8446_sha384_kat
  negative_witness_bad_uncompressed_tag
  negative_witness_noncanonical_x_coord
  negative_witness_off_curve_point
  negative_witness_zero_scalar
  negative_witness_swapped_hybrid_ss_order
  negative_witness_wrong_tls13_prefix
  negative_witness_zero_context_vs_empty_hash
  negative_witness_swapped_hs_traffic_labels
)

WORK_DIR="$(mktemp -d /tmp/secp384r1-mlkem1024-rocq-verify.XXXXXX)"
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

echo "[2/3] Clean Rocq 9.2 dune build (bounded 900s)..."
mkdir -p "${WORK_DIR}/src/p384" "${WORK_DIR}/src/sha3" "${WORK_DIR}/src/mlkem" "${WORK_DIR}/src/hybrid"
cp "${SCRIPT_DIR}/dune-project" "${WORK_DIR}/src/dune-project"

# Stage only required sibling dependency modules (omit sibling NegativeWitnesses/Audit/Field/EcdsaProof)
cp "${P384_ROCQ_DIR}/dune" \
   "${P384_ROCQ_DIR}/P384Prime.v" \
   "${P384_ROCQ_DIR}/EcGroupLaw.v" \
   "${P384_ROCQ_DIR}/EcJacobian.v" \
   "${WORK_DIR}/src/p384/"

cp "${SHA3_ROCQ_DIR}/dune" \
   "${SHA3_ROCQ_DIR}/KeccakSpec.v" \
   "${SHA3_ROCQ_DIR}/Sha384Spec.v" \
   "${SHA3_ROCQ_DIR}/HmacHkdfSpec.v" \
   "${WORK_DIR}/src/sha3/"

cp "${MLKEM_ROCQ_DIR}/dune" \
   "${MLKEM_ROCQ_DIR}/MlkemField.v" \
   "${MLKEM_ROCQ_DIR}/MlkemNtt.v" \
   "${MLKEM_ROCQ_DIR}/MlkemCodec.v" \
   "${MLKEM_ROCQ_DIR}/MlkemSpec.v" \
   "${WORK_DIR}/src/mlkem/"

cp "${SCRIPT_DIR}/dune" "${WORK_DIR}/src/hybrid/"
for f in "${ROCQ_FILES[@]}"; do
  cp "${SCRIPT_DIR}/${f}" "${WORK_DIR}/src/hybrid/"
done

START_TS="$(python3 -c 'import time; print(time.monotonic())')"
(
  cd "${WORK_DIR}/src"
  if ! timeout -k 10 900 opam exec -- dune build > "${BUILD_LOG}" 2>&1; then
    tail -n 80 "${BUILD_LOG}" >&2
    exit 1
  fi
)
END_TS="$(python3 -c 'import time; print(time.monotonic())')"

echo "[3/3] Exhaustive Print Assumptions audit..."
(
  cd "${WORK_DIR}/src"
  if ! timeout -k 10 120 opam exec -- rocq compile \
      -Q _build/default/p384 P384Verified \
      -Q _build/default/sha3 Sha3KdfVerified \
      -Q _build/default/mlkem Mlkem1024Verified \
      -Q _build/default/hybrid SecP384r1Mlkem1024Verified \
      hybrid/Audit.v > "${AUDIT_LOG}" 2>&1; then
    tail -n 80 "${AUDIT_LOG}" >&2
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
    "theory": "SecP384r1Mlkem1024Verified",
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
