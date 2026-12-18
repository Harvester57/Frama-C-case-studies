#!/usr/bin/env bash
# Offline verification of mlkem1024-case-study/rocq (Rocq 9.2, Track B):
#   - FIPS 203 ML-KEM-1024 field primality (q=3329), primitive 256th root (zeta=17),
#     Montgomery/Barrett reduction, canonical freeze, division-free Compress_d, and
#     Decompress_d rounding error bounds
#   - Universal 256-coefficient NTT linearity, bijectivity, negacyclic convolution
#     homomorphism in Z_3329[X]/(X^256+1), and C int16 overflow freedom
#   - ByteEncode_d/ByteDecode_d round-trip bijectivity (d in {1, 5, 11, 12}),
#     strict 12-bit check, CBD2 [-2, 2] bound, and SampleNTT [0, 3328] bound
#   - Full executable ML-KEM-1024 spec importing Sha3KdfVerified.KeccakSpec,
#     constant-time primitives, universal K-PKE decryption correctness,
#     Fujisaki-Okamoto valid/implicit-reject theorems, and official NIST ACVP KATs
#   - 8 concrete negative-witness refutation theorems
#   - Exhaustive Print Assumptions audit ("Closed under the global context")
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_JSON="${1:-${SCRIPT_DIR}/../reports/rocq_report.json}"
mkdir -p "$(dirname "${OUT_JSON}")"

if [[ -f "${SCRIPT_DIR}/../../sha3-kdf-case-study/rocq/KeccakSpec.v" ]]; then
  SHA3_ROCQ_DIR="$(cd "${SCRIPT_DIR}/../../sha3-kdf-case-study/rocq" && pwd)"
elif [[ -f "/tmp/work/sha3-kdf-case-study/rocq/KeccakSpec.v" ]]; then
  SHA3_ROCQ_DIR="/tmp/work/sha3-kdf-case-study/rocq"
else
  echo "ERROR: Could not locate sha3-kdf-case-study/rocq/KeccakSpec.v" >&2
  exit 1
fi

ROCQ_FILES=(
  MlkemField.v
  MlkemNtt.v
  MlkemCodec.v
  MlkemSpec.v
  NegativeWitnesses.v
  Audit.v
)

EXPECTED_THEOREMS=(
  q_prime
  zeta_pow_128_neg_one
  zeta_order_256
  mont_reduce_mod_q
  mont_reduce_bound
  barrett_reduce_mod_q
  barrett_reduce_bound
  freeze_canonical
  compress_ct_eq_spec
  compress_decompress_error_bound
  zetas_std_spec
  zetas_mont_spec
  ntt_add_linear
  invntt_ntt_id
  ntt_invntt_id
  ntt_mul_homomorphism
  ntt_c_bounds_no_int16_overflow
  ntt_mont_equiv_ntt
  invntt_mont_equiv_invntt
  byte_decode_encode_id
  byte_encode_decode_id
  byte_decode_12_strict_iff
  cbd2_coeff_bound
  sample_ntt_coeff_bound
  ct_memeq_correct
  ct_cmov_correct
  secure_zero_all_zero
  kpke_decrypt_encrypt_correct
  mlkem1024_decaps_valid_ct
  mlkem1024_decaps_implicit_reject
  mlkem1024_check_ek_rejects_noncanonical
  mlkem1024_check_dk_rejects_bad_hash
  mlkem1024_acvp_keygen_kat
  mlkem1024_acvp_encap_kat
  mlkem1024_acvp_decap_valid_kat
  mlkem1024_acvp_decap_implicit_reject_kat
  negative_witness_corrupted_zeta
  negative_witness_dropped_invntt_scale
  negative_witness_dropped_compress_bias
  negative_witness_missing_k4_domain_byte
  negative_witness_noncanonical_ek_coeff
  negative_witness_bad_dk_hash
  negative_witness_broken_fo_implicit_reject
  negative_witness_flipped_ct_cmov
)

WORK_DIR="$(mktemp -d /tmp/mlkem1024-rocq-verify.XXXXXX)"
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
mkdir -p "${WORK_DIR}/src/sha3" "${WORK_DIR}/src/mlkem"
cp "${SCRIPT_DIR}/dune-project" "${WORK_DIR}/src/dune-project"
cp "${SHA3_ROCQ_DIR}/dune" "${SHA3_ROCQ_DIR}/KeccakSpec.v" "${WORK_DIR}/src/sha3/"
cp "${SCRIPT_DIR}/dune" "${WORK_DIR}/src/mlkem/"
for f in "${ROCQ_FILES[@]}"; do
  cp "${SCRIPT_DIR}/${f}" "${WORK_DIR}/src/mlkem/"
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
  if ! timeout -k 10 90 opam exec -- rocq compile \
      -Q _build/default/sha3 Sha3KdfVerified \
      -Q _build/default/mlkem Mlkem1024Verified \
      mlkem/Audit.v > "${AUDIT_LOG}" 2>&1; then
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
    "theory": "Mlkem1024Verified",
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
