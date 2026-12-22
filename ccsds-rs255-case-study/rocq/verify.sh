#!/usr/bin/env bash
# Offline verification of ccsds-rs255-case-study/rocq (Rocq 9.2, Track B):
#   - GF(2^8) mod 0x187 field laws, primitive orders, Berlekamp dual-basis bijection & trace-orthogonality
#   - Palindromic RS(255,223) generator g(x), 32 roots, universal zero-syndrome & dual-basis encoder equivalence
#   - BCH minimum distance >= 33, bounded-distance uniqueness (<= 16), fail-closed decoder soundness,
#     universal single-error correction, and oracle-verified manifest KAT theorems (incl. Q=32 & I=5 80-byte burst)
#   - CRC-16-CCITT (0x29B1 + universal single-bit detection), Section 10 PRNG (Table 10-1, period 255, involution),
#     SPP header & TM Transfer Frame round-trips, and E2E 16-error CADU TX/RX recovery
#   - 10 concrete adversarial negative-witness refutation theorems
#   - Exhaustive Print Assumptions audit ("Closed under the global context")
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_JSON="${1:-${SCRIPT_DIR}/../reports/rocq_report.json}"
mkdir -p "$(dirname "${OUT_JSON}")"

ROCQ_FILES=(
  CcsdsGf256.v
  CcsdsRsPoly.v
  CcsdsRsDecode.v
  CcsdsFrameSpec.v
  NegativeWitnesses.v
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
  gf_inv_bound
  gf_inv_0
  gf_mul_inv_r
  gf_inv_eq_pow254
  gf_inv_involutive
  gf_alpha_order_255
  gf_beta_order_255
  gf_gamma_order_85
  dual_basis_trace_orthogonal
  conv_to_dual_eq_trace
  dual_to_conv_conv_to_dual_id
  conv_to_dual_dual_to_conv_id
  rs_gen_poly_palindromic
  rs_gen_poly_roots
  rs_encode_zero_syndromes
  rs_encode_conv_valid_codeword
  rs_dual_encode_equiv
  rs_min_distance_33
  rs_bounded_distance_unique
  rs_decode_zero_errors
  rs_decode_sound_le_16
  rs_decode_single_error
  kat_rs_conv_encode_ramp
  kat_rs_dual_encode_ramp
  kat_rs_decode_16_scattered
  kat_rs_decode_16_burst
  kat_rs_decode_dual_16_scattered
  kat_rs_decode_17_err_reject
  kat_rs_shortened_q32_dual_16err
  kat_rs_interleaved_i5_80byte_burst
  crc16_check_value_29b1
  crc16_detects_single_bit_error
  prng_table_10_1_first8
  prng_period_255
  derandomize_involutive
  spp_hdr_roundtrip
  tm_frame_roundtrip
  cadu_e2e_16_error_recovery
  negative_witness_wrong_gf_poly_0x11b
  negative_witness_wrong_dual_basis_col
  negative_witness_wrong_gen_poly_coeff
  negative_witness_wrong_forney_fcr
  negative_witness_17_errors_rejected
  negative_witness_wrong_crc16_init
  negative_witness_wrong_prng_tap
  negative_witness_nonzero_spp_version_rejected
  negative_witness_corrupted_asm_rejected
  negative_witness_corrupted_fecf_rejected
  negative_witness_nonzero_tm_version_cadu_rx_rejected
  negative_witness_bm_el_gt_16_rejected
)

WORK_DIR="$(mktemp -d /tmp/ccsds-rs255-rocq-verify.XXXXXX)"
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

echo "[2/3] Clean Rocq 9.2 dune build (bounded 300s)..."
mkdir -p "${WORK_DIR}/src"
cp "${SCRIPT_DIR}/dune-project" "${SCRIPT_DIR}/dune" "${WORK_DIR}/src/"
for f in "${ROCQ_FILES[@]}"; do
  cp "${SCRIPT_DIR}/${f}" "${WORK_DIR}/src/"
done

START_TS="$(python3 -c 'import time; print(time.monotonic())')"
(
  cd "${WORK_DIR}/src"
  timeout -k 10 300 opam exec -- dune build > "${BUILD_LOG}" 2>&1
) || {
  cat "${BUILD_LOG}" >&2
  exit 1
}
END_TS="$(python3 -c 'import time; print(time.monotonic())')"

echo "[3/3] Exhaustive Print Assumptions audit..."
(
  cd "${WORK_DIR}/src"
  timeout -k 10 60 opam exec -- rocq compile -Q _build/default CcsdsRs255Verified Audit.v > "${AUDIT_LOG}" 2>&1
) || {
  cat "${AUDIT_LOG}" >&2
  exit 1
}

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
    "theory": "CcsdsRs255Verified",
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
