#!/usr/bin/env bash
# Offline verification of aes256-gcm-case-study/rocq (Rocq 9.2, Track B):
#   - GF(2^8) field laws (0x11b), 256-entry S-Box/InvSBox algebraic equivalence
#     + bijection, AES-256 7-entry Rcon, and MDS InvMixWord(MixWord(w)) = w
#   - 14-round AES-256 key expansion & universal invertibility over 2^384 pairs
#   - GF(2^128) polynomial commutative ring laws (t^128 + t^7 + t^2 + t + 1), universal
#     equivalence of branchless (hi, lo) C multiplication to polynomial mul,
#     GHASH block-append linearity, and inc32 upper-96-bit preservation/wraparound
#   - SP 800-38D AES-256-GCM & RFC 8446 TLS 1.3 (0x1302) universal theorems +
#     official NIST ACVP & Case Study #6 derived-key KATs
#   - 9 adversarial negative-witness refutation theorems
#   - Exhaustive Print Assumptions audit ("Closed under the global context")
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_JSON="${1:-${SCRIPT_DIR}/../reports/rocq_report.json}"
mkdir -p "$(dirname "${OUT_JSON}")"

ROCQ_FILES=(
  Gf256.v
  Aes256Spec.v
  Gf128Ghash.v
  Aes256GcmSpec.v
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
  gf_mul_inv_r
  gf_inv_involutive
  inv_mix_word_mix_word_id
  mix_word_inv_mix_word_id
  sbox_eq_alg
  inv_sbox_eq_alg
  inv_sbox_sbox_id
  sbox_inv_sbox_id
  aes256_rcon7_powers
  aes256_decrypt_encrypt_id
  aes256_encrypt_decrypt_id
  fips197_appendix_c3_encrypt
  fips197_appendix_c3_decrypt
  sp800_38a_f15_blk1_encrypt
  sp800_38a_f15_blk1_decrypt
  sp800_38a_f15_blk4_encrypt
  sp800_38a_f15_blk4_decrypt
  acvp_ecb256_tg9_tc635_encrypt
  gf128_add_comm
  gf128_add_assoc
  gf128_mul_0_l
  gf128_mul_0_r
  gf128_mul_one_l
  gf128_mul_one_r
  gf128_mul_comm
  gf128_mul_assoc
  gf128_mul_distrib_l
  gf128_mul_distrib_r
  gf128_mul_eq_poly_mul
  gf128_mul_ct_eq_mul
  gf128_mul_ct_eq_poly
  ghash_blocks_acc_app
  ghash_blocks_snoc
  inc32_preserves_upper96
  inc32_lower32_mod
  inc32_wraparound_exact
  gctr_with_rk_involutive
  gcm_open_seal_id
  gcm_open_rejects_forged_tag
  tls13_nonce_injective
  tls13_unprotect_protect_id
  tls13_unprotect_rejects_all_zero_inner
  tls13_protect_rejects_seq_exhausted
  tls13_unprotect_rejects_seq_exhausted
  kat_gcm_mcgrew_tc13_seal
  kat_gcm_mcgrew_tc14_seal
  kat_gcm_acvp_cavs256_ex5_seal
  kat_gcm_acvp_cavs256_ex5_open
  kat_gcm_mcgrew_tc17_iv64_seal
  kat_gcm_inc32_wraparound_j0
  kat_gcm_inc32_wraparound_seal
  kat_tls13_client_app_seq0_protect
  kat_tls13_client_app_seq0_unprotect
  kat_tls13_client_app_seq1_protect
  kat_tls13_client_app_seq1_unprotect
  kat_tls13_server_app_seq2_protect
  kat_tls13_server_app_seq2_unprotect
  negative_witness_dropped_subword_mod8_4
  negative_witness_corrupted_gf128_R
  negative_witness_inc32_carry_into_iv
  negative_witness_ghash_byte_length_vs_bit_length
  negative_witness_1bit_tag_forgery
  negative_witness_1bit_aad_forgery
  negative_witness_tls13_wrong_nonce_offset
  negative_witness_tls13_all_zero_inner_plaintext
  negative_witness_tls13_seq_exhausted
)

WORK_DIR="$(mktemp -d /tmp/aes256-gcm-rocq-verify.XXXXXX)"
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

echo "[2/3] Clean Rocq 9.2 dune build (bounded 240s)..."
mkdir -p "${WORK_DIR}/src"
cp "${SCRIPT_DIR}/dune-project" "${SCRIPT_DIR}/dune" "${WORK_DIR}/src/"
for f in "${ROCQ_FILES[@]}"; do
  cp "${SCRIPT_DIR}/${f}" "${WORK_DIR}/src/"
done

START_TS="$(python3 -c 'import time; print(time.monotonic())')"
(
  cd "${WORK_DIR}/src"
  timeout -k 10 240 opam exec -- dune build -j 1 > "${BUILD_LOG}" 2>&1
) || {
  echo "dune build failed; log output:"
  cat "${BUILD_LOG}"
  exit 1
}
END_TS="$(python3 -c 'import time; print(time.monotonic())')"

echo "[3/3] Exhaustive Print Assumptions audit..."
(
  cd "${WORK_DIR}/src"
  timeout -k 10 60 opam exec -- rocq compile -Q _build/default Aes256GcmVerified Audit.v > "${AUDIT_LOG}" 2>&1
) || {
  echo "Audit.v compile failed; log output:"
  cat "${AUDIT_LOG}"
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
    "theory": "Aes256GcmVerified",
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
