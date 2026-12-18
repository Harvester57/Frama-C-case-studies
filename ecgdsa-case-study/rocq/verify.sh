#!/usr/bin/env bash
# Offline verification of ecgdsa-case-study/rocq (Rocq 9.2, Track B, dual-curve BP256 + BP384):
#   - 8x32-bit (BP256) and 12x32-bit (BP384) limb arithmetic, CIOS Montgomery multiplication, Bezout witnesses, fe_div2, OS2I/I2OS
#   - Constructive pure-Pocklington primality certificates for BP256_P and BP256_N, and ECPP + Pocklington for BP384_P and BP384_N
#   - Constructive Fermat's Little Theorem, FP_Inv/FN_Inv, no 2-torsion, FP_ModSqrt (254-bit and 382-bit)
#   - Generic arbitrary-a short Weierstrass affine group law (closure, commutativity, associativity, homomorphism)
#   - Arbitrary-a Jacobian arithmetic, 257/385-step 3k-NAF, 257/385-step Solinas twin-mult
#   - Renes-Costello-Batina 2016 Algorithm 1 complete homogeneous addition and 256/384-step branchless EC_MultCT
#   - Generator order [BP256_N]G = O and [BP384_N]G384 = O, compressed/uncompressed/plain-sig codecs, BSI TR-03111 ECGDSA soundness & KAT1-3
#   - 16 concrete negative-witness theorems (8 BP256 + 8 BP384)
#   - Exhaustive Print Assumptions audit ("Closed under the global context")
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_JSON="${1:-${SCRIPT_DIR}/../reports/rocq_report.json}"
mkdir -p "$(dirname "${OUT_JSON}")"

ROCQ_FILES=(
  BP256Field.v
  BP256Prime.v
  EcGroupLaw.v
  EcJacobian.v
  BP256EcgdsaProof.v
  BP256NegativeWitnesses.v
  BP384Field.v
  BP384Prime.v
  BP384EcgdsaProof.v
  BP384NegativeWitnesses.v
  Audit.v
)

EXPECTED_THEOREMS=(
  r256_eq_pow
  bp256_limbs_val_eq
  n256_limbs_val_eq
  bp256_r2_limbs_val_eq
  n256_r2_limbs_val_eq
  bp256_m0inv_spec
  n256_m0inv_spec
  bp256_bezout_r2
  bp256_bezout_rinv
  n256_bezout_r2
  n256_bezout_rinv
  limbs_add_carry_sound
  limbs_sub_borrow_sound
  mod_add_limbs_sound
  mod_sub_limbs_sound
  limbs_mul_add_sound
  cios_prod_fits_uint64
  cios_step_sound
  cios_mont_mul_generic_sound
  bp256_cios_mont_mul_sound
  n256_cios_mont_mul_sound
  bp256_mont_mul_correct
  n256_mont_mul_correct
  fe_div2_limbs_sound
  os2i_bounds
  os2i_i2os_roundtrip
  i2os_os2i_roundtrip
  fermat_little_theorem
  fermat_pow_p
  finv_spec
  finv_bounds
  pocklington_1
  pocklington_2
  bp256_p_prime
  bp256_n_prime
  fp_inv_correct
  fn_inv_correct
  bp256_p_mod_4
  bp256_b3_eq
  bp256_non_singular
  G_on_curve_eq
  G_on_curve_bounds_eq
  bp256_no_2_torsion
  fp_mod_sqrt_eq_pow
  fp_mod_sqrt_bounds
  mp_mod_sqrt_correct
  aff_add_on_curve
  aff_add_id_l
  aff_add_id_r
  aff_add_inv_l
  aff_add_inv_r
  aff_add_comm
  aff_add_assoc
  aff_mul_add
  aff_mul_mul
  aff_mul_hom
  aff_mul_mod_order
  ec_mul_add
  ec_mul_mul
  ec_mul_mod_order
  ec_projectify_sound
  ec_affinify_sound
  ec_jdouble_sound
  ec_jadd_sound
  ec_jadd_full_sound
  ec_jsub_full_sound
  ec_mult_naf_sound
  ec_twin_mult_sound
  ec_jac_to_hom_sound
  ec_hom_to_jac_sound
  ec_rcb_add_sound
  ec_mult_ct_sound
  G_on_curve
  G_proj_on_curve
  G_order_n
  decompress_correct
  uncompressed_roundtrip_correct
  plain_sig_roundtrip_correct
  ecgdsa_public_key_ct_equiv
  ecgdsa_sign_ct_equiv
  ecgdsa_sign_verify_sound
  ecgdsa_sign_ct_verify_sound
  kat1_bp256_pubkey
  kat1_bp256_pubkey_ct
  kat1_bp256_sign
  kat1_bp256_sign_ct
  kat1_bp256_verify
  kat2_bp256_pubkey
  kat2_bp256_sign
  kat2_bp256_verify
  kat3_bp256_pubkey
  kat3_bp256_sign
  kat3_bp256_verify
  negative_witness_r_zero_rejected
  negative_witness_s_zero_rejected
  negative_witness_r_ge_n_rejected
  negative_witness_s_ge_n_rejected
  negative_witness_d_zero_keygen_rejected
  negative_witness_wrong_a_minus3
  negative_witness_swapped_sign_plus_e
  negative_witness_tampered_sig_rejected
  r384_eq_pow
  bp384_limbs_val_eq
  n384_limbs_val_eq
  bp384_r2_limbs_val_eq
  n384_r2_limbs_val_eq
  bp384_m0inv_spec
  n384_m0inv_spec
  bp384_bezout_r2
  bp384_bezout_rinv
  n384_bezout_r2
  n384_bezout_rinv
  mod_add_limbs_384_sound
  mod_sub_limbs_384_sound
  cios_step_384_sound
  cios_mont_mul_384_generic_sound
  bp384_cios_mont_mul_sound
  n384_cios_mont_mul_sound
  bp384_mont_mul_correct
  n384_mont_mul_correct
  fe384_div2_limbs_sound
  os2i_384_bounds
  os2i_i2os_384_roundtrip
  i2os_os2i_384_roundtrip
  ecpp_prime
  bp384_p_prime
  bp384_n_prime
  fp384_inv_correct
  fn384_inv_correct
  bp384_p_mod_4
  bp384_b3_eq
  bp384_non_singular
  G384_on_curve_eq
  G384_on_curve_bounds_eq
  bp384_no_2_torsion
  fp384_mod_sqrt_eq_pow
  fp384_mod_sqrt_bounds
  mp_mod_sqrt_384_correct
  ec_mult_naf_384_sound
  ec_twin_mult_384_sound
  ec_mult_ct_384_sound
  G384_on_curve
  G384_proj_on_curve
  G384_order_n
  decompress384_correct
  uncompressed384_roundtrip_correct
  plain_sig384_roundtrip_correct
  ecgdsa384_public_key_ct_equiv
  ecgdsa384_sign_ct_equiv
  ecgdsa384_sign_verify_sound
  ecgdsa384_sign_ct_verify_sound
  kat1_bp384_pubkey
  kat1_bp384_pubkey_ct
  kat1_bp384_sign
  kat1_bp384_sign_ct
  kat1_bp384_verify
  kat2_bp384_pubkey
  kat2_bp384_sign
  kat2_bp384_verify
  kat3_bp384_pubkey
  kat3_bp384_sign
  kat3_bp384_verify
  negative_witness_bp384_r_zero_rejected
  negative_witness_bp384_s_zero_rejected
  negative_witness_bp384_r_ge_n_rejected
  negative_witness_bp384_s_ge_n_rejected
  negative_witness_bp384_d_zero_keygen_rejected
  negative_witness_bp384_wrong_a_minus3
  negative_witness_bp384_swapped_sign_plus_e
  negative_witness_bp384_tampered_sig_rejected
)

WORK_DIR="$(mktemp -d /tmp/bp256-rocq-verify.XXXXXX)"
BUILD_LOG="${WORK_DIR}/dune_build.log"
AUDIT_LOG="${WORK_DIR}/audit.log"
COUNTS_JSON="${WORK_DIR}/counts.json"
trap 'rm -rf "${WORK_DIR}"' EXIT

echo "[1/3] Rocq source hygiene audit..."
python3 - "${SCRIPT_DIR}" "${COUNTS_JSON}" "${ROCQ_FILES[@]}" <<'PY'
import json, pathlib, re, sys

root = pathlib.Path(sys.argv[1])
counts_out = pathlib.Path(sys.argv[2])
files = sys.argv[3:]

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
thm_re = re.compile(r"(?m)^\s*Theorem\s+([A-Za-z0-9_']+)")
lem_re = re.compile(r"(?m)^\s*Lemma\s+([A-Za-z0-9_']+)")

total_theorems = 0
total_lemmas = 0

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
    total_theorems += len(thm_re.findall(stripped))
    total_lemmas += len(lem_re.findall(stripped))

counts_out.write_text(json.dumps({"source_theorems": total_theorems, "source_lemmas": total_lemmas}), encoding="utf-8")
print(f"Source hygiene OK across {len(files)} Rocq files ({total_theorems} Theorems, {total_lemmas} Lemmas).")
PY

echo "[2/3] Clean Rocq 9.2 dune build (bounded 1200s)..."
mkdir -p "${WORK_DIR}/src"
cp "${SCRIPT_DIR}/dune-project" "${SCRIPT_DIR}/dune" "${WORK_DIR}/src/"
for f in "${ROCQ_FILES[@]}"; do
  cp "${SCRIPT_DIR}/${f}" "${WORK_DIR}/src/"
done

START_TS="$(python3 -c 'import time; print(time.monotonic())')"
(
  cd "${WORK_DIR}/src"
  if ! timeout -k 10 1200 opam exec -- dune build > "${BUILD_LOG}" 2>&1; then
    tail -n 60 "${BUILD_LOG}" >&2
    exit 1
  fi
)
END_TS="$(python3 -c 'import time; print(time.monotonic())')"

echo "[3/3] Exhaustive Print Assumptions audit..."
(
  cd "${WORK_DIR}/src"
  if ! timeout -k 10 120 opam exec -- rocq compile -Q _build/default BP256Verified Audit.v > "${AUDIT_LOG}" 2>&1; then
    tail -n 60 "${AUDIT_LOG}" >&2
    exit 1
  fi
)

python3 - "${OUT_JSON}" "${AUDIT_LOG}" "${COUNTS_JSON}" "${START_TS}" "${END_TS}" "${EXPECTED_THEOREMS[@]}" <<'PY'
import json, pathlib, subprocess, sys

out_json = pathlib.Path(sys.argv[1])
audit_log = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
counts = json.loads(pathlib.Path(sys.argv[3]).read_text(encoding="utf-8"))
elapsed_s = round(float(sys.argv[5]) - float(sys.argv[4]), 3)
theorems = sys.argv[6:]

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
    "theory": "BP256Verified",
    "status": "passed",
    "admitted": 0,
    "admitted_count": 0,
    "axioms": 0,
    "custom_axiom_count": 0,
    "closed_under_global_context": True,
    "all_closed_under_global_context": True,
    "source_theorems": counts["source_theorems"],
    "lemmas": counts["source_lemmas"],
    "theorems_audited": len(theorems),
    "theorems": theorems,
    "build_seconds": elapsed_s,
}
out_json.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
print(f"Rocq audit PASSED: {len(theorems)}/{len(theorems)} theorems Closed under the global context ({elapsed_s}s).")
PY
