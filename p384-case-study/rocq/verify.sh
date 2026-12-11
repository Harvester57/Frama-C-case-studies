#!/usr/bin/env bash
# Offline verification of p384-case-study/rocq (Rocq 9.2, Track B):
#   - 6x64-bit limb arithmetic, CIOS Montgomery multiplication, Bezout witnesses, fe_div2
#   - Constructive Pocklington primality certificates for P384 and N384
#   - Constructive Fermat's Little Theorem, FP_Inv/FN_Inv, no 2-torsion, 16-step FP_ModSqrt
#   - Generic a = -3 short Weierstrass affine group law (closure, commutativity, associativity, homomorphism)
#   - Jacobian arithmetic (projectify, affinify, double, add, full_add, full_sub, 3k-NAF, Solinas twin-mult)
#   - Renes-Costello-Batina 2016 Algorithm 4 complete homogeneous addition and branchless EC_MultCT
#   - Generator order [N384]G = O, SEC 1 decompress_correct, universal ECDSA Sign-Verify soundness & KATs
#   - 6 concrete negative-witness theorems
#   - Exhaustive Print Assumptions audit ("Closed under the global context")
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_JSON="${1:-${SCRIPT_DIR}/../reports/rocq_report.json}"
mkdir -p "$(dirname "${OUT_JSON}")"

ROCQ_FILES=(
  P384Field.v
  P384Prime.v
  EcGroupLaw.v
  EcJacobian.v
  P384EcdsaProof.v
  P384NegativeWitnesses.v
  Audit.v
)

EXPECTED_THEOREMS=(
  r384_eq_pow
  p384_limbs_val_eq
  n384_limbs_val_eq
  p384_r2_limbs_val_eq
  n384_r2_limbs_val_eq
  p384_m0inv_spec
  n384_m0inv_spec
  p384_bezout_r2
  p384_bezout_rinv
  n384_bezout_r2
  n384_bezout_rinv
  limbs_add_carry_sound
  limbs_sub_borrow_sound
  mod_add_limbs_sound
  mod_sub_limbs_sound
  limbs_mul_add_sound
  cios_prod_fits_uint64
  cios_step_sound
  cios_mont_mul_generic_sound
  p384_cios_mont_mul_sound
  n384_cios_mont_mul_sound
  p384_fe_mul_mont_sound
  n384_sc_mul_mont_sound
  fe_div2_limbs_sound
  fermat_little_theorem
  p384_prime
  n384_prime
  fp_inv_correct
  fn_inv_correct
  p384_mod_4
  p384_non_singular
  p384_no_2_torsion
  G_on_curve_eq
  mp_mod_sqrt_chain_eq_pow
  mp_mod_sqrt_correct
  aff_add_on_curve
  aff_add_id_l
  aff_add_id_r
  aff_add_inv_l
  aff_add_inv_r
  aff_add_comm
  aff_add_assoc
  aff_mul_add
  aff_mul_hom
  aff_mul_mod_order
  ec_projectify_sound
  ec_affinify_sound
  ec_double_sound
  ec_add_sound
  ec_full_add_sound
  ec_full_sub_sound
  ec_mult_sound
  ec_twin_mult_sound
  ec_jac_to_hom_sound
  ec_hom_to_jac_sound
  ec_rcb_add_sound
  ec_mult_ct_sound
  G_on_curve
  G_order_n
  decompress_correct
  ecdsa_public_key_ct_equiv
  ecdsa_sign_ct_equiv
  ecdsa_sign_verify_sound
  ecdsa_sign_ct_verify_sound
  foundation_p384_pubkey
  foundation_p384_pubkey_ct
  foundation_p384_sign
  foundation_p384_sign_ct
  foundation_p384_verify
  negative_witness_skipped_rs_bounds
  negative_witness_wrong_b
  negative_witness_bad_ec_double_const
  negative_witness_broken_mod_sqrt_step
  negative_witness_off_by_one_ec_mult
  negative_witness_dropped_limb_carry
)

WORK_DIR="$(mktemp -d /tmp/p384-rocq-verify.XXXXXX)"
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
    # Verify Variable/Hypothesis only appear inside balanced Section ... End blocks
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
  if ! timeout -k 10 90 opam exec -- rocq compile -Q _build/default P384Verified Audit.v > "${AUDIT_LOG}" 2>&1; then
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

rocq_ver = subprocess.check_output(
    ["opam", "exec", "--", "rocq", "--version"], text=True
).splitlines()[0].strip()

report = {
    "track": "B",
    "tool": "rocq",
    "rocq_version": rocq_ver,
    "theory": "P384Verified",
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
