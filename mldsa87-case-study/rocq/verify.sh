#!/usr/bin/env bash
# Offline verification of mldsa87-case-study/rocq (Rocq 9.2, Track B):
#   - Locked ML-DSA-87 parameters, field primality (q=8380417), primitive 512th root
#     (zeta=1753), Montgomery/reduce32 reduction, canonical freeze, Power2Round,
#     division-free Decompose (including corner case r >= q - gamma2), universal
#     MakeHint/UseHint, and HighBits stability
#   - Universal 256-coefficient NTT linearity, bijectivity, negacyclic convolution
#     homomorphism in Z_8380417[X]/(X^256+1), C int32 overflow freedom, and
#     Montgomery NTT/InvNTT/MultiplyNTT equivalence
#   - Round-trip bijectivity for all 6 codecs (t1, t0, eta2 + strict, w1, z20,
#     hint + strict ordering/padding), plus fail-closed RejNTTPoly, RejBoundedPoly,
#     ExpandMask, and SampleInBall exact weight tau=60 invariants
#   - Full executable ML-DSA-87 spec importing Sha3KdfVerified.KeccakSpec,
#     lazy 128-block streaming XOFs, sk_decode_encode_id, end-to-end KeyGen->Sign->Verify
#     soundness, rejection theorems, and 6 official NIST ACVP KATs
#   - 10 concrete negative-witness refutation theorems
#   - Exhaustive Print Assumptions audit with 1-to-1 AST/manifest reconciliation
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
  MldsaField.v
  MldsaNtt.v
  MldsaCodec.v
  MldsaSpec.v
  NegativeWitnesses.v
  Audit.v
)

EXPECTED_THEOREMS=(
  mldsa87_params_spec
  q_prime
  zeta_pow_256_neg_one
  zeta_order_512
  mont_reduce_mod_q
  mont_reduce_bound
  reduce32_mod_q
  reduce32_bound
  freeze_canonical
  power2round_ct_eq_spec
  power2round_reconstruct
  decompose_ct_eq_spec
  decompose_reconstruct
  make_hint_use_hint_correct
  highbits_add_small_eq
  zetas_std_spec
  zetas_mont_spec
  ntt_add_linear
  invntt_ntt_id
  ntt_invntt_id
  ntt_mul_homomorphism
  ntt_c_bounds_no_int32_overflow
  ntt_mont_equiv_ntt
  multiply_ntts_mont_equiv
  invntt_mont_equiv_invntt
  unpack_pack_t1_id
  pack_unpack_t1_id
  unpack_pack_t0_id
  pack_unpack_t0_id
  unpack_pack_eta2_id
  unpack_eta2_strict_iff
  pack_unpack_eta2_id
  unpack_pack_w1_id
  pack_unpack_w1_id
  unpack_pack_z20_id
  pack_unpack_z20_id
  unpack_pack_hint_id
  pack_unpack_hint_id
  unpack_hint_strict_valid
  rej_ntt_poly_bound
  rej_bounded_poly_bound
  expand_mask_poly_bound
  sample_in_ball_weight_tau
  ct_memeq_correct
  sk_decode_encode_id
  mldsa87_verify_accepts_valid_sig
  mldsa87_keygen_sign_verify_sound
  mldsa87_keygen_sign_pure_verify_pure_sound
  mldsa87_verify_rejects_oversized_z
  mldsa87_verify_rejects_bad_hint
  mldsa87_verify_rejects_oversized_ctx
  mldsa87_verify_rejects_wrong_ctilde
  mldsa87_acvp_keygen_kat
  mldsa87_acvp_siggen_hedged_kat
  mldsa87_acvp_sigver_valid_kat
  mldsa87_acvp_sigver_invalid_kat
  mldsa87_acvp_siggen_det_multirej_kat
  mldsa87_acvp_sigver_pure_valid_kat
  negative_witness_corrupted_qinv
  negative_witness_corrupted_zeta
  negative_witness_decompose_corner
  negative_witness_dropped_power2round_bias
  negative_witness_nonstrict_hint
  negative_witness_wrong_kl_domain
  negative_witness_oversized_z_norm
  negative_witness_corrupted_pure_prefix
  negative_witness_bad_eta2_code
  negative_witness_acvp_sigver_bad_hint
)

WORK_DIR="$(mktemp -d /tmp/mldsa87-rocq-verify.XXXXXX)"
BUILD_LOG="${WORK_DIR}/dune_build.log"
AUDIT_LOG="${WORK_DIR}/audit.log"
trap 'rm -rf "${WORK_DIR}"' EXIT

echo "[1/3] Rocq source hygiene, dune flags, and Audit.v 1-to-1 reconciliation..."
python3 - "${SCRIPT_DIR}" "${SHA3_ROCQ_DIR}" "${#ROCQ_FILES[@]}" "${ROCQ_FILES[@]}" "${EXPECTED_THEOREMS[@]}" <<'PY'
import pathlib, re, sys

root = pathlib.Path(sys.argv[1])
sha3_dir = pathlib.Path(sys.argv[2])
n_files = int(sys.argv[3])
files = sys.argv[4 : 4 + n_files]
expected_theorems = sys.argv[4 + n_files :]

for search_root in (root, sha3_dir):
    for cache_ext in (".lia.cache", ".nia.cache", ".nra.cache"):
        found = list(search_root.rglob(f"*{cache_ext}"))
        if found:
            raise SystemExit(f"Forbidden solver cache file(s) found: {found}")

def strip_comments(src: str) -> str:
    """Strip nested Rocq (* ... *) comments while respecting string literals."""
    out = []
    i, depth, n = 0, 0, len(src)
    in_str = False
    while i < n:
        ch = src[i]
        if depth == 0 and ch == '"':
            in_str = not in_str
            out.append(ch)
            i += 1
        elif in_str and depth == 0:
            if ch == '"' and i + 1 < n and src[i + 1] == '"':
                out.append('""')
                i += 2
            else:
                out.append(ch)
                i += 1
        elif not in_str and i + 1 < n and ch == "(" and src[i + 1] == "*":
            depth += 1
            i += 2
        elif not in_str and i + 1 < n and ch == "*" and src[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(ch)
            i += 1
    if depth != 0:
        raise SystemExit("Unclosed Rocq comment detected")
    if in_str:
        raise SystemExit("Unclosed Rocq string literal detected")
    return "".join(out)

always_forbidden = re.compile(
    r"\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures)\b"
    r"|Admit\s+Obligations"
    r"|Unset\s+[^\.]*Checking"
    r"|bypass_check"
    r"|Type_in_Type"
    r"|Unsafe"
)
sec_stmt = re.compile(r"\b(Section|End|Variable|Variables|Hypothesis|Hypotheses)\b")
forbidden_dune = re.compile(
    r"(-admit-opaque-obligations|-type-in-type|-bypass-check|-noinit|-impredicative-set|-allow-sprop|-indices-matter)"
)

for dune_path in (root / "dune", root / "dune-project", sha3_dir / "dune"):
    if not dune_path.is_file():
        raise SystemExit(f"Missing dune file: {dune_path}")
    d_raw = dune_path.read_bytes()
    if b"\r\n" in d_raw:
        raise SystemExit(f"CRLF line endings found in {dune_path}")
    d_txt = d_raw.decode("utf-8")
    dm = forbidden_dune.search(d_txt)
    if dm:
        raise SystemExit(f"Forbidden unsafe dune flag '{dm.group(1)}' in {dune_path}")

def check_rocq_file(p: pathlib.Path, label: str) -> str:
    raw = p.read_bytes()
    if b"\r\n" in raw:
        raise SystemExit(f"CRLF line endings found in {label}")
    text = raw.decode("utf-8")
    stripped = strip_comments(text)
    m = always_forbidden.search(stripped)
    if m:
        raise SystemExit(f"Forbidden proof hole, axiom, or checker bypass '{m.group(0)}' in {label}")
    sec_depth = 0
    for tok in sec_stmt.finditer(stripped):
        w = tok.group(1)
        if w == "Section":
            sec_depth += 1
        elif w == "End":
            sec_depth -= 1
            if sec_depth < 0:
                raise SystemExit(f"Unmatched End in {label}")
        else:
            if sec_depth <= 0:
                raise SystemExit(f"Top-level axiom-like '{w}' outside Section in {label}")
    if sec_depth != 0:
        raise SystemExit(f"Unclosed Section in {label}")
    return stripped

# Audit linked KeccakSpec.v as well
check_rocq_file(sha3_dir / "KeccakSpec.v", "sha3/KeccakSpec.v")

declared_theorems: list[str] = []
audit_stripped = ""
for fname in files:
    stripped = check_rocq_file(root / fname, fname)
    if fname == "Audit.v":
        audit_stripped = stripped
    else:
        for tm in re.finditer(r"^\s*Theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b", stripped, re.MULTILINE):
            declared_theorems.append(tm.group(1))

# Parse Audit.v strictly: only From ... Require Import ... and Print Assumptions <name>. allowed
audit_stmts = [s.strip() for s in audit_stripped.split(".") if s.strip()]
audited_theorems: list[str] = []
for stmt in audit_stmts:
    if re.fullmatch(r"From\s+[A-Za-z0-9_.]+\s+Require\s+Import\s+[A-Za-z0-9_\s]+", stmt):
        continue
    m_pa = re.fullmatch(r"Print\s+Assumptions\s+([A-Za-z_][A-Za-z0-9_']*)", stmt)
    if m_pa:
        audited_theorems.append(m_pa.group(1))
        continue
    raise SystemExit(f"Unexpected or shadowing statement in Audit.v: {stmt!r}")

if len(set(declared_theorems)) != len(declared_theorems):
    raise SystemExit("Duplicate Theorem names declared across Rocq sources")
if len(set(audited_theorems)) != len(audited_theorems):
    raise SystemExit("Duplicate Print Assumptions entries in Audit.v")
if len(set(expected_theorems)) != len(expected_theorems):
    raise SystemExit("Duplicate entries in EXPECTED_THEOREMS")

if declared_theorems != expected_theorems:
    missing = [t for t in declared_theorems if t not in expected_theorems]
    extra = [t for t in expected_theorems if t not in declared_theorems]
    raise SystemExit(
        f"Mismatch between declared Theorems and EXPECTED_THEOREMS: missing={missing}, extra={extra}, "
        f"order_equal={declared_theorems == expected_theorems}"
    )
if audited_theorems != expected_theorems:
    missing = [t for t in expected_theorems if t not in audited_theorems]
    extra = [t for t in audited_theorems if t not in expected_theorems]
    raise SystemExit(
        f"Mismatch between Audit.v Print Assumptions and EXPECTED_THEOREMS: missing={missing}, extra={extra}"
    )

print(
    f"Source hygiene + dune + Audit.v 1-to-1 reconciliation OK across "
    f"{len(files)} ML-DSA-87 files + sha3/KeccakSpec.v ({len(declared_theorems)} theorems)."
)
PY

echo "[2/3] Clean Rocq 9.2 dune build (bounded 900s)..."
mkdir -p "${WORK_DIR}/src/sha3" "${WORK_DIR}/src/mldsa"
cp "${SCRIPT_DIR}/dune-project" "${WORK_DIR}/src/dune-project"
cp "${SHA3_ROCQ_DIR}/dune" "${SHA3_ROCQ_DIR}/KeccakSpec.v" "${WORK_DIR}/src/sha3/"
cp "${SCRIPT_DIR}/dune" "${WORK_DIR}/src/mldsa/"
for f in "${ROCQ_FILES[@]}"; do
  cp "${SCRIPT_DIR}/${f}" "${WORK_DIR}/src/mldsa/"
done

START_TS="$(python3 -c 'import time; print(time.monotonic())')"
(
  cd "${WORK_DIR}/src"
  if ! timeout -k 10 900 opam exec -- dune build > "${BUILD_LOG}" 2>&1; then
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
      -Q _build/default/mldsa Mldsa87Verified \
      mldsa/Audit.v > "${AUDIT_LOG}" 2>&1; then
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

non_empty_lines = [ln.strip() for ln in audit_log.splitlines() if ln.strip()]
unexpected_lines = [ln for ln in non_empty_lines if ln != "Closed under the global context"]
if unexpected_lines:
    raise SystemExit(
        f"Unexpected non-closed lines in Print Assumptions output ({len(unexpected_lines)}):\n"
        + "\n".join(unexpected_lines[:20])
    )
if len(non_empty_lines) != len(theorems):
    raise SystemExit(
        f"Expected exactly {len(theorems)} 'Closed under the global context' verdicts, "
        f"found {len(non_empty_lines)}.\nOutput:\n{audit_log}"
    )

neg_witnesses = [t for t in theorems if t.startswith("negative_witness_")]
if len(neg_witnesses) < 10:
    raise SystemExit(f"Expected >= 10 negative witnesses, found {len(neg_witnesses)}")

rocq_ver = subprocess.check_output(
    ["opam", "exec", "--", "rocq", "--version"], text=True
).splitlines()[0].strip()

report = {
    "track": "B",
    "tool": "rocq",
    "rocq_version": rocq_ver,
    "theory": "Mldsa87Verified",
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
