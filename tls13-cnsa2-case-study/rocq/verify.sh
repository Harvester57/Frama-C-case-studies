#!/usr/bin/env bash
# Offline verification of tls13-cnsa2-case-study/rocq (Rocq 9.2, Track B):
#   - Tls13WireSpec.v: locked protocol/wire/error constants (77/94), canonical
#     RFC 8446 + RFC 10024 + draft-ietf-tls-mldsa custom raw-key wire codecs,
#     downgrade & HRR rejection, CV 146B server/client disjointness, and
#     universal round-trip/rejection theorems (17 universal Theorems, 15 Lemmas)
#   - Tls13StateSpec.v: locked role/state constants (17/94 -> 94/94 total),
#     tls13_conn state record, strengthened conn_valid invariant, all protocol
#     step transitions, strict monotonic FSM enforcement, key zeroization,
#     KeyUpdate ratchet + 16-cap guard, inductive multi-step proto_step /
#     reachable authentication, and universal conn_valid preservation
#     (11 universal Theorems, 38 Lemmas)
#   - Tls13HandshakeSpec.v: composed end-to-end 6-sibling handshake agreement
#     (both server-auth and mTLS with pinned peer RPKs and pointwise CV signing),
#     app_send/app_recv round-trip, forged tag/AAD rejection on honest sealed
#     records, KeyUpdate peer agreement, CloseNotify peer shutdown (6 universal
#     Theorems, 3 Lemmas), plus 8 fast ground vm_compute KATs
#   - NegativeWitnesses.v: 15 concrete single-defect refutation witnesses
#   - Audit.v: exhaustive Print Assumptions audit across EVERY declared
#     Theorem/Lemma/Corollary/Proposition/Fact (113/113 "Closed under the global context")
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_JSON="${SCRIPT_DIR}/../reports/rocq_report.json"
if [[ $# -ge 2 && "$1" == "--out" ]]; then
  OUT_JSON="$2"
elif [[ $# -ge 1 && "$1" != "--out" ]]; then
  OUT_JSON="$1"
fi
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
HYBRID_ROCQ_DIR="$(locate_sibling_rocq secp384r1-mlkem1024-case-study Tls13HkdfSpec.v)"
AES_ROCQ_DIR="$(locate_sibling_rocq aes256-gcm-case-study Aes256GcmSpec.v)"
MLDSA_ROCQ_DIR="$(locate_sibling_rocq mldsa87-case-study MldsaSpec.v)"

ROCQ_FILES=(
  Tls13WireSpec.v
  Tls13StateSpec.v
  Tls13HandshakeSpec.v
  NegativeWitnesses.v
  Audit.v
)

WORK_DIR="$(mktemp -d /tmp/tls13-cnsa2-rocq-verify.XXXXXX)"
BUILD_LOG="${WORK_DIR}/dune_build.log"
AUDIT_LOG="${WORK_DIR}/audit.log"
COUNTS_JSON="${WORK_DIR}/counts.json"
trap 'rm -rf "${WORK_DIR}"' EXIT

echo "[1/3] Rocq source hygiene & Audit.v completeness audit..."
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

always_forbidden = re.compile(
    r"\b(Admitted|admit|Give_up|Unsafe|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures)\b"
)
extra_forbidden = [
    re.compile(r"\bType\s+in\s+Type\b"),
    re.compile(r"\bDeclare\s+ML\s+Module\b"),
]
sec_stmt = re.compile(r"\b(Section|End|Variable|Variables|Hypothesis|Hypotheses)\b")
decl_re = re.compile(
    r"^\s*(Theorem|Lemma|Corollary|Proposition|Fact)\s+([A-Za-z0-9_']+)\b",
    re.MULTILINE,
)
print_assump_re = re.compile(r"^\s*Print\s+Assumptions\s+([A-Za-z0-9_.']+)\s*\.", re.MULTILINE)

theorem_ids = []
lemma_ids = []
all_decl_ids = []
per_file = {}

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
    for pat in extra_forbidden:
        m2 = pat.search(stripped)
        if m2:
            raise SystemExit(f"Forbidden directive '{m2.group(0)}' in {fname}")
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
    decls = decl_re.findall(stripped)
    t_ids = [name for kind, name in decls if kind == "Theorem"]
    l_ids = [name for kind, name in decls if kind != "Theorem"]
    theorem_ids.extend(t_ids)
    lemma_ids.extend(l_ids)
    all_decl_ids.extend([name for _, name in decls])
    per_file[fname] = {"theorems": len(t_ids), "lemmas": len(l_ids)}

# Check Audit.v exact target set equality (zero duplicates, zero omissions, zero extras)
audit_stripped = strip_comments((root / "Audit.v").read_text(encoding="utf-8"))
audit_targets = print_assump_re.findall(audit_stripped)
if len(audit_targets) != len(set(audit_targets)):
    seen = set()
    dups = [t for t in audit_targets if t in seen or seen.add(t)]
    raise SystemExit(f"Duplicate Print Assumptions targets in Audit.v: {dups}")

decl_set = set(all_decl_ids)
audit_set = set(audit_targets)
if len(all_decl_ids) != len(decl_set):
    raise SystemExit("Duplicate Theorem/Lemma/Corollary/Proposition/Fact identifier across rocq/*.v")
missing = sorted(decl_set - audit_set)
extra = sorted(audit_set - decl_set)
if missing or extra:
    raise SystemExit(
        f"Audit.v Print Assumptions mismatch: missing={missing}, extra={extra}"
    )

counts_out.write_text(json.dumps({
    "theorem_count": len(theorem_ids),
    "lemma_count": len(lemma_ids),
    "total_proved_declarations": len(all_decl_ids),
    "theorem_ids": theorem_ids,
    "lemma_ids": lemma_ids,
    "audit_targets": audit_targets,
    "per_file": per_file,
}), encoding="utf-8")
print(
    f"Source hygiene OK across {len(files)} Rocq files "
    f"({len(theorem_ids)} Theorems, {len(lemma_ids)} Lemmas, "
    f"{len(audit_targets)}/{len(all_decl_ids)} exact Audit.v coverage)."
)
PY

echo "[2/3] Clean Rocq 9.2 dune build across 6 sibling theories + Tls13Cnsa2Verified (bounded 1200s)..."
mkdir -p \
  "${WORK_DIR}/src/p384" \
  "${WORK_DIR}/src/sha3" \
  "${WORK_DIR}/src/mlkem" \
  "${WORK_DIR}/src/hybrid" \
  "${WORK_DIR}/src/aes256" \
  "${WORK_DIR}/src/mldsa" \
  "${WORK_DIR}/src/tls13"
cp "${SCRIPT_DIR}/dune-project" "${WORK_DIR}/src/dune-project"

# Stage only required read-only sibling dependency modules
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

cp "${HYBRID_ROCQ_DIR}/dune" \
   "${HYBRID_ROCQ_DIR}/P384EcdhSpec.v" \
   "${HYBRID_ROCQ_DIR}/HybridKemSpec.v" \
   "${HYBRID_ROCQ_DIR}/Tls13HkdfSpec.v" \
   "${WORK_DIR}/src/hybrid/"

cp "${AES_ROCQ_DIR}/dune" \
   "${AES_ROCQ_DIR}/Gf256.v" \
   "${AES_ROCQ_DIR}/Aes256Spec.v" \
   "${AES_ROCQ_DIR}/Gf128Ghash.v" \
   "${AES_ROCQ_DIR}/Aes256GcmSpec.v" \
   "${WORK_DIR}/src/aes256/"

cp "${MLDSA_ROCQ_DIR}/dune" \
   "${MLDSA_ROCQ_DIR}/MldsaField.v" \
   "${MLDSA_ROCQ_DIR}/MldsaNtt.v" \
   "${MLDSA_ROCQ_DIR}/MldsaCodec.v" \
   "${MLDSA_ROCQ_DIR}/MldsaSpec.v" \
   "${WORK_DIR}/src/mldsa/"

cp "${SCRIPT_DIR}/dune" "${WORK_DIR}/src/tls13/"
for f in "${ROCQ_FILES[@]}"; do
  cp "${SCRIPT_DIR}/${f}" "${WORK_DIR}/src/tls13/"
done

START_TS="$(python3 -c 'import time; print(time.monotonic())')"
(
  cd "${WORK_DIR}/src"
  if ! timeout -k 10 1200 opam exec -- dune build -j "${ROCQ_DUNE_JOBS:-4}" > "${BUILD_LOG}" 2>&1; then
    tail -n 100 "${BUILD_LOG}" >&2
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
      -Q _build/default/aes256 Aes256GcmVerified \
      -Q _build/default/mldsa Mldsa87Verified \
      -Q _build/default/tls13 Tls13Cnsa2Verified \
      tls13/Audit.v > "${AUDIT_LOG}" 2>&1; then
    tail -n 80 "${AUDIT_LOG}" >&2
    exit 1
  fi
)

python3 - "${OUT_JSON}" "${AUDIT_LOG}" "${COUNTS_JSON}" "${START_TS}" "${END_TS}" <<'PY'
import json, pathlib, subprocess, sys

out_json = pathlib.Path(sys.argv[1])
audit_log = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
counts = json.loads(pathlib.Path(sys.argv[3]).read_text(encoding="utf-8"))
elapsed_s = round(float(sys.argv[5]) - float(sys.argv[4]), 3)

audit_targets = counts["audit_targets"]
theorem_ids = counts["theorem_ids"]
nonempty_lines = [ln.strip() for ln in audit_log.splitlines() if ln.strip()]
bad_lines = [ln for ln in nonempty_lines if ln != "Closed under the global context"]
if bad_lines:
    raise SystemExit(
        f"Unexpected non-closed Print Assumptions output lines:\n"
        + "\n".join(bad_lines[:20])
        + f"\nFull output:\n{audit_log}"
    )
if len(nonempty_lines) != len(audit_targets):
    raise SystemExit(
        f"Expected {len(audit_targets)} 'Closed under the global context' verdicts, "
        f"found {len(nonempty_lines)}.\nOutput:\n{audit_log}"
    )

neg_witnesses = [t for t in theorem_ids if t.startswith("negative_witness_")]
kat_theorems = [t for t in theorem_ids if t.startswith("kat_")]
universal_theorems = [t for t in theorem_ids if not t.startswith("kat_") and not t.startswith("negative_witness_")]
if len(neg_witnesses) < 15:
    raise SystemExit(f"Expected >= 15 negative witnesses, found {len(neg_witnesses)}")

rocq_ver = subprocess.check_output(
    ["opam", "exec", "--", "rocq", "--version"], text=True
).splitlines()[0].strip()

report = {
    "track": "B",
    "tool": "rocq",
    "rocq_version": rocq_ver,
    "theory": "Tls13Cnsa2Verified",
    "dune_theories": [
        "Stdlib",
        "Flocq",
        "compcert",
        "P384Verified",
        "Sha3KdfVerified",
        "Mlkem1024Verified",
        "SecP384r1Mlkem1024Verified",
        "Aes256GcmVerified",
        "Mldsa87Verified",
    ],
    "status": "passed",
    "admitted_count": 0,
    "custom_axiom_count": 0,
    "all_closed_under_global_context": True,
    "declarations_audited": len(audit_targets),
    "theorems_audited": len(theorem_ids),
    "theorem_count": counts["theorem_count"],
    "universal_theorem_count": len(universal_theorems),
    "ground_kat_count": len(kat_theorems),
    "negative_witness_count": len(neg_witnesses),
    "lemma_count": counts["lemma_count"],
    "total_proved_declarations": counts["total_proved_declarations"],
    "per_file_counts": counts["per_file"],
    "theorems": theorem_ids,
    "audited_declarations": audit_targets,
    "build_seconds": elapsed_s,
}
out_json.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
print(
    f"Rocq audit PASSED: {len(audit_targets)}/{len(audit_targets)} declared Theorems+Lemmas "
    f"({len(universal_theorems)} universal, {len(kat_theorems)} ground KATs, "
    f"{len(neg_witnesses)} negative witnesses, {counts['lemma_count']} Lemmas) "
    f"Closed under the global context ({elapsed_s}s)."
)
PY
