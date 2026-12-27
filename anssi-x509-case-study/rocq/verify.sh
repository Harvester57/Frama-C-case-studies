#!/usr/bin/env bash
# Offline verification of anssi-x509-case-study/rocq (Rocq 9.2, Track B):
#   - DerCodecSpec.v: ITU-T X.690 strict DER codecs & utility universal theorems
#   - X509GrammarSpec.v: RFC 5280 X.509v3 certificate & X.509v2 CRL universal
#     theorems plus 8 ground vm_compute KAT theorems anchored to
#     reference/ANSSI_X509_MANIFEST.json
#   - NegativeWitnesses.v: 16 concrete vm_compute negative-witness theorems
#   - Audit.v: exhaustive Print Assumptions audit across EVERY declared
#     Theorem/Lemma/Corollary/Proposition/Fact (100% "Closed under the global context")
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT_JSON="${SCRIPT_DIR}/../reports/rocq_report.json"
if [[ $# -ge 2 && "$1" == "--out" ]]; then
  OUT_JSON="$2"
elif [[ $# -ge 1 && "$1" != "--out" ]]; then
  OUT_JSON="$1"
fi
mkdir -p "$(dirname "${OUT_JSON}")"

ROCQ_FILES=(
  DerCodecSpec.v
  X509GrammarSpec.v
  NegativeWitnesses.v
  Audit.v
)

WORK_DIR="$(mktemp -d /tmp/anssi-x509-rocq-verify.XXXXXX)"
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

echo "[2/3] Clean Rocq 9.2 dune build for AnssiX509Verified (bounded 600s)..."
mkdir -p "${WORK_DIR}/src/x509"
cp "${SCRIPT_DIR}/dune-project" "${WORK_DIR}/src/dune-project"
cp "${SCRIPT_DIR}/dune" "${WORK_DIR}/src/x509/"
for f in "${ROCQ_FILES[@]}"; do
  cp "${SCRIPT_DIR}/${f}" "${WORK_DIR}/src/x509/"
done

START_TS="$(python3 -c 'import time; print(time.monotonic())')"
(
  cd "${WORK_DIR}/src"
  if ! timeout -k 10 600 opam exec -- dune build -j "${ROCQ_DUNE_JOBS:-4}" > "${BUILD_LOG}" 2>&1; then
    tail -n 100 "${BUILD_LOG}" >&2
    exit 1
  fi
)
END_TS="$(python3 -c 'import time; print(time.monotonic())')"

echo "[3/3] Exhaustive Print Assumptions audit..."
(
  cd "${WORK_DIR}/src"
  if ! timeout -k 10 120 opam exec -- rocq compile \
      -Q _build/default/x509 AnssiX509Verified \
      x509/Audit.v > "${AUDIT_LOG}" 2>&1; then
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
        "Unexpected non-closed Print Assumptions output lines:\n"
        + "\n".join(bad_lines[:20])
        + f"\nFull output:\n{audit_log}"
    )
if len(nonempty_lines) != len(audit_targets):
    raise SystemExit(
        f"Expected {len(audit_targets)} 'Closed under the global context' verdicts, "
        f"found {len(nonempty_lines)}.\nOutput:\n{audit_log}"
    )

neg_witnesses = [t for t in theorem_ids if t.startswith("neg_witness_")]
kat_theorems = [t for t in theorem_ids if t.startswith("kat_")]
universal_theorems = [
    t for t in theorem_ids if not t.startswith("kat_") and not t.startswith("neg_witness_")
]
if len(neg_witnesses) < 8:
    raise SystemExit(f"Expected >= 8 negative witnesses, found {len(neg_witnesses)}")

rocq_ver = subprocess.check_output(
    ["opam", "exec", "--", "rocq", "--version"], text=True
).splitlines()[0].strip()

report = {
    "track": "B",
    "tool": "rocq",
    "rocq_version": rocq_ver,
    "theory": "AnssiX509Verified",
    "dune_theories": ["Stdlib"],
    "status": "passed",
    "admitted_count": 0,
    "custom_axiom_count": 0,
    "closed_under_global_context": True,
    "all_closed_under_global_context": True,
    "declarations_audited": len(audit_targets),
    "theorems_audited": len(theorem_ids),
    "theorems": len(theorem_ids),
    "lemmas": counts["lemma_count"],
    "theorem_count": counts["theorem_count"],
    "lemma_count": counts["lemma_count"],
    "total_proved_declarations": counts["total_proved_declarations"],
    "universal_theorems": universal_theorems,
    "ground_vm_compute_kat_theorems": kat_theorems,
    "negative_witness_theorems": neg_witnesses,
    "universal_theorem_count": len(universal_theorems),
    "ground_kat_count": len(kat_theorems),
    "negative_witness_count": len(neg_witnesses),
    "per_file_counts": counts["per_file"],
    "theorem_ids": theorem_ids,
    "lemma_ids": counts["lemma_ids"],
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
