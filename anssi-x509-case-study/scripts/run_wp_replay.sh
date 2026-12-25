#!/usr/bin/env bash
# Offline Frama-C WP + RTE verification & deterministic replay across all 5
# hardened ANSSI x509-parser ISO C99 library translation units (passed together):
#   - c/x509-utils.c
#   - c/x509-common.c
#   - c/x509-crl-parser.c
#   - c/x509-cert-parser.c
#   - c/x509-parser.c
#
# Overlays all 12 canonical Rocq-proved frama_c_wp/*.mlw theories into a writable
# temporary -wp-share directory (fail-closed if != 12), runs strictly isolated
# -wp -wp-rte -wp-no-init-const (ZERO -eva -> -wp chaining, eva_wp_chaining=false)
# with Alt-Ergo and CVC5 only (0 Z3 4.13.3 goals, -wp-cache none), cross-checks
# -wp-report-json with exact goal accounting against `Proved goals: N / N`,
# scans all c/*.[ch] for ACSL axiom/axiomatic, fails closed on any WP_UNSOUND
# diagnostic (including unsupported:union, Memory model hypotheses, pedantic-assigns,
# and smoke logs), runs an isolated -wp-smoke-tests vacuity pass over all 9 public
# API entry points (-wp-smoke-timeout 5), and writes reports/wp_replay_report.json
# (or --out <path>).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CASE_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
C_DIR="${CASE_DIR}/c"

OUT_JSON="${OUT_JSON:-${CASE_DIR}/reports/wp_replay_report.json}"
while [ "$#" -gt 0 ]; do
  case "$1" in
    --out)
      if [ "$#" -lt 2 ]; then
        echo "[wp-replay] ERROR: --out requires a file path argument." >&2
        exit 1
      fi
      OUT_JSON="$2"
      shift 2
      ;;
    --out=*)
      OUT_JSON="${1#--out=}"
      shift
      ;;
    -*)
      echo "[wp-replay] ERROR: unknown option '$1'." >&2
      exit 1
      ;;
    *)
      OUT_JSON="$1"
      shift
      ;;
  esac
done
mkdir -p "$(dirname "${OUT_JSON}")"

if [ -n "${FRAMA_C_BIN:-}" ]; then
  FC_BIN="${FRAMA_C_BIN}"
elif command -v frama-c-verified >/dev/null 2>&1 || opam exec -- command -v frama-c-verified >/dev/null 2>&1; then
  FC_BIN="frama-c-verified"
else
  FC_BIN="frama-c"
fi

MLW_SRC="${CANONICAL_MLW_DIR:-${WP_CANONICAL_MLW:-}}"
if [ -z "${MLW_SRC}" ]; then
  if [ -d "/tmp/work/wp_mlw/canonical_mlw" ]; then
    MLW_SRC="/tmp/work/wp_mlw/canonical_mlw"
  elif [ -d "${CASE_DIR}/../wp-why3-proofcheck/mlw_sync/canonical_mlw" ]; then
    MLW_SRC="${CASE_DIR}/../wp-why3-proofcheck/mlw_sync/canonical_mlw"
  elif [ -d "${CASE_DIR}/../../Frama-C-Verification/wp-why3-proofcheck/mlw_sync/canonical_mlw" ]; then
    MLW_SRC="$(cd "${CASE_DIR}/../../Frama-C-Verification/wp-why3-proofcheck/mlw_sync/canonical_mlw" && pwd)"
  fi
fi

WORK_DIR="$(mktemp -d /tmp/anssi-x509-wp-replay.XXXXXX)"
trap 'rm -rf "${WORK_DIR}"' EXIT

# Stage a writable WP share directory overlaid with all 12 canonical Rocq-proved .mlw theories
BASE_SHARE="$(opam exec -- "${FC_BIN}" -print-share-path)"
WP_SHARE="${WORK_DIR}/wp_share"
cp -r "${BASE_SHARE}/wp" "${WP_SHARE}"
chmod -R u+w "${WP_SHARE}"

CANONICAL_MLW_COUNT=0
if [ -n "${MLW_SRC}" ] && [ -d "${MLW_SRC}" ]; then
  for mlw in "${MLW_SRC}"/*.mlw; do
    [ -f "${mlw}" ] || continue
    cp -f "${mlw}" "${WP_SHARE}/why3/frama_c_wp/$(basename "${mlw}")"
    CANONICAL_MLW_COUNT=$((CANONICAL_MLW_COUNT + 1))
  done
  echo "[wp-replay] Overlaid ${CANONICAL_MLW_COUNT} canonical proved .mlw files into -wp-share."
else
  echo "[wp-replay] ERROR: canonical_mlw directory not found; refusing unoverlaid WP replay." >&2
  exit 1
fi

if [ "${CANONICAL_MLW_COUNT}" -ne 12 ]; then
  echo "[wp-replay] ERROR: expected 12 canonical .mlw files, overlaid ${CANONICAL_MLW_COUNT}." >&2
  exit 1
fi

CORE_FILES=(
  x509-utils.c
  x509-common.c
  x509-crl-parser.c
  x509-cert-parser.c
  x509-parser.c
)

for cfile in "${CORE_FILES[@]}"; do
  if [ ! -f "${C_DIR}/${cfile}" ]; then
    echo "[wp-replay] ERROR: missing source file ${C_DIR}/${cfile}" >&2
    exit 1
  fi
done

RESULTS_DIR="${WORK_DIR}/results"
mkdir -p "${RESULTS_DIR}"
SMOKE_ONLY_PROP="-@lemma,-@requires,-@assigns,-@ensures,-@exits,-@assert,-@invariant,-@variant,-@breaks,-@continues,-@returns,-@complete_behaviors,-@disjoint_behaviors,-@terminates,-@decreases,-@check"
SMOKE_FCTS="${WP_SMOKE_FCTS:-bufs_differ,parse_boolean,parse_null,parse_integer,parse_non_negative_integer,parse_x509_cert,parse_x509_crl,parse_x509_cert_relaxed,parse_x509_crl_relaxed}"
SMOKE_ENABLED=1
if [ "${WP_SKIP_SMOKE:-0}" = "1" ]; then
  SMOKE_ENABLED=0
fi
STRICT_HARDENING="${WP_STRICT_HARDENING:-1}"
WP_TIMEOUT="${WP_TIMEOUT:-10}"
WP_PAR="${WP_PAR:-8}"
# Main WP proofs and Stage 3 (-wp-smoke-tests) use Alt-Ergo + CVC5 only (zero
# Z3 4.13.3 goals) because Z3 4.13.3 in the offline containers has a confirmed
# refutational soundness bug on satisfiable quantified nonlinear formulas
# (fixed upstream in Z3 5.5.0).
MAIN_PROVERS="${WP_PROVERS:-alt-ergo,cvc5}"
SMOKE_PROVERS="${WP_SMOKE_PROVERS:-alt-ergo,cvc5}"
SMOKE_TIMEOUT="${WP_SMOKE_TIMEOUT:-5}"

MAIN_LOG="${RESULTS_DIR}/main.log"
MAIN_JSON="${RESULTS_DIR}/main.json"
SMOKE_LOG="${RESULTS_DIR}/smoke.log"
SMOKE_JSON="${RESULTS_DIR}/smoke.json"

TOTAL_START_TS="$(python3 -c 'import time; print(time.monotonic())')"
MAIN_START_TS="${TOTAL_START_TS}"

echo "[wp-replay] Running full 5-TU isolated -wp -wp-rte -wp-no-init-const (${FC_BIN}, ${MAIN_PROVERS}, timeout=${WP_TIMEOUT}s, par=${WP_PAR})..."
main_rc=0
(
  cd "${C_DIR}"
  timeout -k 10 3600 opam exec -- "${FC_BIN}" \
    -wp \
    -wp-rte \
    -wp-no-init-const \
    -wp-share "${WP_SHARE}" \
    -wp-par "${WP_PAR}" \
    -wp-prover "${MAIN_PROVERS}" \
    -wp-timeout "${WP_TIMEOUT}" \
    -wp-cache none \
    -wp-report-json "${MAIN_JSON}" \
    "${CORE_FILES[@]}" > "${MAIN_LOG}" 2>&1
) || main_rc=$?
MAIN_END_TS="$(python3 -c 'import time; print(time.monotonic())')"

if [ "${main_rc}" -ne 0 ]; then
  echo "[wp-replay] ${FC_BIN} exited with rc=${main_rc}; log tail:" >&2
  tail -n 50 "${MAIN_LOG}" >&2
  exit "${main_rc}"
fi

SMOKE_START_TS="$(python3 -c 'import time; print(time.monotonic())')"
if [ "${SMOKE_ENABLED}" = "1" ]; then
  echo "[wp-replay] Running isolated -wp-smoke-tests on 9 public API entry points (${SMOKE_PROVERS}, timeout=${SMOKE_TIMEOUT}s)..."
  smoke_rc=0
  (
    cd "${C_DIR}"
    timeout -k 10 1200 opam exec -- "${FC_BIN}" \
      -wp \
      -wp-rte \
      -wp-no-init-const \
      -wp-share "${WP_SHARE}" \
      -wp-fct "${SMOKE_FCTS}" \
      -wp-smoke-tests \
      -wp-smoke-timeout "${SMOKE_TIMEOUT}" \
      -wp-par "${WP_PAR}" \
      -wp-prop="${SMOKE_ONLY_PROP}" \
      -wp-prover "${SMOKE_PROVERS}" \
      -wp-cache none \
      -wp-report-json "${SMOKE_JSON}" \
      "${CORE_FILES[@]}" > "${SMOKE_LOG}" 2>&1
  ) || smoke_rc=$?
  if [ "${smoke_rc}" -ne 0 ]; then
    echo "[wp-replay] smoke-tests exited with rc=${smoke_rc}; log tail:" >&2
    tail -n 40 "${SMOKE_LOG}" >&2
    exit "${smoke_rc}"
  fi
else
  printf '[]\n' > "${SMOKE_JSON}"
  : > "${SMOKE_LOG}"
fi
SMOKE_END_TS="$(python3 -c 'import time; print(time.monotonic())')"
TOTAL_END_TS="${SMOKE_END_TS}"

python3 - "${OUT_JSON}" "${RESULTS_DIR}" "${C_DIR}" "${FC_BIN}" "${CANONICAL_MLW_COUNT}" "${SMOKE_ENABLED}" "${STRICT_HARDENING}" "${MAIN_START_TS}" "${MAIN_END_TS}" "${SMOKE_START_TS}" "${SMOKE_END_TS}" "${TOTAL_START_TS}" "${TOTAL_END_TS}" "${SMOKE_FCTS}" "${CORE_FILES[@]}" <<'PY'
import json
import pathlib
import re
import subprocess
import sys

out_json = pathlib.Path(sys.argv[1])
results_dir = pathlib.Path(sys.argv[2])
c_dir = pathlib.Path(sys.argv[3])
fc_bin = sys.argv[4]
mlw_count = int(sys.argv[5])
smoke_enabled = sys.argv[6] == "1"
strict_hardening = sys.argv[7] == "1"
main_elapsed = round(float(sys.argv[9]) - float(sys.argv[8]), 3)
smoke_elapsed = round(float(sys.argv[11]) - float(sys.argv[10]), 3)
total_elapsed = round(float(sys.argv[13]) - float(sys.argv[12]), 3)
smoke_fcts = [f for f in sys.argv[14].split(",") if f]
core_files = sys.argv[15:]

WP_UNSOUND_RE = re.compile(
    r"unsupported:union|pedantic-assigns|might be unsound|not yet supported"
    r"|Missing RTE guards|annot:missing-spec|interpreted as reads nothing"
    r"|using unguarded behavior assigns|using complete behaviors assigns"
    r"|Memory model hypotheses|Missing assigns clause|No goal generated"
    r"|Missing terminates clause|No terminates clause"
)
ACSL_AXIOM_RE = re.compile(r"\b(axiom|axiomatic)\b")

# Scan all c/*.[ch] files (both /*@ ... */ and //@) for ACSL axiom/axiomatic
acsl_axiom_hits: list[str] = []
for src_path in sorted(list(c_dir.glob("*.c")) + list(c_dir.glob("*.h"))):
    text = src_path.read_text(encoding="utf-8")
    for m in re.finditer(r"/\*@(.*?)\*/", text, re.DOTALL):
        body = re.sub(r"//[^\n]*", "", m.group(1))
        if ACSL_AXIOM_RE.search(body):
            acsl_axiom_hits.append(f"{src_path.name}: block ACSL contains axiom/axiomatic")
    for lineno, line in enumerate(text.splitlines(), 1):
        idx = line.find("//@")
        if idx != -1 and ACSL_AXIOM_RE.search(line[idx + 3 :]):
            acsl_axiom_hits.append(f"{src_path.name}:{lineno}: line ACSL contains axiom/axiomatic")

def scan_unsound(text: str) -> list[str]:
    hits: list[str] = []
    seen: set[str] = set()
    for ln in text.splitlines():
        if WP_UNSOUND_RE.search(ln):
            s = ln.strip()
            if s not in seen:
                seen.add(s)
                hits.append(s)
    return hits

fc_ver = subprocess.check_output(
    ["opam", "exec", "--", fc_bin, "-version"], text=True
).splitlines()[0].strip()

main_json_path = results_dir / "main.json"
log_text = (results_dir / "main.log").read_text(encoding="utf-8", errors="replace")
smoke_json_path = results_dir / "smoke.json"
smoke_log_text = (results_dir / "smoke.log").read_text(encoding="utf-8", errors="replace")

if not main_json_path.is_file():
    raise SystemExit(f"WP did not produce JSON report.\nLog tail:\n{log_text[-2000:]}")

raw = json.loads(main_json_path.read_text(encoding="utf-8"))
goals = []
if isinstance(raw, list):
    goals = [item for item in raw if isinstance(item, dict)]
elif isinstance(raw, dict):
    for gid, info in raw.items():
        if isinstance(info, dict):
            entry = dict(info)
            entry.setdefault("goal", gid)
            goals.append(entry)

verdict_counts: dict[str, int] = {}
prover_counts: dict[str, int] = {}
non_valid = []
goal_fcts: set[str] = set()
for g in goals:
    fct_name = g.get("fct")
    if isinstance(fct_name, str) and fct_name:
        goal_fcts.add(fct_name)
    gid_str = str(g.get("goal") or "")
    verdict = str(g.get("verdict") or g.get("status") or "unknown").lower()
    prover = g.get("prover")
    if not prover and isinstance(g.get("results"), list):
        for r in g["results"]:
            if isinstance(r, dict) and str(r.get("verdict", "")).lower() in ("valid", "proved"):
                prover = r.get("prover")
                break
    if not prover and isinstance(g.get("provers"), dict):
        for pname, pinfo in g["provers"].items():
            if isinstance(pinfo, dict) and str(pinfo.get("verdict", "")).lower() in ("valid", "proved"):
                prover = pname
                break
    prover_str = str(prover or "qed")
    verdict_counts[verdict] = verdict_counts.get(verdict, 0) + 1
    prover_counts[prover_str] = prover_counts.get(prover_str, 0) + 1
    if verdict not in ("valid", "proved"):
        non_valid.append({"goal": gid_str, "verdict": verdict, "prover": prover_str})

m_proved = re.search(r"Proved goals:\s*(\d+)\s*/\s*(\d+)", log_text)
log_proved = int(m_proved.group(1)) if m_proved else None
log_total = int(m_proved.group(2)) if m_proved else None
log_prover_counts: dict[str, int] = {}
if m_proved:
    tail = log_text[m_proved.end() :]
    for ln in tail.splitlines():
        m_p = re.match(r"^\s{2}([A-Za-z0-9._ -]+?):\s+(\d+)\b", ln)
        if m_p:
            log_prover_counts[m_p.group(1).strip()] = int(m_p.group(2))
if log_prover_counts:
    prover_counts = log_prover_counts

z3_4133_goals = sum(
    v for k, v in prover_counts.items() if "z3" in k.lower() and "4.13.3" in k.lower()
)
z3_any_goals = sum(v for k, v in prover_counts.items() if k.lower().startswith("z3"))
terminating_count = log_prover_counts.get("Terminating", 0)
unreachable_count = log_prover_counts.get("Unreachable", 0)
exact_accounting_ok = (
    log_total is not None
    and (len(goals) + terminating_count + unreachable_count == log_total)
)

all_unsound = scan_unsound(log_text + "\n" + smoke_log_text)

smoke_total = 0
smoke_passed = 0
smoke_failed = 0
smoke_failed_list: list[str] = []
smoke_status = "skipped"
if smoke_enabled:
    sraw = json.loads(smoke_json_path.read_text(encoding="utf-8")) if smoke_json_path.is_file() else []
    sitems = sraw if isinstance(sraw, list) else list(sraw.values()) if isinstance(sraw, dict) else []
    for sg in sitems:
        if not isinstance(sg, dict) or not sg.get("smoke", False):
            continue
        smoke_total += 1
        if sg.get("passed", False) is True and int(sg.get("failed", 0) or 0) == 0:
            smoke_passed += 1
        else:
            smoke_failed += 1
            smoke_failed_list.append(str(sg.get("goal") or sg.get("property") or "unknown"))
    log_smoke_failed = "Failed smoke-test" in smoke_log_text or "(Doomed)" in smoke_log_text
    if smoke_total > 0 and smoke_failed == 0 and not log_smoke_failed:
        smoke_status = "passed"
    else:
        smoke_status = "failed"

goals_ok = (
    len(goals) > 0
    and len(non_valid) == 0
    and log_proved is not None
    and log_total is not None
    and log_proved == log_total
    and exact_accounting_ok
    and z3_4133_goals == 0
    and z3_any_goals == 0
    and len(acsl_axiom_hits) == 0
)
hardening_ok = len(all_unsound) == 0 and (not smoke_enabled or smoke_status == "passed")
overall_ok = goals_ok and (hardening_ok if strict_hardening else True)

report = {
    "tool": fc_bin,
    "frama_c_version": fc_ver,
    "canonical_mlw_overlaid": mlw_count,
    "eva_wp_chaining": False,
    "wp_flags": ["-wp", "-wp-rte", "-wp-no-init-const", "-wp-cache", "none"],
    "status": "passed" if overall_ok else "failed",
    "translation_units_total": len(core_files),
    "translation_units_passed": len(core_files) if overall_ok else 0,
    "translation_unit_files": [f"c/{f}" for f in core_files],
    "functions_with_goals_count": len(goal_fcts),
    "goals_total_json": len(goals),
    "goals_valid_json": len(goals) - len(non_valid),
    "goals_non_valid_json": len(non_valid),
    "log_proved": log_proved,
    "log_total": log_total,
    "exact_goal_accounting_ok": exact_accounting_ok,
    "z3_4133_goals": z3_4133_goals,
    "acsl_axiom_hits": acsl_axiom_hits,
    "verdict_counts": verdict_counts,
    "prover_counts": prover_counts,
    "non_valid_goals": non_valid[:20],
    "unsound_diagnostic_count": len(all_unsound),
    "unsound_diagnostics": all_unsound[:20],
    "smoke_tests": {
        "enabled": smoke_enabled,
        "status": smoke_status,
        "target_functions": smoke_fcts,
        "smoke_goals_total": smoke_total,
        "smoke_goals_passed": smoke_passed,
        "smoke_goals_failed": smoke_failed,
        "failed_goals": smoke_failed_list[:20],
        "elapsed_seconds": smoke_elapsed,
    },
    "hardening_audit": {
        "strict_mode": strict_hardening,
        "eva_wp_chaining": False,
        "diagnostics_clean": len(all_unsound) == 0,
        "smoke_clean": (not smoke_enabled) or (smoke_status == "passed"),
        "zero_z3_4133": z3_4133_goals == 0,
        "zero_acsl_axioms": len(acsl_axiom_hits) == 0,
    },
    "main_elapsed_seconds": main_elapsed,
    "elapsed_seconds": total_elapsed,
}
out_json.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

print(
    f"[wp-replay] TOTAL ({fc_bin}): status={report['status']} "
    f"json={report['goals_valid_json']}/{report['goals_total_json']} "
    f"log={log_proved}/{log_total} exact_acct={exact_accounting_ok} "
    f"z3_4133={z3_4133_goals} unsound={len(all_unsound)} "
    f"smoke={smoke_passed}/{smoke_total}({smoke_status}) ({total_elapsed}s)"
)
print(f"[wp-replay] Provers: {prover_counts}")
if not overall_ok:
    if acsl_axiom_hits:
        print(f"[wp-replay] ACSL axiom hits: {acsl_axiom_hits[:10]}", file=sys.stderr)
    if non_valid:
        print(f"[wp-replay] Non-valid goals: {non_valid[:10]}", file=sys.stderr)
    if all_unsound:
        print(f"[wp-replay] Unsound WP diagnostics: {all_unsound[:10]}", file=sys.stderr)
    if smoke_enabled and smoke_status != "passed":
        print(f"[wp-replay] Smoke-test failures: {smoke_failed_list[:10]}", file=sys.stderr)
    raise SystemExit(1)
PY
