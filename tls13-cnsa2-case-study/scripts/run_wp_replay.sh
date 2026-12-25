#!/usr/bin/env bash
# Offline Frama-C WP + RTE verification & deterministic replay across all 4 core
# TLS 1.3 CNSA 2.0 1-RTT Handshake + Record + KeyUpdate ISO C99 translation units:
#   - c/tls13_wire.c
#   - c/tls13_state.c
#   - c/tls13_client.c
#   - c/tls13_server.c
#
# Composes all 6 read-only sibling case-study C header directories:
#   p384-case-study, sha3-kdf-case-study, mlkem1024-case-study,
#   secp384r1-mlkem1024-case-study, aes256-gcm-case-study, mldsa87-case-study
# Overlays all 12 canonical Rocq-proved frama_c_wp/*.mlw theories into a writable
# temporary -wp-share directory (fail-closed if != 12), runs full-TU -wp -wp-rte
# with Alt-Ergo and CVC5 only (0 Z3 4.13.3 goals, -wp-cache none), cross-checks
# -wp-report-json with exact goal accounting against `Proved goals: N / N`,
# scans all c/*.[ch] for ACSL axiom/axiomatic, fails closed on any WP_UNSOUND
# diagnostic (including smoke logs), asserts every non-ghost C function produces
# WP goals, runs an isolated -wp-smoke-tests vacuity pass (-wp-smoke-timeout 5),
# and writes reports/wp_replay_report.json (or --out <path>).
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

# Helper to locate a read-only sibling verified case-study c/ directory (fail closed)
locate_sibling_c() {
  local env_val="$1"
  local sib_name="$2"
  local sentinel="$3"
  local resolved=""
  if [ -n "${env_val}" ]; then
    resolved="${env_val}"
  elif [ -d "${CASE_DIR}/../${sib_name}/c" ]; then
    resolved="$(cd "${CASE_DIR}/../${sib_name}/c" && pwd)"
  elif [ -d "/tmp/work/${sib_name}/c" ]; then
    resolved="/tmp/work/${sib_name}/c"
  fi
  if [ -z "${resolved}" ] || [ ! -f "${resolved}/${sentinel}" ]; then
    echo "[wp-replay] ERROR: ${sib_name}/c directory (with ${sentinel}) not found; refusing WP replay." >&2
    exit 1
  fi
  printf '%s' "${resolved}"
}

P384_C_DIR="$(locate_sibling_c "${P384_C_DIR:-}" "p384-case-study" "p384_curve_spec.h")"
SHA3_C_DIR="$(locate_sibling_c "${SHA3_C_DIR:-}" "sha3-kdf-case-study" "hmac_hkdf_spec.h")"
MLKEM_C_DIR="$(locate_sibling_c "${MLKEM_C_DIR:-}" "mlkem1024-case-study" "mlkem1024_kem_spec.h")"
HYBRID_C_DIR="$(locate_sibling_c "${HYBRID_C_DIR:-}" "secp384r1-mlkem1024-case-study" "tls13_hkdf_sha384_spec.h")"
AES_C_DIR="$(locate_sibling_c "${AES_C_DIR:-${AES256_GCM_C_DIR:-}}" "aes256-gcm-case-study" "tls13_record_aead_spec.h")"
MLDSA_C_DIR="$(locate_sibling_c "${MLDSA_C_DIR:-}" "mldsa87-case-study" "mldsa87_sign_spec.h")"

echo "[wp-replay] Using P384_C_DIR=${P384_C_DIR}"
echo "[wp-replay] Using SHA3_C_DIR=${SHA3_C_DIR}"
echo "[wp-replay] Using MLKEM_C_DIR=${MLKEM_C_DIR}"
echo "[wp-replay] Using HYBRID_C_DIR=${HYBRID_C_DIR}"
echo "[wp-replay] Using AES_C_DIR=${AES_C_DIR}"
echo "[wp-replay] Using MLDSA_C_DIR=${MLDSA_C_DIR}"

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

WORK_DIR="$(mktemp -d /tmp/tls13-cnsa2-wp-replay.XXXXXX)"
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
  tls13_wire.c
  tls13_state.c
  tls13_client.c
  tls13_server.c
)

WP_SCRIPTS_SRC="${CASE_DIR}/wp_scripts"
RESULTS_DIR="${WORK_DIR}/tu_results"
mkdir -p "${RESULTS_DIR}"
SMOKE_ONLY_PROP="-@lemma,-@requires,-@assigns,-@ensures,-@exits,-@assert,-@invariant,-@variant,-@breaks,-@continues,-@returns,-@complete_behaviors,-@disjoint_behaviors,-@terminates,-@decreases,-@check"
SMOKE_ENABLED=1
if [ "${WP_SKIP_SMOKE:-0}" = "1" ]; then
  SMOKE_ENABLED=0
fi
STRICT_HARDENING="${WP_STRICT_HARDENING:-1}"
WP_TIMEOUT="${WP_TIMEOUT:-25}"
WP_PAR="${WP_PAR:-8}"
# Main WP proofs and Stage 3 (-wp-smoke-tests) use Alt-Ergo + CVC5 only (zero
# Z3 4.13.3 goals) because Z3 4.13.3 in the offline containers has a confirmed
# refutational soundness bug on satisfiable quantified nonlinear formulas
# (fixed upstream in Z3 5.5.0).
MAIN_PROVERS="${WP_PROVERS:-alt-ergo,cvc5}"
SMOKE_PROVERS="${WP_SMOKE_PROVERS:-alt-ergo,cvc5}"
SMOKE_TIMEOUT="${WP_SMOKE_TIMEOUT:-5}"
CPP_EXTRA_ARGS="-I${P384_C_DIR} -I${SHA3_C_DIR} -I${MLKEM_C_DIR} -I${HYBRID_C_DIR} -I${AES_C_DIR} -I${MLDSA_C_DIR}"

TOTAL_START_TS="$(python3 -c 'import time; print(time.monotonic())')"

for cfile in "${CORE_FILES[@]}"; do
  if [ ! -f "${C_DIR}/${cfile}" ]; then
    echo "[wp-replay] ERROR: missing source file ${C_DIR}/${cfile}" >&2
    exit 1
  fi
  stem="${cfile%.c}"
  tu_log="${RESULTS_DIR}/${stem}.log"
  tu_json="${RESULTS_DIR}/${stem}.json"
  tu_meta="${RESULTS_DIR}/${stem}.meta"
  tu_sess="${WORK_DIR}/sess_${stem}"
  mkdir -p "${tu_sess}"

  # Detect whether pinned declarative strategy scripts exist for this TU (never mix tip + SMT in one pass)
  strat_dir=""
  if [ "${WP_REGENERATE_SCRIPTS:-0}" != "1" ]; then
    for cand in "${WP_SCRIPTS_SRC}/${stem}" "${WP_SCRIPTS_SRC}/script"; do
      if [ -d "${cand}" ] && [ -n "$(find "${cand}" -type f -name '*.json' 2>/dev/null | head -n 1)" ]; then
        strat_dir="${cand}"
        break
      fi
    done
  fi

  tu_start="$(python3 -c 'import time; print(time.monotonic())')"
  tu_rc=0
  if [ -n "${strat_dir}" ]; then
    cp -r "${strat_dir}/." "${tu_sess}/"
    chmod -R u+w "${tu_sess}"
    script_mode="batch_pinned"
    echo "[wp-replay] ${cfile}: Stage 2 batch replay with pinned scripts + ${MAIN_PROVERS}..."
    (
      cd "${C_DIR}"
      timeout -k 10 600 opam exec -- "${FC_BIN}" \
        -cpp-extra-args="${CPP_EXTRA_ARGS}" \
        -wp \
        -wp-rte \
        -wp-share "${WP_SHARE}" \
        -wp-strategy-engine \
        -wp-auto-depth 30 \
        -wp-session "${tu_sess}" \
        -wp-script batch \
        -wp-prover "script,${MAIN_PROVERS}" \
        -wp-timeout "${WP_TIMEOUT}" \
        -wp-cache none \
        -wp-report-json "${tu_json}" \
        "${cfile}" > "${tu_log}" 2>&1
    ) || tu_rc=$?
  elif grep -q "ProofStrategy" "${C_DIR}/${cfile}"; then
    script_mode="two_stage_tip_smt"
    tu_strat_log="${RESULTS_DIR}/${stem}_stage1.log"
    echo "[wp-replay] ${cfile}: Stage 1 declarative Qed strategy (-wp-prover tip)..."
    (
      cd "${C_DIR}"
      timeout -k 10 300 opam exec -- "${FC_BIN}" \
        -cpp-extra-args="${CPP_EXTRA_ARGS}" \
        -wp \
        -wp-rte \
        -wp-share "${WP_SHARE}" \
        -wp-strategy-engine \
        -wp-auto-depth 30 \
        -wp-session "${tu_sess}" \
        -wp-script update \
        -wp-prover tip \
        -wp-cache none \
        "${cfile}" > "${tu_strat_log}" 2>&1
    ) || tu_rc=$?
    if [ "${tu_rc}" -ne 0 ]; then
      echo "[wp-replay] ${cfile} Stage 1 exited with rc=${tu_rc}; log tail:" >&2
      tail -n 35 "${tu_strat_log}" >&2
      exit "${tu_rc}"
    fi
    echo "[wp-replay] ${cfile}: Stage 2 full-TU batch replay (-wp-prover script,${MAIN_PROVERS})..."
    (
      cd "${C_DIR}"
      timeout -k 10 600 opam exec -- "${FC_BIN}" \
        -cpp-extra-args="${CPP_EXTRA_ARGS}" \
        -wp \
        -wp-rte \
        -wp-share "${WP_SHARE}" \
        -wp-strategy-engine \
        -wp-auto-depth 30 \
        -wp-session "${tu_sess}" \
        -wp-script batch \
        -wp-prover "script,${MAIN_PROVERS}" \
        -wp-timeout "${WP_TIMEOUT}" \
        -wp-cache none \
        -wp-report-json "${tu_json}" \
        "${cfile}" > "${tu_log}" 2>&1
    ) || tu_rc=$?
    if [ "${tu_rc}" -eq 0 ] && [ "${WP_SAVE_SCRIPTS:-0}" = "1" ] && [ -d "${tu_sess}/script" ]; then
      mkdir -p "${WP_SCRIPTS_SRC}/${stem}"
      rm -rf "${WP_SCRIPTS_SRC}/${stem}/script"
      cp -r "${tu_sess}/script" "${WP_SCRIPTS_SRC}/${stem}/"
      echo "[wp-replay] Saved deterministic scripts to ${WP_SCRIPTS_SRC}/${stem}/script."
    fi
  else
    script_mode="smt_direct"
    echo "[wp-replay] ${cfile}: Full-TU -wp -wp-rte (-wp-prover ${MAIN_PROVERS} -wp-timeout ${WP_TIMEOUT})..."
    (
      cd "${C_DIR}"
      timeout -k 10 900 opam exec -- "${FC_BIN}" \
        -cpp-extra-args="${CPP_EXTRA_ARGS}" \
        -wp \
        -wp-rte \
        -wp-share "${WP_SHARE}" \
        -wp-par "${WP_PAR}" \
        -wp-prover "${MAIN_PROVERS}" \
        -wp-timeout "${WP_TIMEOUT}" \
        -wp-cache none \
        -wp-report-json "${tu_json}" \
        "${cfile}" > "${tu_log}" 2>&1
    ) || tu_rc=$?
  fi
  tu_end="$(python3 -c 'import time; print(time.monotonic())')"

  if [ "${tu_rc}" -ne 0 ]; then
    echo "[wp-replay] ${FC_BIN} on ${cfile} exited with rc=${tu_rc}; log tail:" >&2
    tail -n 40 "${tu_log}" >&2
    exit "${tu_rc}"
  fi

  tu_smoke_log="${RESULTS_DIR}/${stem}_smoke.log"
  tu_smoke_json="${RESULTS_DIR}/${stem}_smoke.json"
  smoke_start="$(python3 -c 'import time; print(time.monotonic())')"
  if [ "${SMOKE_ENABLED}" = "1" ]; then
    echo "[wp-replay] ${cfile}: Isolated -wp-smoke-tests vacuity pass..."
    smoke_rc=0
    (
      cd "${C_DIR}"
      timeout -k 10 900 opam exec -- "${FC_BIN}" \
        -cpp-extra-args="${CPP_EXTRA_ARGS}" \
        -wp \
        -wp-rte \
        -wp-share "${WP_SHARE}" \
        -wp-smoke-tests \
        -wp-smoke-timeout "${SMOKE_TIMEOUT}" \
        -wp-par "${WP_PAR}" \
        -wp-prop="${SMOKE_ONLY_PROP}" \
        -wp-prover "${SMOKE_PROVERS}" \
        -wp-cache none \
        -wp-report-json "${tu_smoke_json}" \
        "${cfile}" > "${tu_smoke_log}" 2>&1
    ) || smoke_rc=$?
    if [ "${smoke_rc}" -ne 0 ]; then
      echo "[wp-replay] ${cfile} smoke-tests exited with rc=${smoke_rc}; log tail:" >&2
      tail -n 40 "${tu_smoke_log}" >&2
      exit "${smoke_rc}"
    fi
  else
    printf '[]\n' > "${tu_smoke_json}"
    : > "${tu_smoke_log}"
  fi
  smoke_end="$(python3 -c 'import time; print(time.monotonic())')"

  printf '%s %s %s %s %s %s\n' "${cfile}" "${script_mode}" "${tu_start}" "${tu_end}" "${smoke_start}" "${smoke_end}" > "${tu_meta}"
done

TOTAL_END_TS="$(python3 -c 'import time; print(time.monotonic())')"

python3 - "${OUT_JSON}" "${RESULTS_DIR}" "${C_DIR}" "${FC_BIN}" "${CANONICAL_MLW_COUNT}" "${SMOKE_ENABLED}" "${STRICT_HARDENING}" "${TOTAL_START_TS}" "${TOTAL_END_TS}" "${CORE_FILES[@]}" <<'PY'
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
total_elapsed = round(float(sys.argv[9]) - float(sys.argv[8]), 3)
core_files = sys.argv[10:]

WP_UNSOUND_RE = re.compile(
    r"might be unsound|not yet supported \(skipped\)|Missing RTE guards|annot:missing-spec"
    r"|interpreted as reads nothing|using unguarded behavior assigns"
    r"|using complete behaviors assigns|Memory model hypotheses for function"
    r"|Missing assigns clause|No goal generated|Missing terminates clause|No terminates clause"
)
ACSL_AXIOM_RE = re.compile(r"\b(axiom|axiomatic)\b")

# Scan all c/*.[ch] files (both /*@ ... */ and //@) for ACSL axiom/axiomatic
acsl_axiom_hits: list[str] = []
for src_path in sorted(list(c_dir.glob("*.c")) + list(c_dir.glob("*.h"))):
    text = src_path.read_text(encoding="utf-8")
    for m in re.finditer(r"/\*@(.*?)\*/", text, re.DOTALL):
        body = m.group(1)
        if ACSL_AXIOM_RE.search(body):
            acsl_axiom_hits.append(f"{src_path.name}: block ACSL contains axiom/axiomatic")
    for lineno, line in enumerate(text.splitlines(), 1):
        idx = line.find("//@")
        if idx != -1 and ACSL_AXIOM_RE.search(line[idx + 3 :]):
            acsl_axiom_hits.append(f"{src_path.name}:{lineno}: line ACSL contains axiom/axiomatic")

def extract_non_ghost_functions(src_path: pathlib.Path) -> list[str]:
    text = src_path.read_text(encoding="utf-8")
    # Strip /* ... */ (including /*@ ... */ and /*@ ghost ... */) and //... comments
    no_comments = re.sub(r"/\*.*?\*/", " ", text, flags=re.DOTALL)
    no_comments = re.sub(r"//[^\n]*", " ", no_comments)
    fn_re = re.compile(
        r"^(?:static\s+)?(?:inline\s+)?"
        r"(?:void|int|uint8_t|uint16_t|uint32_t|uint64_t|size_t)\s+"
        r"([A-Za-z_][A-Za-z0-9_]*)\s*\(",
        re.MULTILINE,
    )
    return sorted(set(fn_re.findall(no_comments)))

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

tu_reports = []
total_goals_json = 0
total_valid_json = 0
total_non_valid_json = 0
total_log_proved = 0
total_log_total = 0
agg_verdicts: dict[str, int] = {}
agg_provers: dict[str, int] = {}
all_non_valid = []
all_unsound: list[str] = []
all_missing_fn_goals: list[str] = []
total_smoke_goals = 0
total_smoke_passed = 0
total_smoke_failed = 0
total_smoke_elapsed = 0.0
all_smoke_failed: list[str] = []
overall_ok = len(acsl_axiom_hits) == 0

for cfile in core_files:
    stem = cfile[:-2]
    raw_json_path = results_dir / f"{stem}.json"
    log_text = (results_dir / f"{stem}.log").read_text(encoding="utf-8", errors="replace")
    stage1_log_path = results_dir / f"{stem}_stage1.log"
    stage1_text = stage1_log_path.read_text(encoding="utf-8", errors="replace") if stage1_log_path.is_file() else ""
    smoke_json_path = results_dir / f"{stem}_smoke.json"
    smoke_log_path = results_dir / f"{stem}_smoke.log"
    smoke_log_text = smoke_log_path.read_text(encoding="utf-8", errors="replace") if smoke_log_path.is_file() else ""
    meta_parts = (results_dir / f"{stem}.meta").read_text(encoding="utf-8").strip().split()
    script_mode = meta_parts[1]
    tu_elapsed = round(float(meta_parts[3]) - float(meta_parts[2]), 3)
    tu_smoke_elapsed = round(float(meta_parts[5]) - float(meta_parts[4]), 3)
    tu_unsound = scan_unsound(stage1_text + "\n" + log_text + "\n" + smoke_log_text)

    if not raw_json_path.is_file():
        raise SystemExit(f"WP did not produce JSON report for {cfile}.\nLog tail:\n{log_text[-2000:]}")

    raw = json.loads(raw_json_path.read_text(encoding="utf-8"))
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
            non_valid.append({"file": cfile, "goal": gid_str, "verdict": verdict, "prover": prover_str})

    defined_non_ghost_fns = extract_non_ghost_functions(c_dir / cfile)
    missing_fn_goals: list[str] = []
    for fn in defined_non_ghost_fns:
        in_json = fn in goal_fcts or any(f"typed_{fn}_" in str(g.get("goal") or "") for g in goals)
        in_log = f"typed_{fn}_" in log_text or f"Function {fn}" in log_text
        if not (in_json or in_log):
            missing_fn_goals.append(f"{cfile}:{fn}")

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

    tu_smoke_total = 0
    tu_smoke_passed = 0
    tu_smoke_failed = 0
    tu_smoke_failed_list: list[str] = []
    tu_smoke_status = "skipped"
    if smoke_enabled:
        sraw = json.loads(smoke_json_path.read_text(encoding="utf-8")) if smoke_json_path.is_file() else []
        sitems = sraw if isinstance(sraw, list) else list(sraw.values()) if isinstance(sraw, dict) else []
        for sg in sitems:
            if not isinstance(sg, dict) or not sg.get("smoke", False):
                continue
            tu_smoke_total += 1
            if sg.get("passed", False) is True and int(sg.get("failed", 0) or 0) == 0:
                tu_smoke_passed += 1
            else:
                tu_smoke_failed += 1
                tu_smoke_failed_list.append(f"{cfile}:{sg.get('goal') or sg.get('property') or 'unknown'}")
        log_smoke_failed = "Failed smoke-test" in smoke_log_text or "(Doomed)" in smoke_log_text
        if tu_smoke_total > 0 and tu_smoke_failed == 0 and not log_smoke_failed:
            tu_smoke_status = "passed"
        else:
            tu_smoke_status = "failed"

    tu_goals_ok = (
        len(goals) > 0
        and len(non_valid) == 0
        and log_proved is not None
        and log_total is not None
        and log_proved == log_total
        and exact_accounting_ok
        and len(missing_fn_goals) == 0
        and z3_4133_goals == 0
        and z3_any_goals == 0
    )
    tu_hardening_ok = len(tu_unsound) == 0 and (not smoke_enabled or tu_smoke_status == "passed")
    tu_ok = tu_goals_ok and (tu_hardening_ok if strict_hardening else True)
    if not tu_ok:
        overall_ok = False

    total_goals_json += len(goals)
    total_valid_json += len(goals) - len(non_valid)
    total_non_valid_json += len(non_valid)
    if log_proved is not None and log_total is not None:
        total_log_proved += log_proved
        total_log_total += log_total
    for k, v in verdict_counts.items():
        agg_verdicts[k] = agg_verdicts.get(k, 0) + v
    for k, v in prover_counts.items():
        agg_provers[k] = agg_provers.get(k, 0) + v
    all_non_valid.extend(non_valid)
    all_unsound.extend(f"{cfile}: {u}" for u in tu_unsound)
    all_missing_fn_goals.extend(missing_fn_goals)
    total_smoke_goals += tu_smoke_total
    total_smoke_passed += tu_smoke_passed
    total_smoke_failed += tu_smoke_failed
    total_smoke_elapsed = round(total_smoke_elapsed + tu_smoke_elapsed, 3)
    all_smoke_failed.extend(tu_smoke_failed_list)

    tu_reports.append(
        {
            "file": f"c/{cfile}",
            "script_mode": script_mode,
            "status": "passed" if tu_ok else "failed",
            "goals_total_json": len(goals),
            "goals_valid_json": len(goals) - len(non_valid),
            "goals_non_valid_json": len(non_valid),
            "log_proved": log_proved,
            "log_total": log_total,
            "exact_goal_accounting_ok": exact_accounting_ok,
            "non_ghost_functions_count": len(defined_non_ghost_fns),
            "missing_function_goals": missing_fn_goals,
            "z3_4133_goals": z3_4133_goals,
            "verdict_counts": verdict_counts,
            "prover_counts": prover_counts,
            "non_valid_goals": non_valid[:10],
            "unsound_diagnostic_count": len(tu_unsound),
            "unsound_diagnostics": tu_unsound[:10],
            "smoke_tests": {
                "enabled": smoke_enabled,
                "status": tu_smoke_status,
                "smoke_goals_total": tu_smoke_total,
                "smoke_goals_passed": tu_smoke_passed,
                "smoke_goals_failed": tu_smoke_failed,
                "failed_goals": tu_smoke_failed_list[:10],
                "elapsed_seconds": tu_smoke_elapsed,
            },
            "elapsed_seconds": tu_elapsed,
        }
    )
    print(
        f"[wp-replay] {cfile}: status={'passed' if tu_ok else 'failed'} "
        f"json={len(goals) - len(non_valid)}/{len(goals)} log={log_proved}/{log_total} "
        f"exact_acct={exact_accounting_ok} fns={len(defined_non_ghost_fns)} missing_fns={len(missing_fn_goals)} "
        f"z3_4133={z3_4133_goals} unsound={len(tu_unsound)} smoke={tu_smoke_passed}/{tu_smoke_total}({tu_smoke_status}) ({tu_elapsed}s)"
    )

agg_smoke_status = "skipped"
if smoke_enabled:
    agg_smoke_status = (
        "passed"
        if (
            total_smoke_goals > 0
            and total_smoke_failed == 0
            and all(r["smoke_tests"]["status"] == "passed" for r in tu_reports)
        )
        else "failed"
    )

total_z3_4133_goals = sum(r["z3_4133_goals"] for r in tu_reports)
report = {
    "tool": fc_bin,
    "frama_c_version": fc_ver,
    "canonical_mlw_overlaid": mlw_count,
    "status": "passed" if overall_ok else "failed",
    "translation_units_total": len(core_files),
    "translation_units_passed": sum(1 for r in tu_reports if r["status"] == "passed"),
    "goals_total_json": total_goals_json,
    "goals_valid_json": total_valid_json,
    "goals_non_valid_json": total_non_valid_json,
    "log_proved": total_log_proved,
    "log_total": total_log_total,
    "exact_goal_accounting_ok": all(r["exact_goal_accounting_ok"] for r in tu_reports),
    "z3_4133_goals": total_z3_4133_goals,
    "acsl_axiom_hits": acsl_axiom_hits,
    "missing_function_goals": all_missing_fn_goals,
    "verdict_counts": agg_verdicts,
    "prover_counts": agg_provers,
    "non_valid_goals": all_non_valid[:20],
    "unsound_diagnostic_count": len(all_unsound),
    "unsound_diagnostics": all_unsound[:20],
    "smoke_tests": {
        "enabled": smoke_enabled,
        "status": agg_smoke_status,
        "smoke_goals_total": total_smoke_goals,
        "smoke_goals_passed": total_smoke_passed,
        "smoke_goals_failed": total_smoke_failed,
        "failed_goals": all_smoke_failed[:20],
        "elapsed_seconds": total_smoke_elapsed,
    },
    "hardening_audit": {
        "strict_mode": strict_hardening,
        "diagnostics_clean": len(all_unsound) == 0,
        "smoke_clean": (not smoke_enabled) or (agg_smoke_status == "passed"),
        "zero_z3_4133": total_z3_4133_goals == 0,
        "zero_acsl_axioms": len(acsl_axiom_hits) == 0,
        "all_non_ghost_functions_have_goals": len(all_missing_fn_goals) == 0,
    },
    "elapsed_seconds": total_elapsed,
    "translation_units": tu_reports,
}
out_json.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

print(
    f"[wp-replay] TOTAL ({fc_bin}): status={report['status']} "
    f"json={total_valid_json}/{total_goals_json} log={total_log_proved}/{total_log_total} "
    f"z3_4133={total_z3_4133_goals} unsound={len(all_unsound)} smoke={total_smoke_passed}/{total_smoke_goals}({agg_smoke_status}) ({total_elapsed}s)"
)
print(f"[wp-replay] Provers: {agg_provers}")
if not overall_ok:
    if acsl_axiom_hits:
        print(f"[wp-replay] ACSL axiom hits: {acsl_axiom_hits[:10]}", file=sys.stderr)
    if all_missing_fn_goals:
        print(f"[wp-replay] Non-ghost functions without WP goals: {all_missing_fn_goals[:10]}", file=sys.stderr)
    if all_non_valid:
        print(f"[wp-replay] Non-valid goals: {all_non_valid[:10]}", file=sys.stderr)
    if all_unsound:
        print(f"[wp-replay] Unsound WP diagnostics: {all_unsound[:10]}", file=sys.stderr)
    if smoke_enabled and agg_smoke_status != "passed":
        print(f"[wp-replay] Smoke-test failures: {all_smoke_failed[:10]}", file=sys.stderr)
    raise SystemExit(1)
PY
