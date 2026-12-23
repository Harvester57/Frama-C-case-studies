#!/usr/bin/env bash
# Offline Frama-C WP + RTE verification & deterministic replay across all 4 core
# CCSDS 355.0-B-2 SDLS + CCSDS 355.1-B-1 SDLS-EP ISO C99 translation units:
#   - c/sdls_sa.c
#   - c/sdls_frame.c
#   - c/sdls_ep.c
#   - c/sdls_link.c
#
# Composes read-only sibling headers (-I${AES256_GCM_C_DIR} -I${CCSDS_RS255_C_DIR}),
# overlays all 12 canonical Rocq-proved frama_c_wp/*.mlw theories into a writable
# temporary -wp-share directory (fail-closed if != 12), runs full-TU -wp -wp-rte
# with Alt-Ergo, Z3, and CVC5 (-wp-cache none), cross-checks -wp-report-json
# against `Proved goals: N / N`, fails closed on any WP_UNSOUND diagnostic, runs
# an isolated -wp-smoke-tests vacuity pass (-wp-prover alt-ergo,cvc5), and writes
# reports/wp_replay_report.json (or --out <path>).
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

# Locate sibling verified case-study C header directories (fail closed if missing)
AES256_GCM_C_DIR="${AES256_GCM_C_DIR:-}"
if [ -z "${AES256_GCM_C_DIR}" ]; then
  if [ -d "${CASE_DIR}/../aes256-gcm-case-study/c" ]; then
    AES256_GCM_C_DIR="$(cd "${CASE_DIR}/../aes256-gcm-case-study/c" && pwd)"
  elif [ -d "/tmp/work/aes256-gcm-case-study/c" ]; then
    AES256_GCM_C_DIR="/tmp/work/aes256-gcm-case-study/c"
  fi
fi
if [ -z "${AES256_GCM_C_DIR}" ] || [ ! -f "${AES256_GCM_C_DIR}/aes256_gcm_spec.h" ] || [ ! -f "${AES256_GCM_C_DIR}/aes256_gcm_types.h" ]; then
  echo "[wp-replay] ERROR: aes256-gcm-case-study/c directory (with aes256_gcm_spec.h) not found; refusing WP replay." >&2
  exit 1
fi

CCSDS_RS255_C_DIR="${CCSDS_RS255_C_DIR:-}"
if [ -z "${CCSDS_RS255_C_DIR}" ]; then
  if [ -d "${CASE_DIR}/../ccsds-rs255-case-study/c" ]; then
    CCSDS_RS255_C_DIR="$(cd "${CASE_DIR}/../ccsds-rs255-case-study/c" && pwd)"
  elif [ -d "/tmp/work/ccsds-rs255-case-study/c" ]; then
    CCSDS_RS255_C_DIR="/tmp/work/ccsds-rs255-case-study/c"
  fi
fi
if [ -z "${CCSDS_RS255_C_DIR}" ] || [ ! -f "${CCSDS_RS255_C_DIR}/ccsds_packet_spec.h" ] || [ ! -f "${CCSDS_RS255_C_DIR}/ccsds_rs255_types.h" ]; then
  echo "[wp-replay] ERROR: ccsds-rs255-case-study/c directory (with ccsds_packet_spec.h) not found; refusing WP replay." >&2
  exit 1
fi

echo "[wp-replay] Using AES256_GCM_C_DIR=${AES256_GCM_C_DIR}"
echo "[wp-replay] Using CCSDS_RS255_C_DIR=${CCSDS_RS255_C_DIR}"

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

WORK_DIR="$(mktemp -d /tmp/ccsds-sdls-ep-wp-replay.XXXXXX)"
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
  sdls_sa.c
  sdls_frame.c
  sdls_ep.c
  sdls_link.c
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
WP_TIMEOUT="${WP_TIMEOUT:-20}"
WP_PAR="${WP_PAR:-8}"
# Stage 3 (-wp-smoke-tests) uses Alt-Ergo + CVC5 because Z3 4.13.3 in the
# offline containers has a confirmed refutational soundness bug on satisfiable
# quantified nonlinear preconditions (fixed upstream in Z3 5.5.0).
SMOKE_PROVERS="${WP_SMOKE_PROVERS:-alt-ergo,cvc5}"
CPP_EXTRA_ARGS="-I${AES256_GCM_C_DIR} -I${CCSDS_RS255_C_DIR}"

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
    echo "[wp-replay] ${cfile}: Stage 2 batch replay with pinned scripts + Alt-Ergo/Z3/CVC5..."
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
        -wp-prover script,alt-ergo,z3,cvc5 \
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
    echo "[wp-replay] ${cfile}: Stage 2 full-TU batch replay (-wp-prover script,alt-ergo,z3,cvc5)..."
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
        -wp-prover script,alt-ergo,z3,cvc5 \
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
    echo "[wp-replay] ${cfile}: Full-TU -wp -wp-rte (-wp-prover alt-ergo,z3,cvc5 -wp-timeout ${WP_TIMEOUT})..."
    (
      cd "${C_DIR}"
      timeout -k 10 600 opam exec -- "${FC_BIN}" \
        -cpp-extra-args="${CPP_EXTRA_ARGS}" \
        -wp \
        -wp-rte \
        -wp-share "${WP_SHARE}" \
        -wp-prover alt-ergo,z3,cvc5 \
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
        -wp-smoke-timeout 2 \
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

python3 - "${OUT_JSON}" "${RESULTS_DIR}" "${FC_BIN}" "${CANONICAL_MLW_COUNT}" "${SMOKE_ENABLED}" "${STRICT_HARDENING}" "${TOTAL_START_TS}" "${TOTAL_END_TS}" "${CORE_FILES[@]}" <<'PY'
import json
import pathlib
import re
import subprocess
import sys

out_json = pathlib.Path(sys.argv[1])
results_dir = pathlib.Path(sys.argv[2])
fc_bin = sys.argv[3]
mlw_count = int(sys.argv[4])
smoke_enabled = sys.argv[5] == "1"
strict_hardening = sys.argv[6] == "1"
total_elapsed = round(float(sys.argv[8]) - float(sys.argv[7]), 3)
core_files = sys.argv[9:]

WP_UNSOUND_RE = re.compile(
    r"might be unsound|not yet supported \(skipped\)|Missing RTE guards|annot:missing-spec"
    r"|interpreted as reads nothing|using unguarded behavior assigns"
    r"|using complete behaviors assigns|Memory model hypotheses for function"
)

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
total_smoke_goals = 0
total_smoke_passed = 0
total_smoke_failed = 0
total_smoke_elapsed = 0.0
all_smoke_failed: list[str] = []
overall_ok = True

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
    tu_unsound = scan_unsound(stage1_text + "\n" + log_text)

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
    for g in goals:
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
            non_valid.append({"file": cfile, "goal": g.get("goal"), "verdict": verdict, "prover": prover_str})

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
        and log_total >= len(goals)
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
        f"unsound={len(tu_unsound)} smoke={tu_smoke_passed}/{tu_smoke_total}({tu_smoke_status}) ({tu_elapsed}s)"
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
    },
    "elapsed_seconds": total_elapsed,
    "translation_units": tu_reports,
}
out_json.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

print(
    f"[wp-replay] TOTAL ({fc_bin}): status={report['status']} "
    f"json={total_valid_json}/{total_goals_json} log={total_log_proved}/{total_log_total} "
    f"unsound={len(all_unsound)} smoke={total_smoke_passed}/{total_smoke_goals}({agg_smoke_status}) ({total_elapsed}s)"
)
print(f"[wp-replay] Provers: {agg_provers}")
if not overall_ok:
    if all_non_valid:
        print(f"[wp-replay] Non-valid goals: {all_non_valid[:10]}", file=sys.stderr)
    if all_unsound:
        print(f"[wp-replay] Unsound WP diagnostics: {all_unsound[:10]}", file=sys.stderr)
    if smoke_enabled and agg_smoke_status != "passed":
        print(f"[wp-replay] Smoke-test failures: {all_smoke_failed[:10]}", file=sys.stderr)
    raise SystemExit(1)
PY
