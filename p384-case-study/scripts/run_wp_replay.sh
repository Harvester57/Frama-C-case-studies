#!/usr/bin/env bash
# Offline Frama-C WP + RTE verification & deterministic replay across all 4 core
# NIST P-384 C99 translation units:
#   - c/p384_field.c
#   - c/p384_scalar.c
#   - c/p384_curve.c
#   - c/p384_ecdsa.c
#
# Uses all 12 canonical Rocq-proved frama_c_wp/*.mlw theories staged into a
# writable temporary -wp-share directory, runs full-TU -wp -wp-rte with
# Alt-Ergo, Z3, and CVC5 (and 2-stage tip -> script,SMT replay if any wp_scripts/
# strategy directory is present), parses actual per-goal verdicts from
# -wp-report-json (handling both JSON list and dict schemas) cross-checked
# against `Proved goals: N / N` in the WP log, fails closed on any non-valid
# goal, and writes reports/wp_replay_report.json.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CASE_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
C_DIR="${CASE_DIR}/c"
OUT_JSON="${1:-${OUT_JSON:-${CASE_DIR}/reports/wp_replay_report.json}}"
mkdir -p "$(dirname "${OUT_JSON}")"

if [ -n "${FRAMA_C_BIN:-}" ]; then
  FC_BIN="${FRAMA_C_BIN}"
elif command -v frama-c-verified >/dev/null 2>&1 || opam exec -- command -v frama-c-verified >/dev/null 2>&1; then
  FC_BIN="frama-c-verified"
else
  FC_BIN="frama-c"
fi

MLW_SRC="${WP_CANONICAL_MLW:-}"
if [ -z "${MLW_SRC}" ]; then
  if [ -d "/tmp/work/wp_mlw/canonical_mlw" ]; then
    MLW_SRC="/tmp/work/wp_mlw/canonical_mlw"
  elif [ -d "${CASE_DIR}/../wp-why3-proofcheck/mlw_sync/canonical_mlw" ]; then
    MLW_SRC="${CASE_DIR}/../wp-why3-proofcheck/mlw_sync/canonical_mlw"
  fi
fi

WORK_DIR="$(mktemp -d /tmp/p384-wp-replay.XXXXXX)"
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
  p384_field.c
  p384_scalar.c
  p384_curve.c
  p384_ecdsa.c
)

WP_SCRIPTS_SRC="${CASE_DIR}/wp_scripts"
RESULTS_DIR="${WORK_DIR}/tu_results"
mkdir -p "${RESULTS_DIR}"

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

  # Detect whether declarative strategy scripts exist for this TU (never mix tip + SMT in one pass)
  strat_dir=""
  for cand in "${WP_SCRIPTS_SRC}/${stem}" "${WP_SCRIPTS_SRC}/script"; do
    if [ -d "${cand}" ] && [ -n "$(find "${cand}" -type f -name '*.json' 2>/dev/null | head -n 1)" ]; then
      strat_dir="${cand}"
      break
    fi
  done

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
        -wp \
        -wp-rte \
        -wp-share "${WP_SHARE}" \
        -wp-strategy-engine \
        -wp-auto-depth 30 \
        -wp-session "${tu_sess}" \
        -wp-script batch \
        -wp-prover script,alt-ergo,z3,cvc5 \
        -wp-timeout 15 \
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
        -wp \
        -wp-rte \
        -wp-share "${WP_SHARE}" \
        -wp-strategy-engine \
        -wp-auto-depth 30 \
        -wp-session "${tu_sess}" \
        -wp-script batch \
        -wp-prover script,alt-ergo,z3,cvc5 \
        -wp-timeout 15 \
        -wp-cache none \
        -wp-report-json "${tu_json}" \
        "${cfile}" > "${tu_log}" 2>&1
    ) || tu_rc=$?
  else
    script_mode="smt_direct"
    echo "[wp-replay] ${cfile}: Full-TU -wp -wp-rte (-wp-prover alt-ergo,z3,cvc5 -wp-timeout 15)..."
    (
      cd "${C_DIR}"
      timeout -k 10 600 opam exec -- "${FC_BIN}" \
        -wp \
        -wp-rte \
        -wp-share "${WP_SHARE}" \
        -wp-prover alt-ergo,z3,cvc5 \
        -wp-timeout 15 \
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

  printf '%s %s %s %s\n' "${cfile}" "${script_mode}" "${tu_start}" "${tu_end}" > "${tu_meta}"
done

TOTAL_END_TS="$(python3 -c 'import time; print(time.monotonic())')"

python3 - "${OUT_JSON}" "${RESULTS_DIR}" "${FC_BIN}" "${CANONICAL_MLW_COUNT}" "${TOTAL_START_TS}" "${TOTAL_END_TS}" "${CORE_FILES[@]}" <<'PY'
import json
import pathlib
import re
import subprocess
import sys

out_json = pathlib.Path(sys.argv[1])
results_dir = pathlib.Path(sys.argv[2])
fc_bin = sys.argv[3]
mlw_count = int(sys.argv[4])
total_elapsed = round(float(sys.argv[6]) - float(sys.argv[5]), 3)
core_files = sys.argv[7:]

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
overall_ok = True

for cfile in core_files:
    stem = cfile[:-2]
    raw_json_path = results_dir / f"{stem}.json"
    log_text = (results_dir / f"{stem}.log").read_text(encoding="utf-8", errors="replace")
    meta_parts = (results_dir / f"{stem}.meta").read_text(encoding="utf-8").strip().split()
    script_mode = meta_parts[1]
    tu_elapsed = round(float(meta_parts[3]) - float(meta_parts[2]), 3)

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

    tu_ok = (
        len(goals) > 0
        and len(non_valid) == 0
        and log_proved is not None
        and log_total is not None
        and log_proved == log_total
        and log_total >= len(goals)
    )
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
            "elapsed_seconds": tu_elapsed,
        }
    )
    print(
        f"[wp-replay] {cfile}: status={'passed' if tu_ok else 'failed'} "
        f"json={len(goals) - len(non_valid)}/{len(goals)} log={log_proved}/{log_total} ({tu_elapsed}s)"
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
    "elapsed_seconds": total_elapsed,
    "translation_units": tu_reports,
}
out_json.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

print(
    f"[wp-replay] TOTAL ({fc_bin}): status={report['status']} "
    f"json={total_valid_json}/{total_goals_json} log={total_log_proved}/{total_log_total} ({total_elapsed}s)"
)
print(f"[wp-replay] Provers: {agg_provers}")
if not overall_ok:
    print(f"[wp-replay] Non-valid goals: {all_non_valid[:10]}", file=sys.stderr)
    raise SystemExit(1)
PY
