#!/usr/bin/env bash
# Offline Frama-C WP + RTE verification & deterministic replay for aes128-case-study/c/aes128.c.
# Uses canonical Rocq-proved frama_c_wp/*.mlw theories staged into a temporary -wp-share
# directory, runs -wp -wp-rte with Alt-Ergo, CVC5, Z3, and declarative WP strategies /
# batch proof scripts, parses actual per-goal verdicts from -wp-report-json (never trusting
# exit codes alone), and writes reports/wp_replay_report.json.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CASE_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
C_DIR="${CASE_DIR}/c"
OUT_JSON="${1:-${CASE_DIR}/reports/wp_replay_report.json}"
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

WORK_DIR="$(mktemp -d /tmp/aes128-wp-replay.XXXXXX)"
trap 'rm -rf "${WORK_DIR}"' EXIT

# Stage a clean WP share directory overlaid with canonical Rocq-proved .mlw theories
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
  echo "[wp-replay] WARNING: canonical_mlw directory not found; using image default WP share." >&2
fi

SESSION_DIR="${WORK_DIR}/wp_session"
WP_SCRIPTS_SRC="${CASE_DIR}/wp_scripts"
CT_STRAT_FCTS="aes_gf_inv_ct,aes_sbox_ct,aes_inv_sbox_ct"
WP_LOG="${WORK_DIR}/wp.log"
WP_STRAT_LOG="${WORK_DIR}/wp_strat.log"
WP_RAW_JSON="${WORK_DIR}/wp_raw.json"

START_TS="$(python3 -c 'import time; print(time.monotonic())')"

if [ -d "${WP_SCRIPTS_SRC}/script" ] && [ "${WP_REGENERATE_SCRIPTS:-0}" != "1" ]; then
  cp -r "${WP_SCRIPTS_SRC}" "${SESSION_DIR}"
  chmod -R u+w "${SESSION_DIR}"
  WP_SCRIPT_MODE="batch_pinned"
  echo "[wp-replay] Replaying pinned deterministic scripts in batch mode from wp_scripts/..."
else
  mkdir -p "${SESSION_DIR}"
  WP_SCRIPT_MODE="batch_generated"
  echo "[wp-replay] Stage 1: Running declarative Qed strategies (-wp-prover tip) on ${CT_STRAT_FCTS}..."
  STRAT_RC=0
  (
    cd "${C_DIR}"
    timeout -k 10 120 opam exec -- "${FC_BIN}" \
      -wp \
      -wp-rte \
      -wp-share "${WP_SHARE}" \
      -wp-strategy-engine \
      -wp-auto-depth 30 \
      -wp-fct "${CT_STRAT_FCTS}" \
      -wp-session "${SESSION_DIR}" \
      -wp-script update \
      -wp-prover tip \
      -wp-cache none \
      aes128.c > "${WP_STRAT_LOG}" 2>&1
  ) || STRAT_RC=$?
  if [ "${STRAT_RC}" -ne 0 ]; then
    echo "[wp-replay] Stage 1 (${CT_STRAT_FCTS}) exited with rc=${STRAT_RC}; log tail:" >&2
    tail -n 30 "${WP_STRAT_LOG}" >&2
    exit "${STRAT_RC}"
  fi
  grep -E "Proved goals:|Script:" "${WP_STRAT_LOG}" || true
fi

echo "[wp-replay] Stage 2: Full-file batch replay (-wp -wp-rte -wp-script batch -wp-prover script,alt-ergo,z3,cvc5) on aes128.c..."
WP_RC=0
(
  cd "${C_DIR}"
  timeout -k 10 180 opam exec -- "${FC_BIN}" \
    -wp \
    -wp-rte \
    -wp-share "${WP_SHARE}" \
    -wp-strategy-engine \
    -wp-auto-depth 30 \
    -wp-session "${SESSION_DIR}" \
    -wp-script batch \
    -wp-prover script,alt-ergo,z3,cvc5 \
    -wp-timeout 15 \
    -wp-cache none \
    -wp-report-json "${WP_RAW_JSON}" \
    aes128.c > "${WP_LOG}" 2>&1
) || WP_RC=$?
END_TS="$(python3 -c 'import time; print(time.monotonic())')"
if [ "${WP_RC}" -ne 0 ]; then
  echo "[wp-replay] ${FC_BIN} exited with rc=${WP_RC}; log tail:" >&2
  tail -n 35 "${WP_LOG}" >&2
  exit "${WP_RC}"
fi

if [ "${WP_SAVE_SCRIPTS:-0}" = "1" ] && [ -d "${SESSION_DIR}/script" ]; then
  rm -rf "${WP_SCRIPTS_SRC}"
  mkdir -p "${WP_SCRIPTS_SRC}"
  cp -r "${SESSION_DIR}/script" "${WP_SCRIPTS_SRC}/"
  echo "[wp-replay] Saved deterministic scripts to ${WP_SCRIPTS_SRC}/script."
fi

python3 - "${OUT_JSON}" "${WP_RAW_JSON}" "${WP_LOG}" "${FC_BIN}" "${WP_SCRIPT_MODE}" "${CANONICAL_MLW_COUNT}" "${START_TS}" "${END_TS}" <<'PY'
import json, pathlib, re, subprocess, sys

out_json = pathlib.Path(sys.argv[1])
raw_json_path = pathlib.Path(sys.argv[2])
wp_log_text = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8", errors="replace")
fc_bin = sys.argv[4]
script_mode = sys.argv[5]
mlw_count = int(sys.argv[6])
elapsed_s = round(float(sys.argv[8]) - float(sys.argv[7]), 3)

if not raw_json_path.is_file():
    raise SystemExit(f"WP did not produce JSON report at {raw_json_path}.\nLog tail:\n{wp_log_text[-2000:]}")

raw = json.loads(raw_json_path.read_text(encoding="utf-8"))

# Frama-C 35.0 -wp-report-json schema can be a list of goal dicts or dict of goal -> info.
goals = []
if isinstance(raw, list):
    for item in raw:
        goals.append(item)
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
        non_valid.append({"goal": g.get("goal"), "verdict": verdict, "prover": prover_str})

# Also parse summary line and per-prover counts from WP log as a cross-check
m_proved = re.search(r"Proved goals:\s*(\d+)\s*/\s*(\d+)", wp_log_text)
log_proved = int(m_proved.group(1)) if m_proved else None
log_total = int(m_proved.group(2)) if m_proved else None
log_prover_counts: dict[str, int] = {}
if m_proved:
    tail = wp_log_text[m_proved.end() :]
    for ln in tail.splitlines():
        m_p = re.match(r"^\s{2}([A-Za-z0-9._ -]+?):\s+(\d+)\b", ln)
        if m_p:
            log_prover_counts[m_p.group(1).strip()] = int(m_p.group(2))
if log_prover_counts:
    prover_counts = log_prover_counts

fc_ver = subprocess.check_output(
    ["opam", "exec", "--", fc_bin, "-version"], text=True
).splitlines()[0].strip()

status = "passed"
if len(goals) == 0:
    status = "failed"
if non_valid:
    status = "failed"
if log_proved is not None and log_total is not None and log_proved != log_total:
    status = "failed"

report = {
    "tool": fc_bin,
    "frama_c_version": fc_ver,
    "canonical_mlw_overlaid": mlw_count,
    "script_mode": script_mode,
    "status": status,
    "goals_total_json": len(goals),
    "goals_valid_json": len(goals) - len(non_valid),
    "goals_non_valid_json": len(non_valid),
    "log_proved": log_proved,
    "log_total": log_total,
    "verdict_counts": verdict_counts,
    "prover_counts": prover_counts,
    "non_valid_goals": non_valid[:20],
    "elapsed_seconds": elapsed_s,
}
out_json.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

print(
    f"[wp-replay] {fc_bin}: status={status} json={report['goals_valid_json']}/{report['goals_total_json']} "
    f"log={log_proved}/{log_total} ({elapsed_s}s)"
)
print(f"[wp-replay] Provers: {prover_counts}")
if status != "passed":
    print(f"[wp-replay] Non-valid goals: {non_valid[:10]}", file=sys.stderr)
    raise SystemExit(1)
PY
