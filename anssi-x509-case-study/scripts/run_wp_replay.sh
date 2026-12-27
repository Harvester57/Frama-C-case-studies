#!/usr/bin/env bash
# Offline Frama-C WP + RTE verification & deterministic replay across all 6
# verified ANSSI x509-parser + P-384/SHA-384 PKI bridge ISO C99 translation units
# (passed together):
#   - c/x509-utils.c
#   - c/x509-common.c
#   - c/x509-crl-parser.c
#   - c/x509-cert-parser.c
#   - c/x509-parser.c
#   - c/x509-pki-bridge.c
#
# Auto-discovers read-only sibling C header directories (p384-case-study/c and
# sha3-kdf-case-study/c), overlays all 12 canonical Rocq-proved frama_c_wp/*.mlw
# theories into a writable temporary -wp-share directory (fail-closed if != 12),
# runs strictly isolated -wp -wp-rte -wp-no-init-const (ZERO -eva -> -wp chaining,
# eva_wp_chaining=false) with Alt-Ergo and CVC5 only (0 Z3 4.13.3 goals,
# -wp-cache none), cross-checks -wp-report-json with exact goal accounting against
# `Proved goals: N / N`, extracts every non-ghost C function across all 6 TUs and
# enforces all_non_ghost_functions_have_goals=true (missing_function_goals=[]),
# scans all c/*.[ch] for ACSL axiom/axiomatic, fails closed on any WP_UNSOUND
# diagnostic (including any [wp:unsupported:*], Memory model hypotheses,
# pedantic-assigns, and smoke logs), runs TWO isolated -wp-smoke-tests passes:
#   (a) Full-codebase vacuity pass (-wp-no-smoke-dead-code) across ALL functions
#       in all 6 TUs (dead_spec / dead_call / dead_loop);
#   (b) Public API full smoke pass (including dead_code) across all 9 ANSSI
#       public API entry points plus all public x509-pki-bridge.c functions;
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

P384_C_DIR="$(locate_sibling_c "${P384_C_DIR:-}" "p384-case-study" "p384_ecdsa_spec.h")"
SHA3_C_DIR="$(locate_sibling_c "${SHA3_C_DIR:-}" "sha3-kdf-case-study" "sha384_spec.h")"
CPP_EXTRA_ARGS="-I${P384_C_DIR} -I${SHA3_C_DIR}"
echo "[wp-replay] Using P384_C_DIR=${P384_C_DIR}"
echo "[wp-replay] Using SHA3_C_DIR=${SHA3_C_DIR}"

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
  x509-pki-bridge.c
)

for cfile in "${CORE_FILES[@]}"; do
  if [ ! -f "${C_DIR}/${cfile}" ]; then
    echo "[wp-replay] ERROR: missing source file ${C_DIR}/${cfile}" >&2
    exit 1
  fi
done

RESULTS_DIR="${WORK_DIR}/results"
mkdir -p "${RESULTS_DIR}"
# Full-codebase vacuity pass omits -@terminates so WP visits every function's
# trivial `terminates \true` clause and emits default_requires, dead_assumes,
# dead_call, and dead_loop smoke goals even when -wp-no-smoke-dead-code is set.
SMOKE_VACUITY_PROP="-@lemma,-@requires,-@assigns,-@ensures,-@exits,-@assert,-@invariant,-@variant,-@breaks,-@continues,-@returns,-@complete_behaviors,-@disjoint_behaviors,-@decreases,-@check"
SMOKE_API_ONLY_PROP="-@lemma,-@requires,-@assigns,-@ensures,-@exits,-@assert,-@invariant,-@variant,-@breaks,-@continues,-@returns,-@complete_behaviors,-@disjoint_behaviors,-@terminates,-@decreases,-@check"
DEFAULT_API_SMOKE_FCTS="bufs_differ,parse_boolean,parse_null,parse_integer,parse_non_negative_integer,parse_x509_cert,parse_x509_crl,parse_x509_cert_relaxed,parse_x509_crl_relaxed,x509_p384_parse_canonical_fe,x509_p384_parse_der_int_to_sc,x509_p384_extract_spki_point,x509_p384_verify_tbs_sig,x509_p384_verify_cert_sig,x509_p384_verify_crl_sig"
SMOKE_FCTS="${WP_SMOKE_FCTS:-${DEFAULT_API_SMOKE_FCTS}}"
SMOKE_ENABLED=1
if [ "${WP_SKIP_SMOKE:-0}" = "1" ]; then
  SMOKE_ENABLED=0
fi
STRICT_HARDENING="${WP_STRICT_HARDENING:-1}"
WP_TIMEOUT="${WP_TIMEOUT:-10}"
WP_PAR="${WP_PAR:-8}"
# Main WP proofs and isolated -wp-smoke-tests passes use Alt-Ergo + CVC5 only
# (zero Z3 4.13.3 goals) because Z3 4.13.3 in the offline containers has a
# confirmed refutational soundness bug on satisfiable quantified nonlinear
# formulas (fixed upstream in Z3 5.5.0).
MAIN_PROVERS="${WP_PROVERS:-alt-ergo,cvc5}"
SMOKE_PROVERS="${WP_SMOKE_PROVERS:-alt-ergo,cvc5}"
SMOKE_TIMEOUT="${WP_SMOKE_TIMEOUT:-5}"

MAIN_LOG="${RESULTS_DIR}/main.log"
MAIN_JSON="${RESULTS_DIR}/main.json"
SMOKE_VAC_LOG="${RESULTS_DIR}/smoke_vacuity.log"
SMOKE_VAC_JSON="${RESULTS_DIR}/smoke_vacuity.json"
SMOKE_API_LOG="${RESULTS_DIR}/smoke_api.log"
SMOKE_API_JSON="${RESULTS_DIR}/smoke_api.json"

TOTAL_START_TS="$(python3 -c 'import time; print(time.monotonic())')"
MAIN_START_TS="${TOTAL_START_TS}"

echo "[wp-replay] Running full 6-TU isolated -wp -wp-rte -wp-no-init-const (${FC_BIN}, ${MAIN_PROVERS}, timeout=${WP_TIMEOUT}s, par=${WP_PAR})..."
main_rc=0
(
  cd "${C_DIR}"
  timeout -k 10 3600 opam exec -- "${FC_BIN}" \
    -cpp-extra-args="${CPP_EXTRA_ARGS}" \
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

SMOKE_VAC_START_TS="$(python3 -c 'import time; print(time.monotonic())')"
if [ "${SMOKE_ENABLED}" = "1" ]; then
  echo "[wp-replay] Running Pass (a): full-codebase -wp-smoke-tests -wp-no-smoke-dead-code across all 6 TUs (${SMOKE_PROVERS}, timeout=${SMOKE_TIMEOUT}s)..."
  smoke_vac_rc=0
  (
    cd "${C_DIR}"
    timeout -k 10 1800 opam exec -- "${FC_BIN}" \
      -cpp-extra-args="${CPP_EXTRA_ARGS}" \
      -wp \
      -wp-rte \
      -wp-no-init-const \
      -wp-share "${WP_SHARE}" \
      -wp-smoke-tests \
      -wp-no-smoke-dead-code \
      -wp-smoke-timeout "${SMOKE_TIMEOUT}" \
      -wp-par "${WP_PAR}" \
      -wp-prop="${SMOKE_VACUITY_PROP}" \
      -wp-prover "${SMOKE_PROVERS}" \
      -wp-cache none \
      -wp-report-json "${SMOKE_VAC_JSON}" \
      "${CORE_FILES[@]}" > "${SMOKE_VAC_LOG}" 2>&1
  ) || smoke_vac_rc=$?
  if [ "${smoke_vac_rc}" -ne 0 ]; then
    echo "[wp-replay] full-codebase vacuity smoke-tests exited with rc=${smoke_vac_rc}; log tail:" >&2
    tail -n 40 "${SMOKE_VAC_LOG}" >&2
    exit "${smoke_vac_rc}"
  fi
else
  printf '[]\n' > "${SMOKE_VAC_JSON}"
  : > "${SMOKE_VAC_LOG}"
fi
SMOKE_VAC_END_TS="$(python3 -c 'import time; print(time.monotonic())')"

SMOKE_API_START_TS="${SMOKE_VAC_END_TS}"
if [ "${SMOKE_ENABLED}" = "1" ]; then
  echo "[wp-replay] Running Pass (b): public API full -wp-smoke-tests (including dead_code) (${SMOKE_PROVERS}, timeout=${SMOKE_TIMEOUT}s)..."
  smoke_api_rc=0
  (
    cd "${C_DIR}"
    timeout -k 10 1200 opam exec -- "${FC_BIN}" \
      -cpp-extra-args="${CPP_EXTRA_ARGS}" \
      -wp \
      -wp-rte \
      -wp-no-init-const \
      -wp-share "${WP_SHARE}" \
      -wp-fct "${SMOKE_FCTS}" \
      -wp-smoke-tests \
      -wp-smoke-timeout "${SMOKE_TIMEOUT}" \
      -wp-par "${WP_PAR}" \
      -wp-prop="${SMOKE_API_ONLY_PROP}" \
      -wp-prover "${SMOKE_PROVERS}" \
      -wp-cache none \
      -wp-report-json "${SMOKE_API_JSON}" \
      "${CORE_FILES[@]}" > "${SMOKE_API_LOG}" 2>&1
  ) || smoke_api_rc=$?
  if [ "${smoke_api_rc}" -ne 0 ]; then
    echo "[wp-replay] public API smoke-tests exited with rc=${smoke_api_rc}; log tail:" >&2
    tail -n 40 "${SMOKE_API_LOG}" >&2
    exit "${smoke_api_rc}"
  fi
else
  printf '[]\n' > "${SMOKE_API_JSON}"
  : > "${SMOKE_API_LOG}"
fi
SMOKE_API_END_TS="$(python3 -c 'import time; print(time.monotonic())')"
TOTAL_END_TS="${SMOKE_API_END_TS}"

python3 - "${OUT_JSON}" "${RESULTS_DIR}" "${C_DIR}" "${P384_C_DIR}" "${SHA3_C_DIR}" "${FC_BIN}" "${CANONICAL_MLW_COUNT}" "${SMOKE_ENABLED}" "${STRICT_HARDENING}" "${MAIN_START_TS}" "${MAIN_END_TS}" "${SMOKE_VAC_START_TS}" "${SMOKE_VAC_END_TS}" "${SMOKE_API_START_TS}" "${SMOKE_API_END_TS}" "${TOTAL_START_TS}" "${TOTAL_END_TS}" "${SMOKE_FCTS}" "${CORE_FILES[@]}" <<'PY'
import json
import pathlib
import re
import subprocess
import sys

out_json = pathlib.Path(sys.argv[1])
results_dir = pathlib.Path(sys.argv[2])
c_dir = pathlib.Path(sys.argv[3])
p384_c_dir = pathlib.Path(sys.argv[4])
sha3_c_dir = pathlib.Path(sys.argv[5])
fc_bin = sys.argv[6]
mlw_count = int(sys.argv[7])
smoke_enabled = sys.argv[8] == "1"
strict_hardening = sys.argv[9] == "1"
main_elapsed = round(float(sys.argv[11]) - float(sys.argv[10]), 3)
smoke_vac_elapsed = round(float(sys.argv[13]) - float(sys.argv[12]), 3)
smoke_api_elapsed = round(float(sys.argv[15]) - float(sys.argv[14]), 3)
smoke_total_elapsed = round(smoke_vac_elapsed + smoke_api_elapsed, 3)
total_elapsed = round(float(sys.argv[17]) - float(sys.argv[16]), 3)
smoke_fcts = [f for f in sys.argv[18].split(",") if f]
core_files = sys.argv[19:]

WP_UNSOUND_RE = re.compile(
    r"unsupported:|pedantic-assigns|might be unsound|not yet supported"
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


def extract_non_ghost_functions(cfile: str) -> list[str]:
    """Extract all non-ghost top-level C function definitions active under -D__FRAMAC__."""
    pp = subprocess.check_output(
        ["gcc", "-E", "-D__FRAMAC__", f"-I{c_dir}", f"-I{p384_c_dir}", f"-I{sha3_c_dir}", str(c_dir / cfile)],
        text=True,
    )
    kept: list[str] = []
    cur_file = ""
    for line in pp.splitlines():
        if line.startswith("# "):
            m = re.match(r'^#\s+\d+\s+"([^"]+)"', line)
            if m:
                cur_file = m.group(1)
            continue
        if pathlib.Path(cur_file).name == cfile:
            kept.append(line)
    src = "\n".join(kept)
    fns: list[str] = []
    depth = 0
    buf: list[str] = []
    in_str = False
    in_chr = False
    esc = False
    for ch in src:
        if esc:
            if depth == 0:
                buf.append(ch)
            esc = False
            continue
        if in_str:
            if ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
            if depth == 0:
                buf.append(ch)
            continue
        if in_chr:
            if ch == "\\":
                esc = True
            elif ch == "'":
                in_chr = False
            if depth == 0:
                buf.append(ch)
            continue
        if ch == '"':
            in_str = True
            if depth == 0:
                buf.append(ch)
        elif ch == "'":
            in_chr = True
            if depth == 0:
                buf.append(ch)
        elif ch == "{":
            if depth == 0:
                header = "".join(buf).rsplit(";", 1)[-1].strip()
                # Walk backwards past balanced parameter list '(...)'
                if header.endswith(")"):
                    pdepth = 0
                    idx = len(header) - 1
                    while idx >= 0:
                        if header[idx] == ")":
                            pdepth += 1
                        elif header[idx] == "(":
                            pdepth -= 1
                            if pdepth == 0:
                                break
                        idx -= 1
                    if idx > 0 and pdepth == 0:
                        before = header[:idx].rstrip()
                        m_name = re.search(r"([A-Za-z_][A-Za-z0-9_]*)$", before)
                        if m_name:
                            name = m_name.group(1)
                            prefix = before[: m_name.start()].strip()
                            if (
                                prefix
                                and not re.search(r"\b(?:struct|union|enum|typedef)\s*$", prefix)
                                and "=" not in prefix
                                and name not in ("if", "while", "for", "switch", "return", "else")
                            ):
                                fns.append(name)
                buf.clear()
            depth += 1
        elif ch == "}":
            depth = max(0, depth - 1)
            if depth == 0:
                buf.clear()
        elif depth == 0:
            buf.append(ch)
    return sorted(set(fns))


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


def parse_smoke_pass(json_path: pathlib.Path, log_text: str) -> dict[str, object]:
    sraw = json.loads(json_path.read_text(encoding="utf-8")) if json_path.is_file() else []
    sitems = sraw if isinstance(sraw, list) else list(sraw.values()) if isinstance(sraw, dict) else []
    s_total = 0
    s_passed = 0
    s_failed = 0
    s_failed_list: list[str] = []
    s_fcts: set[str] = set()
    for sg in sitems:
        if not isinstance(sg, dict) or not sg.get("smoke", False):
            continue
        s_total += 1
        fn = sg.get("function") or sg.get("fct")
        if isinstance(fn, str) and fn:
            s_fcts.add(fn)
        if sg.get("passed", False) is True and int(sg.get("failed", 0) or 0) == 0:
            s_passed += 1
        else:
            s_failed += 1
            s_failed_list.append(str(sg.get("goal") or sg.get("property") or "unknown"))
    log_smoke_failed = "Failed smoke-test" in log_text or "(Doomed)" in log_text
    passed = s_total > 0 and s_failed == 0 and not log_smoke_failed
    return {
        "status": "passed" if passed else "failed",
        "functions_checked_count": len(s_fcts),
        "smoke_goals_total": s_total,
        "smoke_goals_passed": s_passed,
        "smoke_goals_failed": s_failed,
        "failed_goals": s_failed_list[:20],
    }


fc_ver = subprocess.check_output(
    ["opam", "exec", "--", fc_bin, "-version"], text=True
).splitlines()[0].strip()

main_json_path = results_dir / "main.json"
log_text = (results_dir / "main.log").read_text(encoding="utf-8", errors="replace")
smoke_vac_json_path = results_dir / "smoke_vacuity.json"
smoke_vac_log_text = (results_dir / "smoke_vacuity.log").read_text(encoding="utf-8", errors="replace")
smoke_api_json_path = results_dir / "smoke_api.json"
smoke_api_log_text = (results_dir / "smoke_api.log").read_text(encoding="utf-8", errors="replace")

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
goal_fcts_by_file: dict[str, set[str]] = {}
for g in goals:
    gid_str = str(g.get("goal") or "")
    fct_name = g.get("function") or g.get("fct")
    if isinstance(fct_name, str) and fct_name:
        goal_fcts.add(fct_name)
        gfile = g.get("file")
        if isinstance(gfile, str) and gfile:
            goal_fcts_by_file.setdefault(pathlib.Path(gfile).name, set()).add(fct_name)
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

# Audit every non-ghost C function across all 6 verified TUs
defined_fn_pairs: list[tuple[str, str]] = []
for cfile in core_files:
    for fn in extract_non_ghost_functions(cfile):
        defined_fn_pairs.append((cfile, fn))

missing_fn_goals: list[str] = []
for cfile, fn in defined_fn_pairs:
    file_fcts = goal_fcts_by_file.get(cfile, set())
    matched = (
        fn in file_fcts
        or fn in goal_fcts
        or any(gf.startswith(f"{fn}_") and gf[len(fn) + 1 :].isdigit() for gf in file_fcts)
    )
    if not matched:
        missing_fn_goals.append(f"{cfile}:{fn}")

all_non_ghost_have_goals = len(defined_fn_pairs) > 0 and len(missing_fn_goals) == 0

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

all_unsound = scan_unsound(log_text + "\n" + smoke_vac_log_text + "\n" + smoke_api_log_text)

smoke_vac_info: dict[str, object] = {
    "status": "skipped",
    "flags": ["-wp-smoke-tests", "-wp-no-smoke-dead-code"],
    "functions_checked_count": 0,
    "smoke_goals_total": 0,
    "smoke_goals_passed": 0,
    "smoke_goals_failed": 0,
    "failed_goals": [],
    "elapsed_seconds": smoke_vac_elapsed,
}
smoke_api_info: dict[str, object] = {
    "status": "skipped",
    "target_functions": smoke_fcts,
    "functions_checked_count": 0,
    "smoke_goals_total": 0,
    "smoke_goals_passed": 0,
    "smoke_goals_failed": 0,
    "failed_goals": [],
    "elapsed_seconds": smoke_api_elapsed,
}
smoke_status = "skipped"
smoke_total = 0
smoke_passed = 0
smoke_failed = 0
smoke_failed_list: list[str] = []

if smoke_enabled:
    vac_res = parse_smoke_pass(smoke_vac_json_path, smoke_vac_log_text)
    smoke_vac_info.update(vac_res)
    api_res = parse_smoke_pass(smoke_api_json_path, smoke_api_log_text)
    smoke_api_info.update(api_res)
    smoke_total = int(vac_res["smoke_goals_total"]) + int(api_res["smoke_goals_total"])
    smoke_passed = int(vac_res["smoke_goals_passed"]) + int(api_res["smoke_goals_passed"])
    smoke_failed = int(vac_res["smoke_goals_failed"]) + int(api_res["smoke_goals_failed"])
    smoke_failed_list = list(vac_res["failed_goals"]) + list(api_res["failed_goals"])
    if vac_res["status"] == "passed" and api_res["status"] == "passed":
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
    and all_non_ghost_have_goals
    and len(goal_fcts) > 0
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
    "non_ghost_functions_count": len(defined_fn_pairs),
    "functions_with_goals_count": len(goal_fcts),
    "all_non_ghost_functions_have_goals": all_non_ghost_have_goals,
    "missing_function_goals": missing_fn_goals[:20],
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
        "elapsed_seconds": smoke_total_elapsed,
        "full_codebase_vacuity": smoke_vac_info,
        "public_api_full": smoke_api_info,
    },
    "hardening_audit": {
        "strict_mode": strict_hardening,
        "eva_wp_chaining": False,
        "diagnostics_clean": len(all_unsound) == 0,
        "smoke_clean": (not smoke_enabled) or (smoke_status == "passed"),
        "zero_z3_4133": z3_4133_goals == 0,
        "zero_acsl_axioms": len(acsl_axiom_hits) == 0,
        "all_non_ghost_functions_have_goals": all_non_ghost_have_goals,
    },
    "main_elapsed_seconds": main_elapsed,
    "elapsed_seconds": total_elapsed,
}
out_json.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

print(
    f"[wp-replay] TOTAL ({fc_bin}): status={report['status']} "
    f"tus={report['translation_units_passed']}/{report['translation_units_total']} "
    f"fns={len(goal_fcts)}/{len(defined_fn_pairs)} missing_fns={len(missing_fn_goals)} "
    f"json={report['goals_valid_json']}/{report['goals_total_json']} "
    f"log={log_proved}/{log_total} exact_acct={exact_accounting_ok} "
    f"z3_4133={z3_4133_goals} unsound={len(all_unsound)} "
    f"smoke_vac={smoke_vac_info['smoke_goals_passed']}/{smoke_vac_info['smoke_goals_total']}({smoke_vac_info['status']}) "
    f"smoke_api={smoke_api_info['smoke_goals_passed']}/{smoke_api_info['smoke_goals_total']}({smoke_api_info['status']}) "
    f"({total_elapsed}s)"
)
print(f"[wp-replay] Provers: {prover_counts}")
if not overall_ok:
    if acsl_axiom_hits:
        print(f"[wp-replay] ACSL axiom hits: {acsl_axiom_hits[:10]}", file=sys.stderr)
    if missing_fn_goals:
        print(f"[wp-replay] Non-ghost functions without WP goals: {missing_fn_goals[:10]}", file=sys.stderr)
    if non_valid:
        print(f"[wp-replay] Non-valid goals: {non_valid[:10]}", file=sys.stderr)
    if all_unsound:
        print(f"[wp-replay] Unsound WP diagnostics: {all_unsound[:10]}", file=sys.stderr)
    if smoke_enabled and smoke_status != "passed":
        print(f"[wp-replay] Smoke-test failures: {smoke_failed_list[:10]}", file=sys.stderr)
    raise SystemExit(1)
PY
