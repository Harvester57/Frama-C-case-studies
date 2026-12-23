#!/usr/bin/env bash
# Offline verification of ccsds-sdls-ep-case-study/rocq (Rocq 9.2, Track B):
#   - SdlsSaSpec.v: locked protocol constants, strengthened ctx_valid
#     (unique_active_gvcid, sa_key_bindings_valid, sa_iv_prefixes_valid,
#     valid_u32_z verify_ctr), wrap-safe 32-bit RX ARSN window, SA lifecycle FSM
#   - SdlsFrameSpec.v: TC header round-trip, TM ABM MCFC/OCF invariance, TX ARSN
#     exhaustion guards, TC/TM round-trips across all 4 modes + tm_sec_hdr_flag=1,
#     any-error ARSN preservation, replay rejection, and Crypto_TC/TM CVE guards
#   - SdlsEpSpec.v: EP-PDU 4-byte header round-trip, OTAR security & in-use guard,
#     key_deactivate/destroy in-use guards directly on ep_dispatch, KeyV monotonic
#     verify_ctr & exhaustion, and strengthened ep_dispatch ctx_valid preservation
#   - SdlsLinkSpec.v: universal end-to-end SDLS-EP + RS(255,223) CADU TX/RX
#     round-trip & fail-closed theorems plus 9 ground vm_compute KATs
#   - NegativeWitnesses.v: 18 concrete single-defect refutation witnesses
#   - Audit.v: exhaustive Print Assumptions audit (74/74 "Closed under the global context")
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

AES_ROCQ_DIR="$(locate_sibling_rocq aes256-gcm-case-study Aes256GcmSpec.v)"
RS_ROCQ_DIR="$(locate_sibling_rocq ccsds-rs255-case-study CcsdsFrameSpec.v)"

ROCQ_FILES=(
  SdlsSaSpec.v
  SdlsFrameSpec.v
  SdlsEpSpec.v
  SdlsLinkSpec.v
  NegativeWitnesses.v
  Audit.v
)

EXPECTED_THEOREMS=(
  init_ctx_valid
  arsn_replay_rejected
  arsn_forward_accepted
  arsn_stale_rejected
  arsn_wraparound_sequence
  sa_start_preserves_unique_active_gvcid
  sa_start_rejects_duplicate_gvcid
  sa_start_rejects_unkeyed
  sa_start_preserves_ctx_valid
  sa_create_preserves_ctx_valid
  sa_rekey_preserves_ctx_valid
  sa_stop_preserves_ctx_valid
  sa_expire_preserves_ctx_valid
  sa_delete_preserves_ctx_valid
  sa_set_arsn_preserves_ctx_valid
  sa_set_arsnw_preserves_ctx_valid
  sa_rekey_rejects_reserved_keyv_iv
  sa_rekey_rejects_duplicate_iv
  sa_set_arsn_rejects_operational_or_nonmonotonic
  tc_hdr_roundtrip
  tm_abm_mcfc_ocf_invariant
  tc_apply_rejects_arsn_exhausted
  tm_apply_rejects_arsn_exhausted
  tc_aead_roundtrip
  tc_clear_roundtrip
  tc_auth_roundtrip
  tc_enc_roundtrip
  tm_aead_roundtrip_mcfc_mutable
  tm_auth_roundtrip_mcfc_mutable
  tm_enc_roundtrip
  tm_aead_roundtrip_with_sec_hdr
  tc_forged_tag_preserves_arsn
  tm_forged_tag_preserves_arsn
  tc_process_rejects_replay
  tc_process_rejects_underflow_cve
  tm_process_rejects_oversized_sec_hdr_cve
  ep_hdr_roundtrip
  otar_requires_master_active_key
  otar_installs_preactive
  otar_forged_tag_preserves_keyring
  otar_blocks_active_or_in_use_key
  key_deactivate_blocks_in_use
  key_destroy_blocks_in_use
  key_verify_monotonic_and_fail_closed
  dispatch_preserves_ctx_valid
  sdls_link_tx_rx_roundtrip
  sdls_link_rx_fail_closed
  kat_cryptolib_otar_0_140_142
  kat_cryptolib_verify_132_134
  kat_tc_01_aead_roundtrip
  kat_tm_01_aead_mcfc_mutable
  kat_ep_km_01_otar_preactive
  kat_e2e_01_otar_cadu_16err_rx
  kat_e2e_02_cadu_17err_rejected
  kat_e2e_03_replayed_cadu_rejected
  kat_e2e_04_forged_tag_cadu_rejected
  negative_witness_tc_replay_arsn_rejected
  negative_witness_tc_stale_wrapped_arsn_rejected
  negative_witness_tm_wraparound_replay_and_stale_rejected
  negative_witness_tc_underflow_cve_rejected
  negative_witness_tm_oversized_sec_hdr_cve_rejected
  negative_witness_duplicate_active_gvcid_sa_start_rejected
  negative_witness_sa_start_from_unkeyed_rejected
  negative_witness_otar_under_session_key_rejected
  negative_witness_otar_forged_tag_preserves_keyring
  negative_witness_key_in_use_deactivation_rejected
  negative_witness_tm_forged_tag_preserves_arsn
  negative_witness_tm_bad_fecf_rejected
  negative_witness_keyv_active_key_and_exhausted_rejected
  negative_witness_tx_arsn_exhausted_rejected
  negative_witness_rekey_reserved_and_duplicate_iv_rejected
  negative_witness_otar_and_destroy_in_use_rejected
  negative_witness_sa_set_arsn_operational_and_rollback_rejected
  negative_witness_dup_kid_and_dir_mismatch_rejected
)

WORK_DIR="$(mktemp -d /tmp/ccsds-sdls-ep-rocq-verify.XXXXXX)"
BUILD_LOG="${WORK_DIR}/dune_build.log"
AUDIT_LOG="${WORK_DIR}/audit.log"
COUNTS_JSON="${WORK_DIR}/counts.json"
trap 'rm -rf "${WORK_DIR}"' EXIT

echo "[1/3] Rocq source hygiene audit..."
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

always_forbidden = re.compile(r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures)\b")
sec_stmt = re.compile(r"\b(Section|End|Variable|Variables|Hypothesis|Hypotheses)\b")
decl_re = re.compile(r"^\s*(Theorem|Lemma|Corollary)\s+([A-Za-z0-9_']+)\b", re.MULTILINE)

theorem_count = 0
lemma_count = 0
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
    t_cnt = sum(1 for k, _ in decls if k == "Theorem")
    l_cnt = sum(1 for k, _ in decls if k in ("Lemma", "Corollary"))
    theorem_count += t_cnt
    lemma_count += l_cnt
    per_file[fname] = {"theorems": t_cnt, "lemmas": l_cnt}

counts_out.write_text(json.dumps({
    "theorem_count": theorem_count,
    "lemma_count": lemma_count,
    "total_proved_declarations": theorem_count + lemma_count,
    "per_file": per_file,
}), encoding="utf-8")
print(f"Source hygiene OK across {len(files)} Rocq files ({theorem_count} Theorems, {lemma_count} Lemmas).")
PY

echo "[2/3] Clean Rocq 9.2 dune build (bounded 600s)..."
mkdir -p "${WORK_DIR}/src/aes256" "${WORK_DIR}/src/rs255" "${WORK_DIR}/src/sdls"
cp "${SCRIPT_DIR}/dune-project" "${WORK_DIR}/src/dune-project"

# Stage only required read-only sibling dependency modules
cp "${AES_ROCQ_DIR}/dune" \
   "${AES_ROCQ_DIR}/Gf256.v" \
   "${AES_ROCQ_DIR}/Aes256Spec.v" \
   "${AES_ROCQ_DIR}/Gf128Ghash.v" \
   "${AES_ROCQ_DIR}/Aes256GcmSpec.v" \
   "${WORK_DIR}/src/aes256/"

cp "${RS_ROCQ_DIR}/dune" \
   "${RS_ROCQ_DIR}/CcsdsGf256.v" \
   "${RS_ROCQ_DIR}/CcsdsRsPoly.v" \
   "${RS_ROCQ_DIR}/CcsdsRsDecode.v" \
   "${RS_ROCQ_DIR}/CcsdsFrameSpec.v" \
   "${WORK_DIR}/src/rs255/"

cp "${SCRIPT_DIR}/dune" "${WORK_DIR}/src/sdls/"
for f in "${ROCQ_FILES[@]}"; do
  cp "${SCRIPT_DIR}/${f}" "${WORK_DIR}/src/sdls/"
done

START_TS="$(python3 -c 'import time; print(time.monotonic())')"
(
  cd "${WORK_DIR}/src"
  if ! timeout -k 10 600 opam exec -- dune build > "${BUILD_LOG}" 2>&1; then
    tail -n 80 "${BUILD_LOG}" >&2
    exit 1
  fi
)
END_TS="$(python3 -c 'import time; print(time.monotonic())')"

echo "[3/3] Exhaustive Print Assumptions audit..."
(
  cd "${WORK_DIR}/src"
  if ! timeout -k 10 120 opam exec -- rocq compile \
      -Q _build/default/aes256 Aes256GcmVerified \
      -Q _build/default/rs255 CcsdsRs255Verified \
      -Q _build/default/sdls CcsdsSdlsEpVerified \
      sdls/Audit.v > "${AUDIT_LOG}" 2>&1; then
    tail -n 80 "${AUDIT_LOG}" >&2
    exit 1
  fi
)

python3 - "${OUT_JSON}" "${AUDIT_LOG}" "${COUNTS_JSON}" "${START_TS}" "${END_TS}" "${EXPECTED_THEOREMS[@]}" <<'PY'
import json, pathlib, subprocess, sys

out_json = pathlib.Path(sys.argv[1])
audit_log = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
counts = json.loads(pathlib.Path(sys.argv[3]).read_text(encoding="utf-8"))
elapsed_s = round(float(sys.argv[5]) - float(sys.argv[4]), 3)
theorems = sys.argv[6:]

closed_lines = [ln.strip() for ln in audit_log.splitlines() if ln.strip() == "Closed under the global context"]
axioms_lines = [ln.strip() for ln in audit_log.splitlines() if "Axioms:" in ln]

if axioms_lines:
    raise SystemExit(f"Unexpected axioms detected in Print Assumptions:\n{audit_log}")
if len(closed_lines) != len(theorems):
    raise SystemExit(
        f"Expected {len(theorems)} 'Closed under the global context' verdicts, "
        f"found {len(closed_lines)}.\nOutput:\n{audit_log}"
    )
if len(theorems) != counts["theorem_count"]:
    raise SystemExit(
        f"Audit mismatch: {len(theorems)} audited theorems != {counts['theorem_count']} declared Theorems"
    )

neg_witnesses = [t for t in theorems if t.startswith("negative_witness_")]
kat_theorems = [t for t in theorems if t.startswith("kat_")]
universal_theorems = [t for t in theorems if not t.startswith("kat_") and not t.startswith("negative_witness_")]
if len(neg_witnesses) < 12:
    raise SystemExit(f"Expected >= 12 negative witnesses, found {len(neg_witnesses)}")

rocq_ver = subprocess.check_output(
    ["opam", "exec", "--", "rocq", "--version"], text=True
).splitlines()[0].strip()

report = {
    "track": "B",
    "tool": "rocq",
    "rocq_version": rocq_ver,
    "theory": "CcsdsSdlsEpVerified",
    "dune_theories": ["Stdlib", "Aes256GcmVerified", "CcsdsRs255Verified"],
    "status": "passed",
    "admitted_count": 0,
    "custom_axiom_count": 0,
    "all_closed_under_global_context": True,
    "theorems_audited": len(theorems),
    "theorem_count": counts["theorem_count"],
    "universal_theorem_count": len(universal_theorems),
    "ground_kat_count": len(kat_theorems),
    "negative_witness_count": len(neg_witnesses),
    "lemma_count": counts["lemma_count"],
    "total_proved_declarations": counts["total_proved_declarations"],
    "per_file_counts": counts["per_file"],
    "theorems": theorems,
    "build_seconds": elapsed_s,
}
out_json.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
print(
    f"Rocq audit PASSED: {len(theorems)}/{len(theorems)} audited theorems "
    f"({len(universal_theorems)} universal, {len(kat_theorems)} ground KATs, "
    f"{len(neg_witnesses)} negative witnesses; {counts['total_proved_declarations']} total proved declarations) "
    f"Closed under the global context ({elapsed_s}s)."
)
PY
