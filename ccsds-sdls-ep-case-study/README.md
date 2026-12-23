# Formally Verified CCSDS 355.0-B-2 / 355.1-B-1-Aligned SDLS-EP Profile Case Study (`ccsds-sdls-ep-case-study/`)

An open-source, strictly offline, end-to-end formally verified clean-room ISO C99 implementation of a **CCSDS 355.0-B-2 Space Data Link Security (SDLS) and CCSDS 355.1-B-1 SDLS Extended Procedures (SDLS-EP)-aligned profile** covering Telecommand (TC, CCSDS 232.0-B-4) and Telemetry (TM, CCSDS 132.0-B-3) frame security, anti-replay protection with fail-closed TX counter exhaustion, Over-The-Air Rekeying (OTAR), Key Management, Security Association (SA) lifecycle management, Security Monitoring and Control (MC), and full spacecraft-to-ground protected CADU links.

This case study composes two previously certified sibling case studies read-only with zero modifications to their source or report trees:

- [aes256-gcm-case-study](../aes256-gcm-case-study/README.md): FIPS 197 constant-time AES-256 and NIST SP 800-38D AES-256-GCM authenticated encryption (`aes256_block`, `ghash_gf128`, `aes256_gcm`, `Aes256GcmVerified`).
- [ccsds-rs255-case-study](../ccsds-rs255-case-study/README.md): CCSDS 131.0-B-5 RS(255,223) Dual-Basis FEC, Section 10 PRNG, CRC-16-CCITT FECF, 32-bit ASM, CCSDS 132.0-B-3 TM framing, and CCSDS 133.0-B-2 Space Packet Protocol (`ccsds_gf256`, `ccsds_rs255`, `ccsds_sync_crc`, `ccsds_packet`, `CcsdsRs255Verified`).

## Reference Provenance & Oracle Scope

This repository implements a **CCSDS 355.0-B-2 / 355.1-B-1-aligned profile** (not a drop-in wire-compatible clone of `nasa/CryptoLib`). All provenance anchors and test vectors are pinned offline in [CCSDS_355_CRYPTOLIB_MANIFEST.json](./reference/CCSDS_355_CRYPTOLIB_MANIFEST.json):

- **Self-Generated 3-Way Cross-Model Vectors (Python / Rocq / C)**: Curated functional, lifecycle, anti-replay, nonce-uniqueness, OTAR rollback, CVE-regression, and end-to-end CADU link vectors cross-checked identically across the pure-Python reference evaluator ([check_spec_sync.py](./scripts/check_spec_sync.py)), the Rocq 9.2 specification (`CcsdsSdlsEpVerified`), and the compiled ISO C99 library ([sdls_ep_kat_harness.c](./c/sdls_ep_kat_harness.c)).
- **Pinned Upstream `nasa/CryptoLib` (`32a1f536`) Raw AES-256-GCM Fixtures**: SHA-256 digests of 18 referenced headers/sources/unit tests from `nasa/CryptoLib@32a1f536267adff22cf107b346f2b8a87c6bd06c` (zero upstream C source code vendored) plus 2 verbatim upstream `test/unit/ut_ep_key_mgmt.c` AES-256-GCM KAT vectors (`OTAR_0_140_142` and `VERIFY_132_134`). Because upstream `kid`s `132..142` exceed this profile's bounded key ring (`SDLS_MAX_KEYS = 32`), those 2 upstream fixtures are verified directly against `aes256_gcm_open` / `aes256_gcm_seal` rather than through the bounded `sdls_ep_dispatch` key table.
- **CCSDS Blue Book Standards**: CCSDS 355.0-B-2 (SDLS, Issue 2), CCSDS 355.1-B-1 (SDLS-EP, Issue 1), CCSDS 232.0-B-4 (TC Space Data Link Protocol), CCSDS 132.0-B-3 (TM Space Data Link Protocol), CCSDS 133.0-B-2 (Space Packet Protocol), and CCSDS 131.0-B-5 (TM Synchronization and Channel Coding).
- **Read-Only Sibling Anchors**: 40 SHA-256-pinned C and Rocq files in `aes256-gcm-case-study/{c,rocq}` and `ccsds-rs255-case-study/{c,rocq}`.

## Wire-Format & Profile Scope

Every deliberate wire-format and behavioral divergence from CCSDS 355.1-B-1 / `nasa/CryptoLib` is disclosed below:

| Area | CCSDS 355.1-B-1 / `nasa/CryptoLib` Baseline | This Profile (`ccsds-sdls-ep-case-study`) | Rationale |
| :--- | :--- | :--- | :--- |
| **EP-PDU TLV Header** | 3-octet TLV header (`1B` tag + `2B` length in octets in `nasa/CryptoLib`; bit-length encoding in CCSDS 355.1-B-1 Section 3.3.2) | Fixed **4-octet** header (`1B` procedure tag + `1B` reserved `0x00` + `2B` big-endian length in **bits**, required to be a multiple of 8; `data_bytes = pdu_len_bits / 8`) | Explicit 16-bit alignment and strict bit-multiple validation in closed ACSL/Rocq |
| **SA Management PDU Layouts** | Variable-length / mission-configurable SA PDU field layouts | Fixed big-endian layouts (`Create` `11B`, `Rekey` `16B`, `Start` `6B`, `Stop`/`Expire`/`Delete`/`ReadARSN`/`Status` `2B`, `SetARSN` `6B`, `SetARSNW` `4B`); `SA_Rekey` on `SDLS_SVC_CLEAR` normalizes `ekid = 0` and `iv_prefix = 00*8`; `SA_Start` locks `control_spi` and enforces `dir == sa.gvcid.dir` + `KEY_TYPE_SESSION` + `KEY_ACTIVE` | Deterministic fixed-size parsing and 3-way (C/Rocq/Python) parity without dynamic allocation |
| **`SDLS_SVC_ENC` Mode** | Mission-selected confidentiality cipher (typically AES-CBC or AES-CTR) | AES-256-GCM **GCTR** mode (`J0 = iv_prefix \|\| BE32(arsn) \|\| 0x00000001`, starting at `inc32(J0)`) with `0B` tag | Reuses verified `aes256_gcm` GCTR primitive; `SDLS_SVC_AEAD` is the recommended authenticated mode |
| **Bounded Key Ring & SA Table** | Mission-configurable capacities (`nasa/CryptoLib` tests use `kid`s `132..142`) | Fixed static arrays: `SDLS_MAX_KEYS = 32` (`0..3` master, `4..31` session), `SDLS_MAX_SAS = 16`, `SDLS_MAX_LOG_ENTRIES = 16`, `SDLS_OTAR_MAX_KEYS = 4`, `SDLS_KEYV_MAX_KEYS = 4` | Static zero-allocation memory bounds for WP/RTE and Eva; upstream `kid`s `132..142` are verified directly against `aes256_gcm_{open,seal}` |
| **KeyVerification Nonce & State** | Test/caller-supplied IV (`0^11 \|\| (idx + 1)` in `ut_ep_key_mgmt.c`) | Restricted strictly to `KEY_PREACTIVE` keys; monotonic `uint32_t verify_ctr` in `sdls_ctx_t` with atomic exhaustion check at `UINT32_MAX` (`SDLS_ERR_KEYV_EXHAUSTED = -23`); domain-separated 12-byte IV `fffe000000000000 \|\| BE32(ctr)` whose 8-byte prefix is forbidden for all SAs (`SDLS_ERR_DUPLICATE_IV = -24`) | Prevents AES-GCM nonce reuse across repeated KeyVerification calls and separates KeyV nonces from SA data nonces |
| **ARSN Exhaustion & SA Nonce Uniqueness** | 32-bit ARSN wraparound and caller-managed IV prefixes | TX `ApplySecurity` fails closed with `SDLS_ERR_ARSN_EXHAUSTED = -22` at `arsn == 0xFFFFFFFF` (no TX wraparound; RX retains wrap-safe mod-2^32 window); `SA_SetARSN` requires `SA_KEYED` and `new_arsn > old_arsn`; `SA_Rekey` enforces unique `(ekid, iv_prefix)` across all `SA_KEYED`/`SA_OPERATIONAL` non-CLEAR SAs (`SDLS_ERR_DUPLICATE_IV = -24`) | Eliminates AES-GCM nonce reuse across TX counter wraparound, operational ARSN rollback, and multi-SA key sharing |
| **Key-in-Use Protection** | Operational-only or implementation-specific guards | `key_in_use(ctx, kid)` covers both `SA_KEYED` and `SA_OPERATIONAL` non-CLEAR SAs; OTAR rejects overwriting `KEY_ACTIVE` or in-use slots; `Key_Deactivation` and `Key_Destruction` reject in-use keys; duplicate `kid` rejected within a single PDU | Enforces strengthened `SdlsCtxValid` invariant across all key/SA lifecycle transitions |
| **TM Frame & CADU Profile** | Variable TM lengths and RS interleaving `I = 1..5` | Fixed `223B` TM transfer frame (`2B` CRC-16-CCITT FECF, optional `1..64B` secondary header with `shvn == 0`) over `I = 1` RS(255,223) Dual-Basis + PRNG + `4B` ASM (`259B` CADU) | Composes `ccsds-rs255-case-study` read-only without modification |

---

## Architecture & Verification Stack Summary

| Dimension | Specification / Implementation Detail |
| :--- | :--- |
| **C99 Core & Types** | [sdls_ep_types.h](./c/sdls_ep_types.h): Pure ISO C99, zero `__uint128_t`, zero dynamic allocation, zero pointer-aliasing casts, zero bitfields, `128` locked protocol constants (`SDLS_MAX_SAS=16`, `SDLS_MAX_KEYS=32`, `SDLS_MASTER_KEY_COUNT=4`, `SDLS_MAX_LOG_ENTRIES=16`, `SDLS_ERR_ARSN_EXHAUSTED=-22`, `SDLS_ERR_KEYV_EXHAUSTED=-23`, `SDLS_ERR_DUPLICATE_IV=-24`), and `7` pointer-free structs |
| **Layer 1: Context, SA/Key Table & Anti-Replay** | [sdls_sa_spec.h](./c/sdls_sa_spec.h), [sdls_sa.c](./c/sdls_sa.c): Closed ACSL invariants (`SdlsCtxValid` enforcing `SA_OPERATIONAL` -> `SESSION + KEY_ACTIVE`, `SA_KEYED` -> `SESSION + (KEY_PREACTIVE \| KEY_ACTIVE)`, unique non-reserved `(ekid, iv_prefix)`, unique active GVCID), context initialization & `aes256_secure_zero` scrubbing, event logging, master-key provisioning, 12-byte nonce builder, and wrap-safe mod-2^32 RX ARSN window validation |
| **Layer 2: CCSDS 355.0-B-2 TC/TM Framing** | [sdls_frame_spec.h](./c/sdls_frame_spec.h), [sdls_frame.c](./c/sdls_frame.c): TC primary header codec (rejecting Type-C control frames and frame-length underflow), TC/TM `ApplySecurity` (fail-closed at `UINT32_MAX`) & `ProcessSecurity` across `CLEAR`/`AUTH`/`ENC`/`AEAD`, TM ABM (`{0xFF, 0xFE, 0x00, 0xFF, 0xFF, 0xFF}`), strict TM secondary-header bounds (`shvn == 0`, `sh_len <= 64`), CRC-16 FECF verification, proved fail-closed tag-before-ARSN verification, and stack `aad` zeroization on all return paths |
| **Layer 3: CCSDS 355.1-B-1 Extended Procedures** | [sdls_ep_spec.h](./c/sdls_ep_spec.h), [sdls_ep.c](./c/sdls_ep.c): 4-byte EP-PDU header codec, Key Management (atomic master-key-only OTAR blocking active/in-use overwrite, activation, in-use deactivation/destruction block, monotonic domain-separated `KEY_PREACTIVE`-only challenge verification, duplicate-`kid` rejection, inventory), SA Management (`Create`/`Rekey`/`Start`/`Stop`/`Expire`/`Delete`/`SetARSN`/`SetARSNW`/`ReadARSN`/`Status`), Monitoring & Control (`Ping`/`LogStatus`/`DumpLog`/`EraseLog`/`SelfTest`/`ResetAlarm`), and `sdls_ep_dispatch` |
| **Layer 4: Protected Spacecraft-to-Ground CADU Link** | [sdls_link_spec.h](./c/sdls_link_spec.h), [sdls_link.c](./c/sdls_link.c): End-to-end `sdls_link_tx_packet` / `sdls_link_rx_packet` composing Space Packet Protocol (`ccsds_spp_*`), SDLS TM AES-256-GCM + FECF (`sdls_tm_*`), and 259-byte RS(255,223) Dual-Basis + PRNG + ASM CADU (`ccsds_cadu_*`) |
| **Harnesses** | [sdls_ep_kat_harness.c](./c/sdls_ep_kat_harness.c) (production multi-TU KAT harness over `37` curated cross-model vectors, `2` upstream raw AES-256-GCM fixtures, and negative security checks, emitting 64-hex `KAT_SUMMARY_DIGEST`) and standalone single-TU [sdls_ep_certc_harness.c](./c/sdls_ep_certc_harness.c) (`fc-certc` certification harness, distinct from the multi-TU production library, emitting `CERTC_DIGEST=7b464d34`) |
| **Closed Zero-Axiom ACSL** | Zero `axiom`/`axiomatic` blocks across [sdls_sa_spec.h](./c/sdls_sa_spec.h), [sdls_frame_spec.h](./c/sdls_frame_spec.h), [sdls_ep_spec.h](./c/sdls_ep_spec.h), and [sdls_link_spec.h](./c/sdls_link_spec.h), with non-vacuous postconditions linking GCM authentication, FECF checks, and state transitions |
| **Rocq 9.2 Mathematical Proofs** | Track B `CcsdsSdlsEpVerified` theory (`Stdlib`, `Aes256GcmVerified`, `CcsdsRs255Verified` in [rocq/dune](./rocq/dune)) and [Audit.v](./rocq/Audit.v): **74 / 74 audited Theorems** + **76 Lemmas** = **150 total proved declarations** (`47` universally quantified Theorems + `9` ground `vm_compute` KAT Theorems + `18` ground `vm_compute` negative-witness Theorems in [NegativeWitnesses.v](./rocq/NegativeWitnesses.v); `0 Admitted`, `0` custom axioms, 100% `Closed under the global context`) |
| **WP + RTE Proof Obligations** | **6,113 / 6,113 JSON goals** (**6,197 / 6,197 log goals**) proved 100% `Valid` across all 4 core C TUs (`sdls_sa.c` `368/382`, `sdls_frame.c` `2,316/2,340`, `sdls_ep.c` `2,847/2,885`, `sdls_link.c` `582/590`) with `12 / 12` canonical `.mlw`, `-wp-cache none`, `0` `WP_UNSOUND` diagnostics, and **1,266 / 1,266 `-wp-smoke-tests`** (`52 + 442 + 659 + 113`) passed identically on both `frama-c-verified` and upstream `frama-c` ([run_wp_replay.sh](./scripts/run_wp_replay.sh), [wp_scripts/README.md](./wp_scripts/README.md)) |
| **Adversarial Controls** | **11 / 11 single-defect C mutants** (including 3 permanent anti-theater mutants: OTAR inactive `mkid`, TM FECF skip, and TC GCM verify bypass) rejected 100% by both Frama-C WP (`11 / 11`) and the KAT harness (`11 / 11`) via [run_mutants.py](./scripts/run_mutants.py) + `18` Rocq negative-witness theorems ([NegativeWitnesses.v](./rocq/NegativeWitnesses.v)) |
| **Compiler Gap (C to ELF)** | **CompCert 3.18** (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`) + `gcc` (`-O0`/`-O2`) + `clang` (`-O0`/`-O2`) **7 / 7** parity on the multi-TU production KAT binary across `x86_64`, `aarch64`, `riscv64` (`KAT_SUMMARY_DIGEST=2df242b3ebf5615e547c9fd6dd8e14a33dfa0e38aa79b72b13d1bb1e4878f65a`) + **3 / 3 `fc-certc` Assurance Certificates** on the standalone single-TU [sdls_ep_certc_harness.c](./c/sdls_ep_certc_harness.c) (`CERTC_DIGEST=7b464d34`, `0` Eva alarms, `CertifiedEvaChecker` **36 / 48** certified functions per architecture) via [run_compcert_cert.py](./scripts/run_compcert_cert.py) |

---

## Pillar-by-Pillar Verification Pipeline

### Pillar 1: Provenance, 4-Way Spec Sync & Pure-Python Evaluator

Executed via [check_spec_sync.py](./scripts/check_spec_sync.py):

- Pins `nasa/CryptoLib@32a1f536267adff22cf107b346f2b8a87c6bd06c` (`18` upstream files + `2` verbatim raw AES-256-GCM fixtures `OTAR_0_140_142` and `VERIFY_132_134` tested directly against `aes256_gcm_{open,seal}`) and `40 / 40` linked read-only sibling files in `aes256-gcm-case-study/{c,rocq}` and `ccsds-rs255-case-study/{c,rocq}`.
- Evaluates all `37 / 37` curated cross-model vectors across `tc_apply_process` (`7`), `tm_apply_process` (`7`), `cve_regressions` (`6`), `sdls_ep_key_mgmt` (`8`), `sdls_ep_sa_mc` (`5`), and `e2e_protected_link` (`4`).
- Audits 4-way synchronization across Manifest/Python, C99 (`128` locked macros + `7` structs in [sdls_ep_types.h](./c/sdls_ep_types.h)), closed ACSL (`c/*_spec.h`), and Rocq 9.2 (`109` matched constants in `rocq/*.v`), failing closed on any unresolved constant.

### Pillar 2: Rocq 9.2 Mathematical Proofs & `Print Assumptions` Audit

Executed via [rocq/verify.sh](./rocq/verify.sh) over `CcsdsSdlsEpVerified` with [rocq/dune](./rocq/dune) theory dependencies `Stdlib`, `Aes256GcmVerified`, and `CcsdsRs255Verified`. Verifies `0 Admitted`, `0` custom axioms, and 100% `Closed under the global context` across **74 / 74 audited Theorems** (`150` total proved declarations = `74` Theorems + `76` Lemmas):

- **47 Universally Quantified Theorems**:
  - [SdlsSaSpec.v](./rocq/SdlsSaSpec.v): `19` Theorems, `35` Lemmas (strengthened `ctx_valid`, `SA_Rekey` CLEAR normalization, reserved KeyV prefix and duplicate `(ekid, iv_prefix)` rejection, `SA_SetARSN` `SA_KEYED` + strict monotonicity, `SA_Start` direction and `KEY_ACTIVE` checks).
  - [SdlsFrameSpec.v](./rocq/SdlsFrameSpec.v): `17` Theorems, `18` Lemmas (TX ARSN exhaustion fail-closed at `UINT32_MAX`, TC/TM round-trips across `CLEAR`/`AUTH`/`ENC`/`AEAD` including MCFC mutability and TM secondary headers, and forged-tag ARSN preservation over all `rc <> SDLS_OK`).
  - [SdlsEpSpec.v](./rocq/SdlsEpSpec.v): `9` Theorems, `16` Lemmas (monotonic `KEY_PREACTIVE`-only `KeyVerification` with exhaustion, OTAR active/in-use overwrite block, `key_deactivate_blocks_in_use` and `key_destroy_blocks_in_use` proved directly on `ep_dispatch`, forged-tag OTAR keyring preservation over all `rc <> SDLS_OK`, duplicate-`kid` rejection, and `dispatch_preserves_ctx_valid`).
  - [SdlsLinkSpec.v](./rocq/SdlsLinkSpec.v): `2` universal Theorems (`sdls_link_tx_rx_roundtrip` composing SPP + SDLS TM AEAD + CRC-16 + Dual-Basis RS(255,223) + PRNG + ASM CADU, and `sdls_link_rx_fail_closed` over arbitrary valid TM payload lengths) + `7` Lemmas.
- **9 Ground `vm_compute` KAT Theorems** in [SdlsLinkSpec.v](./rocq/SdlsLinkSpec.v) (`11` Theorems total = `2` universal + `9` ground KATs).
- **18 Ground `vm_compute` Single-Defect Negative-Witness Theorems** in [NegativeWitnesses.v](./rocq/NegativeWitnesses.v), all audited in [Audit.v](./rocq/Audit.v).

### Pillar 3: Verified Frama-C 35.0 WP + RTE Replay & Upstream Cross-Replay

Executed via [run_wp_replay.sh](./scripts/run_wp_replay.sh) across all 4 core C translation units ([sdls_sa.c](./c/sdls_sa.c), [sdls_frame.c](./c/sdls_frame.c), [sdls_ep.c](./c/sdls_ep.c), and [sdls_link.c](./c/sdls_link.c)) with `12 / 12` canonical Rocq-proved `.mlw` theories overlaid into `-wp-share`, `-wp-cache none`, fail-closed `WP_UNSOUND` diagnostic scanning, and isolated `-wp-smoke-tests -wp-prover alt-ergo,cvc5` vacuity checking. Replayed on both `frama-c-verified` (`framac-certc:local`) and upstream `frama-c` (`framac-dropin-src:local`) with bit-identical goal counts.

### Pillar 4: Adversarial 11-Mutant Fail-Closed Rejection Suite

Executed via [run_mutants.py](./scripts/run_mutants.py): tests `11` single-defect protocol, lifecycle, and anti-theater C mutants (`mut_arsn_allow_replay`, `mut_sa_start_skip_gvcid`, `mut_sa_skip_operational`, `mut_tc_len_underflow`, `mut_tm_arsn_mutate_on_fail`, `mut_otar_allow_session_mkid`, `mut_otar_install_active`, `mut_key_deactivate_in_use`, plus permanent anti-theater mutants `mut_otar_inactive_mkid`, `mut_tm_skip_fecf_verify`, and `mut_tc_skip_crypto_verify`) against both Frama-C WP (`11 / 11` rejected) and the compiled KAT harness (`11 / 11` rejected).

### Pillar 5: CompCert 3.18 7-Build 3-Arch Parity & 3 / 3 `fc-certc` Assurance Certificates

Executed via [run_compcert_cert.py](./scripts/run_compcert_cert.py):

- **Multi-TU Production KAT Binary (7-Build 3-Arch Parity)**: Compiles and executes [sdls_ep_kat_harness.c](./c/sdls_ep_kat_harness.c) linked with the 4 production SDLS-EP TUs (`sdls_sa.c`, `sdls_frame.c`, `sdls_ep.c`, `sdls_link.c`) plus `aes256-gcm-case-study/c/` and `ccsds-rs255-case-study/c/` across 7 builds (`ccomp -fstruct-passing`, `ccomp-aarch64 -fstruct-passing`, `ccomp-riscv64 -fstruct-passing`, `gcc -O0`, `gcc -O2`, `clang -O0`, `clang -O2`), verifying `readelf -h` `e_machine` headers (under QEMU user-mode for `aarch64` and `riscv64`) and 7/7 identical `KAT_SUMMARY_DIGEST=2df242b3ebf5615e547c9fd6dd8e14a33dfa0e38aa79b72b13d1bb1e4878f65a`.
- **Standalone Single-TU `fc-certc` Certification Harness**: Certifies [sdls_ep_certc_harness.c](./c/sdls_ep_certc_harness.c) — a standalone single-TU certification harness mirroring the protocol primitives and F-01..F-04 security invariants, rather than the multi-TU production library — across `x86_64-linux`, `aarch64-linux`, and `riscv64-linux` (`--cert-eva --qemu-digest --slevel 256`), emitting JSON and HTML Assurance Certificates under `reports/certs/` with `0` Eva alarms and identical `CERTC_DIGEST=7b464d34`.
  - **`CilClightBridge_core` Translation Validation**: `48 / 48` functions checked (`status: "ok"`) across all 3 architectures.
  - **`CertifiedEvaChecker` Coverage**: **`36 / 48` functions certified** (`75.0%`) identically across `x86_64-linux`, `aarch64-linux`, and `riscv64-linux`, including all AES-256 / GF(2^8) / GF(2^128) / GHASH-absorb / GCTR / CRC-16 primitives, all pure scalar helpers, and all SDLS context, nonce, ARSN, IV-prefix uniqueness, key-in-use, `SA_Rekey`, `SA_Start`, `SA_SetARSN`, `Key_Deactivation`, `Key_Destruction` validation, and `KeyVerification` preparation functions.
  - **`outside_fragment` Functions (`12 / 48` per architecture)**:
    - `zero_bytes` (`CertifiedEvaLower` `VolatileMismatch code=4 detail=644`: intentional DSE-resistant `volatile uint8_t *` secret scrubbing).
    - `ghash_aad_ct` (`CertifiedEvaRelChecker` `ControlFlowMismatch code=9 detail=524`: two-stage relational buffer-length propagation into `ghash_absorb_padded`, matching sibling `aes256-gcm-case-study`).
    - Direct/transitive callers of `zero_bytes` and/or `ghash_aad_ct` (`CertifiedEvaLower` `UnresolvedExtern`): `gcm_seal_iv96`, `gcm_open_iv96`, `certc_key_destroy`, `certc_key_verify_one`, `certc_otar_one`, `certc_tc_apply_aead`, `certc_tc_process_aead`, `certc_tm_apply_aead`, `certc_tm_process_aead`, `main`.

### Pillar 6: Master Aggregation & Checksum Pinning

Executed via [run_all_offline.sh](./scripts/run_all_offline.sh): aggregates all pillar reports into `reports/ccsds_sdls_ep_case_study_report.json` and pins/verifies all `40` tracked artifacts in `reports/SHA256SUMS.json`.

---

## Offline Reproduction Commands

All Docker certification runs use `--network=none` + `docker cp` (never `-v` bind mounts on OneDrive). Stage sibling case studies (`aes256-gcm-case-study`, `ccsds-rs255-case-study`) alongside `wp-why3-proofcheck/mlw_sync` and `cil-clight-bridge` from a sibling checkout of `Harvester57/Frama-C-verification`.

### 1. Full 6-Pillar Offline Certification (`framac-certc:local`)

```powershell
$cid = docker create --network=none framac-certc:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/sdls /tmp/work/ccsds-sdls-ep-case-study && cp -r /tmp/aes /tmp/work/aes256-gcm-case-study && cp -r /tmp/rs /tmp/work/ccsds-rs255-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && cp -r /tmp/bridge /tmp/work/cil-clight-bridge && chmod -R u+w /tmp/work && timeout -k 10 2400 bash /tmp/work/ccsds-sdls-ep-case-study/scripts/run_all_offline.sh'
docker cp ccsds-sdls-ep-case-study "${cid}:/tmp/sdls"
docker cp aes256-gcm-case-study "${cid}:/tmp/aes"
docker cp ccsds-rs255-case-study "${cid}:/tmp/rs"
docker cp ../Frama-C-Verification/wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker cp ../Frama-C-Verification/cil-clight-bridge "${cid}:/tmp/bridge"
docker start -a $cid
docker cp "${cid}:/tmp/work/ccsds-sdls-ep-case-study/reports" ccsds-sdls-ep-case-study/
docker rm -f $cid
```

### 2. Upstream Frama-C WP Cross-Replay (`framac-dropin-src:local`)

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/sdls /tmp/work/ccsds-sdls-ep-case-study && cp -r /tmp/aes /tmp/work/aes256-gcm-case-study && cp -r /tmp/rs /tmp/work/ccsds-rs255-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && chmod -R u+w /tmp/work && FRAMA_C_BIN=frama-c timeout -k 10 1800 bash /tmp/work/ccsds-sdls-ep-case-study/scripts/run_wp_replay.sh --out /tmp/work/wp_upstream_cross_replay_report.json'
docker cp ccsds-sdls-ep-case-study "${cid}:/tmp/sdls"
docker cp aes256-gcm-case-study "${cid}:/tmp/aes"
docker cp ccsds-rs255-case-study "${cid}:/tmp/rs"
docker cp ../Frama-C-Verification/wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker start -a $cid
docker cp "${cid}:/tmp/work/wp_upstream_cross_replay_report.json" ccsds-sdls-ep-case-study/reports/
docker rm -f $cid
```

### 3. Host Verification, Lint, and Type Gates

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest ccsds-sdls-ep-case-study/tests -n auto
python -m ruff check ccsds-sdls-ep-case-study/tests ccsds-sdls-ep-case-study/scripts
python -m ruff format --check ccsds-sdls-ep-case-study/tests ccsds-sdls-ep-case-study/scripts
python -m mypy ccsds-sdls-ep-case-study/tests ccsds-sdls-ep-case-study/scripts
```
