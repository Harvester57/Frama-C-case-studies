# Formally Verified TLS 1.3 CNSA 2.0 1-RTT Handshake + Record + KeyUpdate Case Study (`tls13-cnsa2-case-study/`)

An open-source, strictly offline, end-to-end formally verified clean-room ISO C99 implementation of a **strict CNSA 2.0 1-RTT TLS 1.3 Handshake, Record Protection, and `KeyUpdate` Protocol State Machine** combining **IETF RFC 8446** (TLS 1.3), **IETF RFC 10024** (`SecP384r1MLKEM1024`, IANA NamedGroup `0x11ED`), **`draft-ietf-tls-mldsa`** (ML-DSA-87, SignatureScheme `0x0906`, pure FIPS 204 empty context), and a **custom pinned raw-key authentication profile inspired by IETF RFC 7250** (not RFC 7250 wire-compliant; see [Profile Scope & Explicit Design Disclosures](#profile-scope--explicit-design-disclosures)).

This case study composes **six** previously certified sibling cryptographic case studies strictly read-only with zero modifications to their source or report trees:

- [p384-case-study](../p384-case-study/README.md): NIST P-384 (`secp384r1`) prime-field arithmetic, constant-time scalar multiplication, and curve operations (`p384_field`, `p384_scalar`, `p384_curve`, `P384Verified`).
- [sha3-kdf-case-study](../sha3-kdf-case-study/README.md): FIPS 202 SHA-3/SHAKE, FIPS 180-4 SHA-384, RFC 2104 HMAC-SHA-384, and RFC 5869 HKDF-SHA-384 (`sha3_keccak`, `sha384_core`, `hmac_hkdf`, `Sha3KdfVerified`).
- [mlkem1024-case-study](../mlkem1024-case-study/README.md): NIST FIPS 203 ML-KEM-1024 post-quantum KEM (`mlkem1024_ntt`, `mlkem1024_codec`, `mlkem1024_pke`, `mlkem1024_kem`, `Mlkem1024Verified`).
- [secp384r1-mlkem1024-case-study](../secp384r1-mlkem1024-case-study/README.md): RFC 10024 `SecP384r1MLKEM1024` (`0x11ED`) hybrid KEM and RFC 8446 Section 7.1/7.3 HKDF-SHA-384 key schedule (`p384_ecdh`, `secp384r1_mlkem1024`, `tls13_hkdf_sha384`, `SecP384r1Mlkem1024Verified`).
- [aes256-gcm-case-study](../aes256-gcm-case-study/README.md): FIPS 197 constant-time AES-256, NIST SP 800-38D AES-256-GCM, and RFC 8446 Section 5.2/5.3/5.4 TLS 1.3 record protection (`aes256_block`, `ghash_gf128`, `aes256_gcm`, `tls13_record_aead`, `Aes256GcmVerified`).
- [mldsa87-case-study](../mldsa87-case-study/README.md): NIST FIPS 204 ML-DSA-87 post-quantum signatures (`mldsa87_ntt`, `mldsa87_codec`, `mldsa87_keygen`, `mldsa87_sign`, `Mldsa87Verified`).

---

## Reference Provenance & Oracle Scope

All provenance anchors and curated test vectors are pinned offline in [RFC8446_CNSA2_MANIFEST.json](./reference/RFC8446_CNSA2_MANIFEST.json). We explicitly distinguish authoritative external standards fixtures, 2-way (Python / C99) protocol vectors, and 3-way (Python / Rocq 9.2 / C99) ground `vm_compute` witnesses:

- **Upstream NIST ACVP / RFC 8446 Fixtures**:
  - Two verbatim NIST ACVP `TLS-v1.3-KDF-RFC8446` (`SHA2-384`) key-schedule vectors (`fku_01_acvp_sha384_kdf_tg6_tc126` and `fku_02_acvp_sha384_kdf_tg7_tc151`, cross-checked byte-for-byte against `secp384r1-mlkem1024-case-study/reference/PROVENANCE_MANIFEST.json` pinned to upstream `usnistgov/ACVP-Server@c719d09ba78c58c8a2083f0967c23fafb2e088bc`) extended with RFC 8446 Section 4.4.4 `Finished` key and `verify_data` checks.
  - Authoritative RFC 8446 Section 4.1.3 downgrade sentinels (`"DOWNGRD\x01"` for TLS 1.2, `"DOWNGRD\x00"` for TLS 1.1 or below) and `SHA-256("HelloRetryRequest")` magic `ServerHello.random`, plus NIST SP 800-38D TC13 and FIPS 180-4 SHA-384(`""`) primitive self-tests.
- **2-Way Cross-Model Vectors (Python / C99, `31 / 31` Manifest Vectors)**:
  - All `31` curated deterministic vectors (`2` ACVP SHA-384 KDF fixtures + `29` self-generated protocol vectors across `wire_codecs` (`6`), `downgrade_and_validation` (`7`), `finished_and_key_update` (`5`), `server_auth_handshake` (`4`), `mtls_handshake` (`3`), and `state_machine_attacks` (`6`)) are evaluated identically across the pure-Python reference evaluator ([check_spec_sync.py](./scripts/check_spec_sync.py)) and the compiled multi-TU ISO C99 KAT harness ([tls13_cnsa2_kat_harness.c](./c/tls13_cnsa2_kat_harness.c)).
- **3-Way Cross-Model Ground Witnesses (Python / Rocq 9.2 / C99, `23` `vm_compute` Theorems)**:
  - `8` ground `vm_compute` KAT Theorems in [Tls13HandshakeSpec.v](./rocq/Tls13HandshakeSpec.v) (`kat_wc_03_small_wire_codecs`, `kat_wc_06_cv_inputs`, `kat_fku_01_acvp_tg6_tc126_finished`, `kat_fku_02_acvp_tg7_tc151_finished`, `kat_fku_03_traffic_upd_3step`, `kat_sa_02_bidirectional_app_data`, `kat_sa_03_key_update_gen1_exchange`, `kat_sa_04_close_notify_shutdown`) and `15` ground `vm_compute` single-defect negative-witness Theorems in [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) are proved directly in Rocq `9.2` in addition to Python and C99, complemented by `34` universally quantified Rocq Theorems covering full 1-RTT server-auth and mTLS handshakes, AEAD forgery rejection, `KeyUpdate`, and inductive reachability.
- **Read-Only Sibling Anchors**: `7` sibling provenance manifests and `69 / 69` SHA-256-pinned C99 and Rocq 9.2 files across all `6` sibling case studies (`p384`, `sha3-kdf`, `mlkem1024`, `secp384r1-mlkem1024`, `aes256-gcm`, `mldsa87`).

---

## Profile Scope & Explicit Design Disclosures

Every deliberate profile boundary and simplification relative to a general-purpose TLS 1.3 implementation is disclosed below:

| Area | General RFC 8446 TLS 1.3 | This Profile (`tls13-cnsa2-case-study`) | Rationale |
| :--- | :--- | :--- | :--- |
| **Certificate Format & Peer Pinning** | X.509v3 ASN.1 DER chains or RFC 7250 `server_certificate_type` / `client_certificate_type` extensions + ASN.1 DER SubjectPublicKeyInfo (RFC 9881) | **Custom raw-key profile inspired by RFC 7250 (not RFC 7250 wire-compliant)**: raw `2592B` ML-DSA-87 public key carried directly in a canonical `2605B` `Certificate` message (omits `server_certificate_type`/`client_certificate_type` extensions and the 22-byte DER SPKI prefix); **mandatory fail-closed peer-key pinning** via `tls13_conn_pin_peer_pk` (permitted only in pre-handshake `INIT`/`S_WAIT_CH` states; unpinned or mismatched peer keys fail closed with `TLS13_ERR_PEER_PK_MISMATCH`) | Decouples X.509/SPKI ASN.1 DER parsing from the formally verified cryptographic handshake FSM while preventing unauthenticated MITM by default |
| **Algorithm Suite** | Multi-suite negotiation across classical/PQ cipher suites, groups, and signature schemes | **Strict CNSA 2.0 single-suite profile**: TLS `0x0304`, cipher suite `0x1302` (`TLS_AES_256_GCM_SHA384`), hybrid group `0x11ED` (`SecP384r1MLKEM1024`), signature scheme `0x0906` (`ML-DSA-87`, pure empty FIPS 204 context) | Eliminates algorithm-negotiation downgrade surface and enables closed zero-axiom ACSL/Rocq wire-format proofs |
| **Handshake Topology** | 1-RTT, `HelloRetryRequest` (HRR), PSK resumption, 0-RTT early data, post-handshake auth | **Strict 1-RTT full ephemeral handshake only** (server-auth and mTLS); HRR magic random is explicitly rejected (`TLS13_ERR_HRR_REJECTED = -9`); zero PSK/0-RTT state | Keeps handshake state machine strictly monotonic and guarantees forward-secret ephemeral key exchange on every session |
| **Post-Handshake `KeyUpdate`, Forward Secrecy & Sequence Cap** | Unbounded `KeyUpdate` messages; RFC 8446 Section 5.5 AEAD safety limit and Section 4.6.3 reply obligation | Bounded **`TLS13_MAX_KEY_UPDATES = 16U`** per direction (`key_updates_tx`, `key_updates_rx`), failing closed with `TLS13_ERR_KEY_UPDATE_LIMIT = -14` and full abort/scrub on RX cap exhaustion or malformed post-handshake `KeyUpdate`; `master_secret` and `sf_transcript_hash` are scrubbed on entering `CONNECTED` (preserving post-`KeyUpdate` forward secrecy); receiving `KeyUpdate(request_update=1)` sets `pending_key_update_tx = 1U`, blocking `tls13_app_send` until answered with `KeyUpdate(0)`; per-key AEAD sequence cap enforced at `TLS13_MAX_APP_SEQ = 1ULL << 24` | Enforces deterministic static bounds for WP/RTE, Eva, and Rocq proofs while preserving RFC 8446 forward secrecy, `KeyUpdate` reply obligation, and AEAD record-limit safety |
| **Application Payload Bound & Scrubbing Boundary** | Up to `16384B` per TLSInnerPlaintext (`TLS13_MAX_PLAINTEXT_BYTES`) | Bounded **`TLS13_MAX_APP_PAYLOAD_LEN = 4096U`** (and `TLS13_MAX_HS_RECORD_LEN = 4656U` for `4635B` ML-DSA-87 `CertificateVerify` + `1B` CT + `16B` GCM tag); oversized records emit `TLS13_ALERT_RECORD_OVERFLOW (22)`. Local temporary buffers in `tls13_state.c`, `tls13_client.c`, and `tls13_server.c` (including `tls13_transcript_snapshot` `copy.h`) use DSE-resistant `volatile` / `aes256_secure_zero` scrubbing; the read-only sibling `sha3-kdf-case-study/c/hmac_hkdf.c` internal stack scrubbing remains at its upstream certified boundary | Keeps stack frames statically bounded with zero dynamic allocation (`malloc`/`free` forbidden) across WP, Eva, and CompCert 3.18, while keeping all 6 sibling case studies strictly unmodified |
| **KAT Inspection Fields** | Flight buffers carry ciphertext records only | `tls13_client_flight_t.client_verify_data` and `tls13_server_flight_t.server_verify_data` expose the 48B `Finished` `verify_data` strictly for KAT cross-checking (never transmitted outside the encrypted `fin_enc`/`sf_enc` records) | Allows direct 3-way KAT digest assertions against NIST ACVP / Python / Rocq `verify_data` values |
| **`fc-certc` Companion Harness** | Multi-TU production library linking 25 C99 files across 7 case studies | Standalone single-TU ISO C99 companion harness ([tls13_cnsa2_certc_harness.c](./c/tls13_cnsa2_certc_harness.c)) mirroring wire validation, 146B CV input, SHA-384/HMAC/HKDF `Finished` & `"traffic upd"`, AES-256-GCM records, monotonic FSM, secret scrubbing, and 16-cap `KeyUpdate` | Explicitly distinguished from the multi-TU production library (which is verified via 7-build 3-arch CompCert/GCC/Clang KAT parity and full-TU WP + RTE) |

---

## Verification Boundary: WP + RTE vs Rocq 9.2 vs KATs / `fc-certc`

To keep assurance claims strictly bounded to what each tool proves:

| Property Class | Frama-C WP + RTE (`c/*.[ch]`) | Rocq `9.2` (`rocq/*.v`) | Multi-TU KATs & `fc-certc` |
| :--- | :--- | :--- | :--- |
| **C99 Memory Safety, Separation & Termination** | **Proved** across all 4 production TUs (`8,635` JSON / `8,691` log goals, 0 Z3 `4.13.3` goals, `1,843/1,843` smoke-tests) | N/A (functional specification) | Reinforced by 7-build CompCert/GCC/Clang execution + 0 Eva alarms on `certc` harness |
| **Canonical Wire Framing, Error Codes & Downgrade/HRR Guards** | **Proved** (`<==>` contracts on `ClientHello`, `ServerHello`, `check_server_random`, `Certificate`, `CertificateVerify`, `Finished`, `KeyUpdate`, `Alert` level check) | **Proved** (round-trips, downgrade/HRR/sig_alg/flag/alert-level rejection) | Cross-checked by `31/31` manifest vectors + 4 wire mutants |
| **Strict Monotonic FSM, Mandatory RPK Pinning & `KeyUpdate` Obligations** | **Proved** (`Tls13ConnValid`, `peer_pk[i] == \old(expected_peer_pk[i])`, `pending_key_update_tx`, `<= 16` cap, `<= 2^24` seq cap, fail-closed `abort`/`close`) | **Proved** (inductive `proto_step`/`reachable` invariant, anti-skip theorems, `conn_valid` preservation) | Cross-checked by attack KATs + 11 FSM/scrubbing/pinning mutants |
| **Secret Scrubbing (`ephem`, `hs_keys`, `master_secret`, `sf_transcript_hash`, `app_keys`)** | **Proved** (`Tls13BytesZero` in `Tls13ConnValid` on `CONNECTED`/`CLOSED`/`ERROR`, plus temp struct scrubbing `ensures`) | **Proved** (`abort_zeroizes_all_secrets`, `close_zeroizes_all_secrets`, `connected_scrubs_handshake_secrets`) | Runtime byte-zero assertions in KAT harness + 3 scrubbing mutants |
| **End-to-End Cryptographic Transcript, Key Agreement & GCM Forgery Rejection** | Composes sibling primitive contracts (`Bytes48ValidScalar`, `HybridClientShareValid`, `TLS13_AadValid`, `aes256_ct_memeq`); full algebraic handshake equivalence is **not** restated in ACSL | **Proved** (`honest_handshake_transcript_and_key_agreement`, `honest_mtls_handshake_transcript_and_key_agreement`, `app_recv_rejects_forged_record` via `Aes256GcmSpec.gcm_open_rejects_forged_tag`, `key_update_peer_agreement`, `close_notify_peer_shutdown`) | End-to-end 1-RTT server-auth & mTLS C99 execution verified against Python + ACVP across 3 architectures |
| **C-to-ELF Compiler Preservation (`fc-certc` / CompCert)** | N/A | N/A | **7 / 7** 3-arch KAT parity on multi-TU production library + **3 / 3** `fc-certc` certificates (`36/55` `CertifiedEvaChecker`, `19/55` `outside_fragment`) on single-TU harness |

---

## Architecture & Verification Stack Summary

| Dimension | Specification / Implementation Detail |
| :--- | :--- |
| **C99 Core & Types** | [tls13_cnsa2_types.h](./c/tls13_cnsa2_types.h): Pure ISO C99, zero `__uint128_t`, zero dynamic allocation, zero pointer-aliasing casts, zero bitfields, `94` locked integer macros + `5` byte-initializer macros, zero macro collisions across all 6 sibling header directories, and pointer-free `tls13_conn_t` (`33` fields including `pending_key_update_tx`) |
| **Layer 1: Canonical Wire Codecs** | [tls13_wire_spec.h](./c/tls13_wire_spec.h), [tls13_wire.c](./c/tls13_wire.c): Canonical encode/decode with `<==>` ACSL validity predicates (`Tls13ClientHelloValid`, `Tls13ServerHelloValid`) for `ClientHello` (`1745B`), `ServerHello` (`1723B`), `EncryptedExtensions` (`6B`), `CertificateRequest` (`15B`), custom raw-key `Certificate` (`2605B`), `CertificateVerify` (`4635B`), `Finished` (`52B`), `KeyUpdate` (`5B`), `Alert` (`2B` with strict `level in {1, 2}` validation), `tls13_check_server_random`, `tls13_build_cv_input` (`146B` with proved server/client disjointness), and `tls13_compute_finished` |
| **Layer 2: Connection State, Transcript & KeyUpdate** | [tls13_state_spec.h](./c/tls13_state_spec.h), [tls13_state.c](./c/tls13_state.c): Closed ACSL `Tls13ConnValid` invariant (enforcing `master_secret` and `sf_transcript_hash` scrubbed in `CONNECTED`/`CLOSED`/`ERROR`, `pending_key_update_tx <= 1`), `tls13_conn_init`, pre-handshake-gated `tls13_conn_pin_peer_pk`, `aes256_secure_zero` + volatile secret scrubbing, fail-closed `tls13_conn_abort` / `tls13_conn_close`, non-mutating volatile-scrubbed SHA-384 transcript snapshots, and bounded TX/RX `"traffic upd"` ratchets preserving the untouched peer traffic secret with `seq = 0` reset |
| **Layer 3: Client Handshake FSM** | [tls13_client_spec.h](./c/tls13_client_spec.h), [tls13_client.c](./c/tls13_client.c): Strict monotonic client flights (`INIT -> C_WAIT_SH -> C_WAIT_EE -> C_WAIT_CR_OR_CERT -> [C_WAIT_CERT] -> C_WAIT_CV -> C_WAIT_FIN -> C_READY_FINISH -> CONNECTED`), immediate ephemeral secret scrub on `ServerHello`, mandatory fail-closed pinned peer RPK verification, ML-DSA-87 `CertificateVerify` check, constant-time `Finished` MAC check, encrypted handshake alert decoding, and immediate `hs_keys` + `master_secret` + `sf_transcript_hash` scrub on `CONNECTED` |
| **Layer 4: Server Handshake FSM & Post-Handshake I/O** | [tls13_server_spec.h](./c/tls13_server_spec.h), [tls13_server.c](./c/tls13_server.c): Strict monotonic server flights (server-auth and mTLS with mandatory client RPK pinning), ML-DSA-87 signing & client verification, immediate `hs_keys` + `master_secret` + `sf_transcript_hash` scrub on `CONNECTED`, and `CONNECTED`-gated `tls13_app_send`, `tls13_app_recv`, `tls13_send_key_update`, and `tls13_send_close_notify` enforcing `pending_key_update_tx`, `<= 2^24` AEAD sequence limit, `TLS13_ALERT_RECORD_OVERFLOW`, warning-only clean `close_notify`, and fail-closed post-handshake `KeyUpdate` abort |
| **Harnesses** | [tls13_cnsa2_kat_harness.c](./c/tls13_cnsa2_kat_harness.c) (multi-TU production KAT harness over all `31` manifest vectors + pinned-PK, forged client CV/Finished, RX 16-cap abort, malformed `KeyUpdate` abort, `pending_key_update_tx`, and secret-scrubbing assertions, emitting 64-hex `KAT_SUMMARY_DIGEST`) and standalone single-TU [tls13_cnsa2_certc_harness.c](./c/tls13_cnsa2_certc_harness.c) (`fc-certc` certification harness emitting `CERTC_DIGEST=43bc0919`) |
| **Closed Zero-Axiom ACSL** | Zero `axiom`/`axiomatic` blocks across all `11` C headers and source files (`c/*.[ch]`), verified by both [check_spec_sync.py](./scripts/check_spec_sync.py) and [run_wp_replay.sh](./scripts/run_wp_replay.sh) |
| **Rocq 9.2 Mathematical Proofs** | Track B `Tls13Cnsa2Verified` theory (`Stdlib`, `Flocq`, `compcert`, and all 6 sibling verified theories in [rocq/dune](./rocq/dune)) and [Audit.v](./rocq/Audit.v): **113 / 113 audited declarations** = **57 Theorems** + **56 Lemmas** (`34` universally quantified Theorems + `8` ground `vm_compute` KAT Theorems + `15` ground `vm_compute` negative-witness Theorems in [NegativeWitnesses.v](./rocq/NegativeWitnesses.v); `0 Admitted`, `0` custom axioms, 100% `Closed under the global context`) |
| **WP + RTE Proof Obligations** | **8,635 / 8,635 JSON goals** (**8,691 / 8,691 log goals**) proved 100% `Valid` across all 4 core C TUs (`tls13_wire.c` `942 / 972`, `tls13_state.c` `529 / 535`, `tls13_client.c` `3,044 / 3,054`, `tls13_server.c` `4,120 / 4,130`) using **`alt-ergo,cvc5` only (`0` goals proved by Z3 `4.13.3`)**, `12 / 12` canonical `.mlw`, `-wp-cache none`, exact goal accounting, non-ghost function coverage, `0` `WP_UNSOUND` diagnostics, and **1,843 / 1,843 `-wp-smoke-tests`** (`285 + 148 + 615 + 795`, `-wp-smoke-timeout 5`) passed identically on both `frama-c-verified` and upstream `frama-c` ([run_wp_replay.sh](./scripts/run_wp_replay.sh), [wp_scripts/README.md](./wp_scripts/README.md)) |
| **Adversarial Controls** | **15 / 15 single-defect C mutants** rejected 100% by both Frama-C WP (`15 / 15`, with `13 / 13` passing unmutated baselines under `alt-ergo,cvc5`) and the compiled KAT harness (`15 / 15` with `KAT FAILURE:` stderr) via [run_mutants.py](./scripts/run_mutants.py) + `15` Rocq negative-witness theorems ([NegativeWitnesses.v](./rocq/NegativeWitnesses.v)) |
| **Compiler Gap (C to ELF)** | **CompCert 3.18** (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`) + `gcc` (`-O0`/`-O2`) + `clang` (`-O0`/`-O2`) **7 / 7** parity on the multi-TU production KAT binary across `x86_64`, `aarch64`, `riscv64` (`KAT_SUMMARY_DIGEST=a36b357e44c3c2bfcbaad9f01755ef2f5df98211488b61b07a9a6f0c34532796`) + **3 / 3 `fc-certc` Assurance Certificates** on the standalone single-TU [tls13_cnsa2_certc_harness.c](./c/tls13_cnsa2_certc_harness.c) (`CERTC_DIGEST=43bc0919`, `0` Eva alarms, `CertifiedEvaChecker` **36 / 55** certified functions, `19 / 55` `outside_fragment` stateful/volatile/variable-length-HKDF functions per architecture) via [run_compcert_cert.py](./scripts/run_compcert_cert.py) |

---

## Pillar-by-Pillar Verification Pipeline

### Pillar 1: Provenance, 4-Way Spec Sync & Pure-Python Evaluator

Executed via [check_spec_sync.py](./scripts/check_spec_sync.py):

- Pins `7` sibling provenance manifests and `69 / 69` linked read-only C99 and Rocq 9.2 files across all `6` sibling case studies.
- Evaluates all `31 / 31` curated vectors across `wire_codecs` (`6`), `downgrade_and_validation` (`7`), `finished_and_key_update` (`5`, including `2` verbatim upstream NIST ACVP SHA-384 KDF fixtures), `server_auth_handshake` (`4`), `mtls_handshake` (`3`), and `state_machine_attacks` (`6`).
- Audits 4-way synchronization across Manifest/Python, C99 (`94` locked macros, `5` byte-init macros, `33` `tls13_conn_t` fields, `0` macro collisions in [tls13_cnsa2_types.h](./c/tls13_cnsa2_types.h)), closed ACSL across all `11` `c/*.[ch]` files, and Rocq 9.2 (`94 / 94` matched constants in `rocq/*.v`, full comment-stripped section-depth/plural-keyword hygiene), plus exact keyset and byte-size SHA-256 verification (including [test_tls13_cnsa2_case_study.py](./tests/test_tls13_cnsa2_case_study.py)).

### Pillar 2: Rocq 9.2 Mathematical Proofs & `Print Assumptions` Audit

Executed via [rocq/verify.sh](./rocq/verify.sh) over `Tls13Cnsa2Verified` with [rocq/dune](./rocq/dune) composing all `6` read-only sibling Rocq theories (`P384Verified`, `Sha3KdfVerified`, `Mlkem1024Verified`, `SecP384r1Mlkem1024Verified`, `Aes256GcmVerified`, `Mldsa87Verified`). Verifies `0 Admitted`, `0` custom axioms, exact set equality between `Audit.v` `Print Assumptions` targets and all declared `Theorem`/`Lemma`/`Corollary`/`Proposition`/`Fact` identifiers (0 duplicates), and 100% `Closed under the global context` across **113 / 113 declarations** (`57` Theorems + `56` Lemmas):

- **34 Universally Quantified Theorems**:
  - [Tls13WireSpec.v](./rocq/Tls13WireSpec.v): `17` universal Theorems, `15` Lemmas (`ClientHello`/`ServerHello`/`EncryptedExtensions`/`CertificateRequest` (`<==>`)/`Certificate`/`CertificateVerify`/`Finished`/`KeyUpdate`/`Alert` round-trips, TLS 1.2/1.1 downgrade & HRR rejection, `KeyUpdate` invalid-flag rejection, `Alert` invalid-level rejection, `146B` CV input length, universal server/client CV signing-input disjointness, and non-`0x0906` signature algorithm rejection).
  - [Tls13StateSpec.v](./rocq/Tls13StateSpec.v): `11` universal Theorems, `38` Lemmas (`conn_valid` initialization and preservation across all FSM steps, inductive multi-step `proto_step`/`reachable` theorem proving every reachable `CONNECTED` state preserves `conn_valid` and executed verified `CertificateVerify` + `Finished` transitions, anti-skip proofs on client and mTLS server, `app_send`/`app_recv` rejection before `CONNECTED`, `abort`/`close` full secret scrubbing, `hs_keys` + `master_secret` + `sf_transcript_hash` scrubbing on `CONNECTED`, and `KeyUpdate` `"traffic upd"` ratchet + `seq = 0` reset + `16`-update cap).
  - [Tls13HandshakeSpec.v](./rocq/Tls13HandshakeSpec.v): `6` universal end-to-end Theorems, `3` Lemmas (proved `mldsa87_keygen_internal_lens` from `MldsaSpec.keygen_internal`, pointwise-signing `honest_handshake_transcript_and_key_agreement` and `honest_mtls_handshake_transcript_and_key_agreement` with pinned RPKs, `app_recv_send_roundtrip`, non-circular `app_recv_rejects_forged_record` over any forged 16B tag or modified AAD via `Aes256GcmSpec.gcm_open_rejects_forged_tag`, `key_update_peer_agreement`, and `close_notify_peer_shutdown`).
- **8 Ground `vm_compute` KAT Theorems** in [Tls13HandshakeSpec.v](./rocq/Tls13HandshakeSpec.v) (`14` Theorems total = `6` universal + `8` ground KATs).
- **15 Ground `vm_compute` Single-Defect Negative-Witness Theorems** in [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) (including `negative_witness_bad_signature`, `negative_witness_bad_finished`, and `negative_witness_peer_pk_mismatch`), all audited in [Audit.v](./rocq/Audit.v).

### Pillar 3: Verified Frama-C 35.0 WP + RTE Replay & Upstream Cross-Replay

Executed via [run_wp_replay.sh](./scripts/run_wp_replay.sh) across all 4 core C translation units ([tls13_wire.c](./c/tls13_wire.c), [tls13_state.c](./c/tls13_state.c), [tls13_client.c](./c/tls13_client.c), and [tls13_server.c](./c/tls13_server.c)) against all 6 sibling `-I` header directories, overlaying `12 / 12` canonical Rocq-proved `.mlw` theories into `-wp-share`, using **`alt-ergo,cvc5` only (`0` Z3 `4.13.3` goals)**, `-wp-cache none`, exact goal accounting (`len(goals) + Terminating + Unreachable == log_total`), non-ghost function WP-goal coverage, fail-closed `WP_UNSOUND` diagnostic scanning across both main and smoke logs, and isolated `-wp-smoke-tests -wp-smoke-timeout 5 -wp-prover alt-ergo,cvc5` vacuity checking. Replayed on both `frama-c-verified` (`framac-certc:local`) and upstream `frama-c` (`framac-dropin-src:local`) with bit-identical goal counts (`8,635 / 8,635` JSON, `8,691 / 8,691` log, `1,843 / 1,843` smoke-tests, `0` Z3 `4.13.3` goals).

### Pillar 4: Adversarial 15-Mutant Fail-Closed Rejection Suite

Executed via [run_mutants.py](./scripts/run_mutants.py): verifies `13 / 13` passing unmutated WP baselines under `alt-ergo,cvc5` at the exact mutant timeout (`15s`), then tests `15` isolated single-defect C mutants (`mut_downgrade_skip_tls12`, `mut_cv_context_prefix`, `mut_cv_sig_alg_skip`, `mut_skip_state_cv_guard`, `mut_finished_skip_ct_memeq`, `mut_abort_skip_zeroize`, `mut_connected_skip_hs_scrub`, `mut_key_update_skip_seq_reset`, `mut_key_update_allow_flag_2`, `mut_app_send_before_connected`, `mut_peer_pk_pin_bypass`, `mut_server_mtls_skip_cv_guard`, `mut_app_recv_ku_fail_open`, `mut_hrr_rejection_bypass`, and `mut_connected_skip_ms_scrub`) against both Frama-C WP (`15 / 15` rejected on semantic contract goals) and the compiled multi-TU KAT harness (`15 / 15` rejected with `"KAT FAILURE:"` stderr).

### Pillar 5: CompCert 3.18 7-Build 3-Arch Parity & 3 / 3 `fc-certc` Assurance Certificates

Executed via [run_compcert_cert.py](./scripts/run_compcert_cert.py):

- **Multi-TU Production KAT Binary (7-Build 3-Arch Parity)**: Compiles and executes [tls13_cnsa2_kat_harness.c](./c/tls13_cnsa2_kat_harness.c) linked with the 4 production TLS 1.3 TUs (`tls13_wire.c`, `tls13_state.c`, `tls13_client.c`, `tls13_server.c`) plus all 21 read-only sibling C files across `p384`, `sha3-kdf`, `mlkem1024`, `secp384r1-mlkem1024`, `aes256-gcm`, and `mldsa87` across 7 builds (`ccomp -fstruct-passing`, `ccomp-aarch64 -fstruct-passing`, `ccomp-riscv64 -fstruct-passing`, `gcc -O0`, `gcc -O2`, `clang -O0`, `clang -O2`), verifying `readelf -h` `e_machine` headers (under QEMU user-mode for `aarch64` and `riscv64`) and 7/7 identical `KAT_SUMMARY_DIGEST`.
- **Standalone Single-TU `fc-certc` Certification Harness**: Certifies [tls13_cnsa2_certc_harness.c](./c/tls13_cnsa2_certc_harness.c) — a standalone single-TU certification harness distinct from the multi-TU production library — across `x86_64-linux`, `aarch64-linux`, and `riscv64-linux` (`--cert-eva --qemu-digest --slevel 256`), emitting JSON and HTML Assurance Certificates under `reports/certs/` with `0` Eva alarms, verified `elf_arch_verified == true`, and identical `CERTC_DIGEST=43bc0919`.
  - **`CilClightBridge_core` Translation Validation**: `55 / 55` functions checked (`status: "ok"`) across all 3 architectures.
  - **`CertifiedEvaChecker` Coverage**: **`36 / 55` functions certified** (`65.5%`) identically across `x86_64-linux`, `aarch64-linux`, and `riscv64-linux`, including all pure scalar helpers, SHA-384 / HMAC-SHA-384 compression and hashing, all AES-256 / GF(2^8) / GF(2^128) / GHASH / GCTR primitives, `certc_tls13_make_nonce`, all wire validation functions (`certc_check_server_random`, `certc_validate_client_hello_hdr`, `certc_validate_server_hello_hdr`, `certc_validate_cv_hdr`, `certc_validate_key_update_flag`), `certc_build_cv_input`, and `certc_conn_init`.
  - **`outside_fragment` Functions (`19 / 55` per architecture, stateful/volatile/variable-length-HKDF boundary)**:
    - `zero_bytes` (`CertifiedEvaLower` `VolatileMismatch`: intentional DSE-resistant `volatile uint8_t *` secret scrubbing).
    - `certc_hkdf_expand_label` (`CertifiedEvaRelChecker` `ControlFlowMismatch`: variable-length `HkdfLabel` buffer assembly feeding `certc_hmac_sha384`).
    - Direct/transitive callers of `zero_bytes` and/or `certc_hkdf_expand_label` (`CertifiedEvaLower` `UnresolvedExtern`): `certc_compute_finished`, `gcm_seal_iv96`, `gcm_open_iv96`, `certc_tls13_record_protect`, `certc_tls13_record_unprotect`, `certc_conn_zeroize_ephem`, `certc_conn_zeroize_hs`, `certc_conn_zeroize_app`, `certc_conn_abort`, `certc_conn_close`, `certc_client_step_hs_msg`, `certc_client_finish_to_connected`, `certc_server_step_client_msg`, `certc_key_update_tx`, `certc_app_send_record`, `certc_app_recv_record`, `main`.

### Pillar 6: Master Aggregation & Checksum Pinning

Executed via [run_all_offline.sh](./scripts/run_all_offline.sh): aggregates all pillar reports into `reports/tls13_cnsa2_case_study_report.json` and pins/verifies all tracked artifacts (including `reports/wp_upstream_cross_replay_report.json` and `tests/test_tls13_cnsa2_case_study.py`) in `reports/SHA256SUMS.json`.

---

## Offline Reproduction Commands

All Docker certification runs use `--network=none` + `docker cp` (never `-v` bind mounts on OneDrive). Stage all `6` read-only sibling case studies alongside `wp-why3-proofcheck/mlw_sync` and `cil-clight-bridge` from a sibling checkout of `Harvester57/Frama-C-verification`.

### 1. Full 6-Pillar Offline Certification (`framac-certc:local`)

```powershell
$cid = docker create --network=none framac-certc:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/tls13 /tmp/work/tls13-cnsa2-case-study && cp -r /tmp/p384 /tmp/work/p384-case-study && cp -r /tmp/sha3 /tmp/work/sha3-kdf-case-study && cp -r /tmp/mlkem /tmp/work/mlkem1024-case-study && cp -r /tmp/hybrid /tmp/work/secp384r1-mlkem1024-case-study && cp -r /tmp/aes /tmp/work/aes256-gcm-case-study && cp -r /tmp/mldsa /tmp/work/mldsa87-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && cp -r /tmp/bridge /tmp/work/cil-clight-bridge && chmod -R u+w /tmp/work && timeout -k 10 5400 bash /tmp/work/tls13-cnsa2-case-study/scripts/run_all_offline.sh'
docker cp tls13-cnsa2-case-study "${cid}:/tmp/tls13"
docker cp p384-case-study "${cid}:/tmp/p384"
docker cp sha3-kdf-case-study "${cid}:/tmp/sha3"
docker cp mlkem1024-case-study "${cid}:/tmp/mlkem"
docker cp secp384r1-mlkem1024-case-study "${cid}:/tmp/hybrid"
docker cp aes256-gcm-case-study "${cid}:/tmp/aes"
docker cp mldsa87-case-study "${cid}:/tmp/mldsa"
docker cp ../Frama-C-Verification/wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker cp ../Frama-C-Verification/cil-clight-bridge "${cid}:/tmp/bridge"
docker start -a $cid
docker cp "${cid}:/tmp/work/tls13-cnsa2-case-study/reports" tls13-cnsa2-case-study/
docker rm -f $cid
```

### 2. Upstream Frama-C WP Cross-Replay (`framac-dropin-src:local`) & Post-Replay Re-Pinning

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/tls13 /tmp/work/tls13-cnsa2-case-study && cp -r /tmp/p384 /tmp/work/p384-case-study && cp -r /tmp/sha3 /tmp/work/sha3-kdf-case-study && cp -r /tmp/mlkem /tmp/work/mlkem1024-case-study && cp -r /tmp/hybrid /tmp/work/secp384r1-mlkem1024-case-study && cp -r /tmp/aes /tmp/work/aes256-gcm-case-study && cp -r /tmp/mldsa /tmp/work/mldsa87-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && chmod -R u+w /tmp/work && FRAMA_C_BIN=frama-c timeout -k 10 4200 bash /tmp/work/tls13-cnsa2-case-study/scripts/run_wp_replay.sh --out /tmp/work/wp_upstream_cross_replay_report.json'
docker cp tls13-cnsa2-case-study "${cid}:/tmp/tls13"
docker cp p384-case-study "${cid}:/tmp/p384"
docker cp sha3-kdf-case-study "${cid}:/tmp/sha3"
docker cp mlkem1024-case-study "${cid}:/tmp/mlkem"
docker cp secp384r1-mlkem1024-case-study "${cid}:/tmp/hybrid"
docker cp aes256-gcm-case-study "${cid}:/tmp/aes"
docker cp mldsa87-case-study "${cid}:/tmp/mldsa"
docker cp ../Frama-C-Verification/wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker start -a $cid
docker cp "${cid}:/tmp/work/wp_upstream_cross_replay_report.json" tls13-cnsa2-case-study/reports/
docker rm -f $cid

# Re-pin SHA256SUMS.json and refresh spec_sync_report.json after adding the upstream cross-replay report
$env:PYTHONIOENCODING="utf-8"
python tls13-cnsa2-case-study/scripts/check_spec_sync.py --write-sums
python tls13-cnsa2-case-study/scripts/check_spec_sync.py --verify-sums --out tls13-cnsa2-case-study/reports/spec_sync_report.json
python tls13-cnsa2-case-study/scripts/check_spec_sync.py --write-sums
python tls13-cnsa2-case-study/scripts/check_spec_sync.py --verify-sums
```

### 3. Host Verification, Lint, and Type Gates

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest tls13-cnsa2-case-study/tests -v
python -m ruff check tls13-cnsa2-case-study/tests tls13-cnsa2-case-study/scripts
python -m ruff format --check tls13-cnsa2-case-study/tests tls13-cnsa2-case-study/scripts
python -m mypy tls13-cnsa2-case-study/tests tls13-cnsa2-case-study/scripts
python tls13-cnsa2-case-study/scripts/check_spec_sync.py --verify-sums
```
