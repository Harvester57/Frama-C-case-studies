# Formally Verified ANSSI `x509-parser` Re-Verification & Modern Certification Case Study (`anssi-x509-case-study/`)

An open-source, strictly offline, end-to-end formal re-verification and modern certification of the upstream French Cybersecurity Agency (**ANSSI**) ISO C99 X.509v3 certificate and X.509v2 CRL parser ([ANSSI-FR/x509-parser](https://github.com/ANSSI-FR/x509-parser) @ commit `6f3bae3c52989180df6af46da1acb0329315b82a`, dual GPLv2/BSD [LICENSE](./reference/LICENSE)), upgraded from **Frama-C 18 (Argon)** to **Frama-C 35.0** with **zero soundness caveats**, closed zero-axiom ACSL functional contracts, **Rocq 9.2** mathematical proofs, **10/10** adversarial mutant rejection, **NIST P-384 / SHA-384** cryptographic signature verification composed with our read-only sibling case studies, **CompCert 3.18** 3-architecture parity, and **3/3 `fc-certc`** Assurance Certificates.

This case study composes **two** previously certified sibling cryptographic case studies strictly read-only with zero modifications to their source or report trees:

- [p384-case-study](../p384-case-study/README.md): NIST P-384 (`secp384r1`) prime-field arithmetic, constant-time scalar multiplication, curve operations, and FIPS 186-5 ECDSA verification (`p384_field`, `p384_scalar`, `p384_curve`, `p384_ecdsa`).
- [sha3-kdf-case-study](../sha3-kdf-case-study/README.md): FIPS 180-4 SHA-384 hashing (`sha384_core`).

---

## ANSSI Frama-C 18 vs. Frama-C 35.0 Hardening Comparison

Upstream `ANSSI-FR/x509-parser` (`11` source/header files, `19,953` baseline LOC) is a landmark industrial Frama-C codebase originally verified on Frama-C 18 (Argon) by chaining `-eva` into `-wp`. Re-verifying the complete 5-file library on Frama-C 35.0 exposed historical soundness gaps and modern WP diagnostics that this case study systematically eliminates while preserving every public API signature, struct field name, and `TEMPORARY_LAXIST_*` default verbatim (every hunk is audited in [UPSTREAM_HARDENING_DIFF.md](./reference/UPSTREAM_HARDENING_DIFF.md)):

| Verification Dimension | Upstream ANSSI (`Frama-C 18 / Argon`) | This Case Study (`Frama-C 35.0` Modern Certification) |
| :--- | :--- | :--- |
| **Eva / WP Isolation** | Chained `-eva` -> `-wp` in a single session (WP skipped properties Eva marked Valid under a synthetic harness) | **Strict isolation (`eva_wp_chaining: false`)**: full `-wp -wp-rte` run standalone; Eva-only `\initialized(...)` assertions preserved behind `#ifdef X509_EVA_PASS` |
| **C `union` Soundness (`[wp:unsupported:union]`)** | `spki_params` and `sig_params` declared as C `union`s -> **300 `[wp:unsupported:union]`** warnings under Frama-C 35.0 Typed memory model | Converted `spki_params` and `sig_params` to `struct` with identical member names -> **0 `[wp:unsupported:union]`** diagnostics |
| **Memory Model & Assigns Hygiene** | Non-const static OID/algorithm pointer arrays -> **23 `Memory model hypotheses`** and **24 `pedantic-assigns`** warnings | Added `const * const` qualifiers and tightened `\separated`/`\from` clauses -> **0 `Memory model hypotheses`**, **0 `pedantic-assigns`**, **0 `WP_UNSOUND`** diagnostics |
| **Why3 Prover Theories** | Unchecked bundled Frama-C 18 `.mlw` theories | **12 / 12 canonical Rocq-proved `.mlw` theories** overlaid into staged `-wp-share` |
| **SMT Solver Soundness & Caching** | Legacy Alt-Ergo / Z3 mix | **`alt-ergo,cvc5` only (`0` Z3 `4.13.3` goals)**, `-wp-cache none`, exact goal accounting |
| **Vacuity & Cross-Replay Auditing** | No `-wp-smoke-tests` vacuity pass; single Frama-C build | Isolated **`-wp-smoke-tests`** (`-wp-smoke-timeout 5`, `alt-ergo,cvc5`) + bit-identical **upstream Frama-C cross-replay** (`frama-c-verified` vs `frama-c`) |
| **Functional Contracts & Termination** | Primarily memory-safety / RTE contracts | Strengthened closed **zero-axiom** ACSL contracts (`terminates \true; exits \false;`, canonical DER length/tag/integer/trailing-byte/sigAlg-match/relaxed-`eaten` postconditions) |
| **Mathematical Spec Proofs (Rocq)** | None | **Rocq 9.2** (`AnssiX509Verified`): universally quantified DER codec & X.509v3/CRLv2 grammar theorems + manifest `vm_compute` KATs + negative witnesses (`0 Admitted`, `0` custom axioms, 100% `Closed under the global context`) |
| **Adversarial Mutant Testing** | None | **10 / 10 single-defect C mutants** rejected by both Frama-C WP (`alt-ergo,cvc5`, with passing unmutated baselines) and the compiled multi-TU KAT harness |
| **Cryptographic PKI Bridge** | Parser outputs raw DER slices only (no signature verification) | Composed read-only with verified [p384-case-study](../p384-case-study/README.md) + [sha3-kdf-case-study](../sha3-kdf-case-study/README.md) to verify genuine **ECDSA P-384 / SHA-384** signatures over parsed Root CA cert, Leaf cert, and X.509v2 CRLs |
| **Compiler Gap (C to ELF)** | Standard GCC build only | **CompCert 3.18** 7-build 3-architecture parity (`x86_64`, `aarch64`, `riscv64`, GCC/Clang `-O0`/`-O2`) on the 11-TU production KAT binary + **3 / 3 `fc-certc`** Assurance Certificates on standalone [anssi_x509_certc_harness.c](./c/anssi_x509_certc_harness.c) |

---

## Reference Provenance & Vector Scope

All provenance anchors and `33` curated deterministic DER / X.509v3 / X.509v2 CRL vectors are pinned offline in [ANSSI_X509_MANIFEST.json](./reference/ANSSI_X509_MANIFEST.json):

- **Upstream ANSSI Provenance**: Exact commit `6f3bae3c52989180df6af46da1acb0329315b82a` of `ANSSI-FR/x509-parser`, pinning SHA-256 digests, byte sizes, and line counts for [LICENSE](./reference/LICENSE), `Makefile`, and all `11` upstream `src/x509-*.{c,h}` files (`19,953` baseline LOC). All `20` ANSSI `TEMPORARY_LAXIST_*` configuration macros in [x509-config.h](./c/x509-config.h) are preserved verbatim.
- **Read-Only Sibling Anchors**: `3` sibling provenance manifests and `19 / 19` SHA-256-pinned C99 files across [p384-case-study](../p384-case-study/README.md) and [sha3-kdf-case-study](../sha3-kdf-case-study/README.md).
- **33 Curated Deterministic Vectors** (cross-checked identically across the independent pure-Python evaluator in [check_spec_sync.py](./scripts/check_spec_sync.py) and the compiled multi-TU C99 KAT harness [anssi_x509_kat_harness.c](./c/anssi_x509_kat_harness.c)):
  - `der_primitives` (`12`): `get_length` (short/long/indefinite `0x80`/non-minimal 1b-4b/5b/overflow), `parse_id_len`, `parse_integer` / `parse_non_negative_integer` (canonical/negative/empty/non-minimal), `parse_boolean`, `parse_null`, `bufs_differ`, and `time_components_to_comparable_u64`.
  - `x509_certs_valid` (`4`): genuine self-signed ECDSA P-384/SHA-384 Root CA cert (`519B`), CA-signed P-384/SHA-384 Leaf cert (`567B`), self-signed ECDSA P-256/SHA-256 cert (`325B`), and Ed25519 cert (`267B`).
  - `x509_certs_invalid` (`8`): trailing bytes, v2 version, outer vs inner `signatureAlgorithm` mismatch, indefinite length `0x80`, non-minimal length `0x81 0x03`, truncated cert, non-canonical critical boolean `0x01`, and inverted validity (`notBefore > notAfter`).
  - `x509_crls` (`5`): `2` genuine CA-signed X.509v2 P-384/SHA-384 CRLs (with and without `revokedCertificates`) + `3` invalid CRLs (trailing bytes, `signatureAlgorithm` mismatch, `thisUpdate >= nextUpdate`).
  - `relaxed_stream_and_null` (`4`): `parse_x509_cert_relaxed` (`eaten=519`), `parse_x509_crl_relaxed` (`eaten=319`), non-SEQUENCE returning `+1`, and `17` defensive `NULL`/zero-length checks.

---

## Standalone `fc-certc` Companion Harness Scope Disclosure

The `fc-certc` translation-validation certificates under `reports/certs/` certify [anssi_x509_certc_harness.c](./c/anssi_x509_certc_harness.c), which is a **standalone single-TU ISO C99 certification harness** explicitly distinct from the `20k`-LOC multi-TU ANSSI production library (`c/x509-*.c`):

- Mirrors strict DER `get_length`, `parse_id_len`, `parse_integer`, `parse_boolean`, `parse_null`, UTCTime/`time_components_to_comparable_u64`, and `bufs_differ` codecs plus X.509v3 certificate and X.509v2 CRL outer SEQUENCE, version, trailing-byte, validity-order, extension-boolean, `signatureAlgorithm`-match, and relaxed-stream checks over the concrete manifest DER vectors.
- Written with zero struct-by-value passing/returning, zero 2D arrays, zero short-circuit `&&`/`||` inside `if` conditions, and explicitly zero-initialized buffers so `CilClightBridge_core`, `CertifiedEvaChecker`, and CompCert 3.18 certify cleanly with `0` Eva alarms (`--slevel 256`) across `x86_64-linux`, `aarch64-linux`, and `riscv64-linux`.
- The multi-TU production ANSSI library (`x509-utils.c`, `x509-common.c`, `x509-crl-parser.c`, `x509-cert-parser.c`, `x509-parser.c`) linked with the sibling P-384 and SHA-384 C libraries (`11` C TUs total) is independently verified via full-TU Frama-C 35.0 WP + RTE (replayed on both `frama-c-verified` and upstream `frama-c`), the 10-mutant suite, and 7-build 3-architecture CompCert 3.18 / GCC / Clang KAT parity (`KAT_SUMMARY_DIGEST`).

---

## Pillar-by-Pillar Verification Pipeline

### Pillar 1: Provenance, Constant/OID Sync & Pure-Python Evaluator

Executed via [check_spec_sync.py](./scripts/check_spec_sync.py): verifies [LICENSE](./reference/LICENSE) verbatim, audits all `11` `c/x509-*.{c,h}` files against upstream baseline provenance (recording `hardened_files` and requiring [UPSTREAM_HARDENING_DIFF.md](./reference/UPSTREAM_HARDENING_DIFF.md)), verifies `20` verbatim `TEMPORARY_LAXIST_*` knobs in [x509-config.h](./c/x509-config.h), pins `3` sibling manifests and `19 / 19` sibling C/H files, evaluates all `33 / 33` manifest vectors with independent pure-Python DER/X.509/CRL/P-384/P-256 verification, checks closed ACSL/Rocq/LF/emoji/Markdown hygiene, and writes/verifies `reports/SHA256SUMS.json`.

### Pillar 2: Rocq 9.2 Mathematical Proofs & `Print Assumptions` Audit

Executed via [rocq/verify.sh](./rocq/verify.sh) over Track B theory `AnssiX509Verified`: **73 / 73 audited declarations** (**49 Theorems** + **24 Lemmas**, `0 Admitted`, `0` custom axioms, 100% `Closed under the global context`):

- **26 Universally Quantified Theorems**: `14` in [DerCodecSpec.v](./rocq/DerCodecSpec.v) (`bufs_differ_iff_neq`, `der_len_encode_decode_id`, `der_len_canonical_unique`, `der_len_rejects_indefinite_0x80`, `der_len_rejects_nonminimal_{1b,2b,3b,4b}`, `der_id_len_bounds`, `der_int_canonical_unique`, `der_int_rejects_redundant_padding`, `der_bool_canonical_only_00_ff`, `der_null_exact_05_00`, `time_u64_strictly_monotonic`) and `12` in [X509GrammarSpec.v](./rocq/X509GrammarSpec.v) (strict trailing-byte rejection, v3 enforcement, `signatureAlgorithm` equality, slice bounds, and relaxed `eaten` bounds for both certs and CRLs).
- **8 Ground `vm_compute` KAT Theorems** in [X509GrammarSpec.v](./rocq/X509GrammarSpec.v) anchored directly to the manifest DER primitives, P-384 Root CA, P-384 Leaf, P-256, Ed25519, both P-384 CRLs, and relaxed streaming vectors.
- **15 Concrete Negative-Witness Theorems** in [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) plus **24 supporting Lemmas**, all exhaustively audited via `Print Assumptions` set-equality in [Audit.v](./rocq/Audit.v).

### Pillar 3: Verified Frama-C 35.0 WP + RTE Replay & Upstream Cross-Replay

Executed via [run_wp_replay.sh](./scripts/run_wp_replay.sh) (see also [wp_scripts/README.md](./wp_scripts/README.md)): overlays `12 / 12` canonical Rocq-proved `.mlw` theories into `-wp-share`, enforces `eva_wp_chaining: false`, `-wp-no-init-const`, `-wp-cache none`, **`alt-ergo,cvc5` only (`0` Z3 `4.13.3` goals)**, exact goal accounting (`14,767 / 14,767` JSON valid + `48` Terminating + `48` Unreachable = `14,863 / 14,863` log goals), fail-closed `WP_UNSOUND` diagnostic gate (`0` warnings), and isolated `-wp-smoke-tests -wp-smoke-timeout 5` vacuity pass across all `9` public API entry points (`73 / 73` passed, `0` doomed), cross-replayed bit-identically on both `frama-c-verified` (`framac-certc:local`) and upstream `frama-c` (`framac-dropin-src:local`).

### Pillar 4: Adversarial 10-Mutant Fail-Closed Rejection Suite

Executed via [run_mutants.py](./scripts/run_mutants.py): verifies unmutated WP baselines under `alt-ergo,cvc5`, then runs `10` isolated single-defect C mutants (`mut_bufs_differ_skip_last`, `mut_get_length_allow_indefinite`, `mut_get_length_allow_nonminimal_1b`, `mut_get_length_allow_overflow`, `mut_parse_id_len_skip_tag`, `mut_parse_integer_nonminimal`, `mut_cert_skip_trailing_check`, `mut_cert_skip_sig_alg_match`, `mut_crl_skip_trailing_check`, `mut_relaxed_bad_eaten`) against both Frama-C WP (`10 / 10` semantic contract rejections) and the compiled 11-TU KAT harness (`10 / 10` `"KAT FAILURE:"` runtime rejections).

### Pillar 5: CompCert 3.18 7-Build 3-Arch Parity & 3 / 3 `fc-certc` Assurance Certificates

Executed via [run_compcert_cert.py](./scripts/run_compcert_cert.py): compiles and executes the 11-TU production KAT binary ([anssi_x509_kat_harness.c](./c/anssi_x509_kat_harness.c) + 5 ANSSI C TUs + 4 sibling P-384 TUs + 1 sibling SHA-384 TU) across 7 builds (`ccomp -fstruct-passing -O2`, `ccomp-aarch64 -fstruct-passing -O2`, `ccomp-riscv64 -fstruct-passing -O2`, `gcc -std=c99 -O0/-O2`, `clang -std=c99 -O0/-O2`) with verified ELF `e_machine` headers and 7/7 identical `KAT_SUMMARY_DIGEST=91524e98e4e9a60e6103a2eeac9a447b10f65eaa851ebff86e88156e9769852e`, plus certifies [anssi_x509_certc_harness.c](./c/anssi_x509_certc_harness.c) across `x86_64-linux`, `aarch64-linux`, and `riscv64-linux` with `fc-certc --cert-eva --qemu-digest --slevel 256` (`0` Eva alarms, `26 / 26` `CilClightBridge_core` checked, `16 / 26` `CertifiedEvaChecker` certified, `10 / 26` `outside_fragment`, identical `CERTC_DIGEST=e94d848c`).

### Pillar 6: Master Aggregation & Checksum Pinning

Executed via [run_all_offline.sh](./scripts/run_all_offline.sh): aggregates all pillar reports into `reports/anssi_x509_case_study_report.json` and pins/verifies all tracked artifacts in `reports/SHA256SUMS.json`.

---

## Offline Reproduction Commands

All Docker certification runs use `--network=none` + `docker cp` (never `-v` bind mounts on OneDrive). Stage read-only sibling case studies `p384-case-study` and `sha3-kdf-case-study` alongside `wp-why3-proofcheck/mlw_sync` and `cil-clight-bridge` from a sibling checkout of `Harvester57/Frama-C-verification`.

### 1. Full 6-Pillar Offline Certification (`framac-certc:local`)

```powershell
$cid = docker create --network=none framac-certc:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/anssi /tmp/work/anssi-x509-case-study && cp -r /tmp/p384 /tmp/work/p384-case-study && cp -r /tmp/sha3 /tmp/work/sha3-kdf-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && cp -r /tmp/bridge /tmp/work/cil-clight-bridge && chmod -R u+w /tmp/work && timeout -k 10 5400 bash /tmp/work/anssi-x509-case-study/scripts/run_all_offline.sh'
docker cp anssi-x509-case-study "${cid}:/tmp/anssi"
docker cp p384-case-study "${cid}:/tmp/p384"
docker cp sha3-kdf-case-study "${cid}:/tmp/sha3"
docker cp ../Frama-C-Verification/wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker cp ../Frama-C-Verification/cil-clight-bridge "${cid}:/tmp/bridge"
docker start -a $cid
docker cp "${cid}:/tmp/work/anssi-x509-case-study/reports" anssi-x509-case-study/
docker rm -f $cid
```

### 2. Upstream Frama-C WP Cross-Replay (`framac-dropin-src:local`) & Post-Replay Re-Pinning

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/anssi /tmp/work/anssi-x509-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && chmod -R u+w /tmp/work && FRAMA_C_BIN=frama-c timeout -k 10 4200 bash /tmp/work/anssi-x509-case-study/scripts/run_wp_replay.sh --out /tmp/work/wp_upstream_cross_replay_report.json'
docker cp anssi-x509-case-study "${cid}:/tmp/anssi"
docker cp ../Frama-C-Verification/wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker start -a $cid
docker cp "${cid}:/tmp/work/wp_upstream_cross_replay_report.json" anssi-x509-case-study/reports/
docker rm -f $cid

$env:PYTHONIOENCODING="utf-8"
python anssi-x509-case-study/scripts/check_spec_sync.py --write-sums
python anssi-x509-case-study/scripts/check_spec_sync.py --verify-sums --out anssi-x509-case-study/reports/spec_sync_report.json
python anssi-x509-case-study/scripts/check_spec_sync.py --write-sums
python anssi-x509-case-study/scripts/check_spec_sync.py --verify-sums
```

### 3. Host Verification, Lint, and Type Gates

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest anssi-x509-case-study/tests -v
python -m ruff check anssi-x509-case-study/tests anssi-x509-case-study/scripts
python -m ruff format --check anssi-x509-case-study/tests anssi-x509-case-study/scripts
python -m mypy anssi-x509-case-study/tests anssi-x509-case-study/scripts
python anssi-x509-case-study/scripts/check_spec_sync.py --verify-sums
```
