# Formally Verified RFC 10024 `SecP384r1MLKEM1024` + RFC 8446 TLS 1.3 HKDF-SHA-384 Case Study (`secp384r1-mlkem1024-case-study/`)

An open-source, strictly offline, end-to-end formally verified ISO C99 implementation of **IETF RFC 10024 `SecP384r1MLKEM1024`** (TLS 1.3 post-quantum/traditional hybrid key agreement, IANA named group `0x11ED`: 97-byte SEC 1 uncompressed NIST P-384 `0x04 || x || y` + 1,568-byte FIPS 203 ML-KEM-1024, yielding 1,665-byte client/server shares and an 80-byte shared secret `ss_ecdh[48] || ss_mlkem[32]`) wired directly into the **IETF RFC 8446 Section 7.1 / 7.3 TLS 1.3 HKDF-SHA-384 key schedule** (`TLS_AES_256_GCM_SHA384`, cipher suite `0x1302`).

This case study composes three previously certified sibling case studies read-only with zero modifications to their source or report trees:

- [p384-case-study](../p384-case-study/README.md): NIST P-384 field, scalar, and constant-time Renes-Costello-Batina curve arithmetic (`p384_field`, `p384_scalar`, `p384_curve`, `P384Verified`).
- [sha3-kdf-case-study](../sha3-kdf-case-study/README.md): FIPS 202 SHA-3/SHAKE sponge, FIPS 180-4 SHA-384, FIPS 198-1 HMAC-SHA-384, and RFC 5869 HKDF-SHA-384 (`sha3_keccak`, `sha384_core`, `hmac_hkdf`, `Sha3KdfVerified`).
- [mlkem1024-case-study](../mlkem1024-case-study/README.md): FIPS 203 ML-KEM-1024 NTT, codec, K-PKE, and Fujisaki-Okamoto KEM (`mlkem1024_ntt`, `mlkem1024_codec`, `mlkem1024_pke`, `mlkem1024_kem`, `Mlkem1024Verified`).

## Reference Provenance Anchors

All upstream commits, retained offline specifications, vector manifests, and 37 linked sibling C/Rocq/reference files are pinned in [PROVENANCE_MANIFEST.json](./reference/PROVENANCE_MANIFEST.json):

- **NSA Foundation Cryptol Reference**: `NationalSecurityAgency/Foundation@470fd9bf109e5d6efe4d721bc1da618d67642bc9` (P-384, SHA-3/SHAKE, SHA-384, HMAC).
- **Galois Cryptol ML-KEM Reference**: `GaloisInc/cryptol-specs@8b74f5fc2b77fc7bbb587ba2217990b1963e9d6c` (`Primitive/Asymmetric/KEM/ML_KEM/{README.md,Specification.cry,Instantiations/ML_KEM1024.cry,Tests/ML_KEM1024.cry}` + BSD-3-Clause `LICENSE` retained offline under [galois_mlkem_cryptol/](./reference/galois_mlkem_cryptol/README.md)).
- **NIST ACVP Reference**: `usnistgov/ACVP-Server@c719d09ba78c58c8a2083f0967c23fafb2e088bc` (`12` raw ACVP source files pinned, curated P-384 CDH + invalid-point vectors in [acvp_kas_ecc_p384.json](./reference/acvp_kas_ecc_p384.json), FIPS 203 ML-KEM-1024 vectors cross-pinned via [NIST_FIPS203_ACVP_MANIFEST.json](../mlkem1024-case-study/reference/NIST_FIPS203_ACVP_MANIFEST.json), and 2 NIST ACVP `TLS-v1.3-KDF-RFC8446` SHA2-384 vectors).
- **IETF Standards**: RFC 10024 (`SecP384r1MLKEM1024`, group `0x11ED`) and RFC 8446 Section 7.1 / 7.3 (`TLS_AES_256_GCM_SHA384`, cipher suite `0x1302`).

---

## Architecture & Verification Stack Summary

| Dimension | Specification / Implementation Detail |
| --- | --- |
| **C99 Core & Types** | [secp384r1_mlkem1024_types.h](./c/secp384r1_mlkem1024_types.h): Pure ISO C99, zero `__uint128_t`, zero dynamic allocation, zero pointer-aliasing casts, locked group/cipher IDs (`0x11ED`, `0x1302`), share/secret sizes (`97`, `1568`, `1665`, `48`, `32`, `80`), and CompCert 3.18 portability across `x86_64`, `aarch64`, and `riscv64` |
| **Layer 1: P-384 ECDH & SEC 1 Codec** | [p384_ecdh_spec.h](./c/p384_ecdh_spec.h), [p384_ecdh.c](./c/p384_ecdh.c): Constant-time canonical `< P384_MOD` guard enforced *before* `p384_fe_from_bytes`, constant-time `1 <= sk < N384_MOD` check, strict `0x04` uncompressed SEC 1 encode/decode, on-curve `p384_ec_is_point_affine`, CT scalar multiplication (`p384_ec_mult_ct`) with `Z != 0` check, and `secure_zero` cleanup |
| **Layer 2: RFC 10024 Hybrid KEM** | [secp384r1_mlkem1024_spec.h](./c/secp384r1_mlkem1024_spec.h), [secp384r1_mlkem1024.c](./c/secp384r1_mlkem1024.c): `secp384r1_mlkem1024_validate_client_share`, `client_keygen`, `server_encaps`, and `client_decaps` enforcing 1,665-byte shares (`97 + 1568`), 80-byte shared secret `ss_ecdh[48] \|\| ss_mlkem[32]`, `mlkem1024_check_ek`/`dk`, fail-closed zeroization on error, and FIPS 203 FO implicit rejection on tampered ML-KEM ciphertexts |
| **Layer 3: RFC 8446 TLS 1.3 HKDF-SHA-384** | [tls13_hkdf_sha384_spec.h](./c/tls13_hkdf_sha384_spec.h), [tls13_hkdf_sha384.c](./c/tls13_hkdf_sha384.c): Closed byte-exact `HkdfLabel` (`be16(L) \|\| len("tls13 "+label) \|\| "tls13 " \|\| label \|\| len(ctx) \|\| ctx`), `HKDF-Expand-Label`, `Derive-Secret`, Early Secret -> `derived` -> Handshake Secret -> `c hs traffic`/`s hs traffic` -> Master Secret -> `c ap traffic`/`s ap traffic` + 32-byte AES-256-GCM keys and 12-byte IVs, plus composed client/server end-to-end derivation |
| **Harnesses** | [secp384r1_mlkem1024_kat_harness.c](./c/secp384r1_mlkem1024_kat_harness.c) (78 verified KAT arrays across 5 valid + 4 invalid P-384 CDH vectors, RFC 10024 hybrid + FO implicit rejection, RFC 8446 TLS 1.3 schedule, and 2 NIST ACVP TLS-v1.3-KDF SHA2-384 vectors, emitting `SHA3-256` summary digest) and single-TU [secp384r1_mlkem1024_certc_harness.c](./c/secp384r1_mlkem1024_certc_harness.c) (`fc-certc` companion) |
| **Closed Zero-Axiom ACSL** | Zero `axiom`/`axiomatic` blocks across [p384_ecdh_spec.h](./c/p384_ecdh_spec.h), [secp384r1_mlkem1024_spec.h](./c/secp384r1_mlkem1024_spec.h), and [tls13_hkdf_sha384_spec.h](./c/tls13_hkdf_sha384_spec.h) |
| **Rocq 9.2 Mathematical Proofs** | Track B `SecP384r1Mlkem1024Verified` theory (`Stdlib` + `Flocq` + `coq-compcert.3.18` + `P384Verified` + `Sha3KdfVerified` + `Mlkem1024Verified`), **36 / 36** audited headline theorems `Closed under the global context` (`0 Admitted`, `0` custom axioms, `8` negative witnesses) |
| **WP + RTE Proof Obligations** | **1,222 / 1,222 JSON goals (`1,244 / 1,244` log goals) 100% `Valid`**, `12 / 12` canonical `.mlw`, `0` `WP_UNSOUND` diagnostics, and **364 / 364 `-wp-smoke-tests` passed** across all 3 core C TUs on both `frama-c-verified` and upstream `frama-c` |
| **Adversarial Controls** | **8 / 8 single-defect C mutants** rejected by both Frama-C WP (`8 / 8`) and the KAT harness (`8 / 8`) + **8 Rocq negative-witness theorems** ([NegativeWitnesses.v](./rocq/NegativeWitnesses.v)) |
| **Compiler Gap (C to ELF)** | **CompCert 3.18** (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`) + `gcc`/`clang` **7 / 7** parity across `x86_64`, `aarch64`, `riscv64` with identical 64-hex `SHA3-256` KAT digest `0905acc7bcf25cd8...` + **3 / 3 `fc-certc` Assurance Certificates** (`status: certified`, `bridge_status: ok`, `17 / 21` `CertifiedEvaChecker`-certified, digest `f3c77f31`) |
| **Full Offline Certification Time** | **563.921 seconds** unattended, strictly offline (`--network=none`) across all 6 pillars ([secp384r1_mlkem1024_case_study_report.json](./reports/secp384r1_mlkem1024_case_study_report.json)), pinned in [SHA256SUMS.json](./reports/SHA256SUMS.json) |

---

## Pillar-by-Pillar Verified Metrics

### Pillar 1: Multi-Source Provenance, 4-Way Sync & Pure-Python Evaluator

Executed via [check_spec_sync.py](./scripts/check_spec_sync.py) (report: [spec_sync_report.json](./reports/spec_sync_report.json)):

- Verifies [PROVENANCE_MANIFEST.json](./reference/PROVENANCE_MANIFEST.json): `NationalSecurityAgency/Foundation@470fd9bf`, `GaloisInc/cryptol-specs@8b74f5fc` (`5 / 5` retained ML-KEM Cryptol files with parsed parameters `n=256, q=3329, zeta=17, k=4, eta_1=2, eta_2=2, d_u=11, d_v=5`), `usnistgov/ACVP-Server@c719d09b` (`12` raw source files pinned), and `37 / 37` linked sibling C/Rocq/reference file SHA-256 and byte-size pins across `p384-case-study`, `sha3-kdf-case-study`, and `mlkem1024-case-study`.
- Runs an independent zero-dependency pure-Python evaluator across `5` valid P-384 CDH vectors, `4` invalid P-384 point vectors, scalar boundary rejections (`0`, `n`), the RFC 10024 `SecP384r1MLKEM1024` golden vector (plus tampered-ciphertext FO implicit rejection), the RFC 8446 Section 7.1 / 7.3 TLS 1.3 HKDF-SHA-384 key schedule, and `2` NIST ACVP `TLS-v1.3-KDF-RFC8446` SHA2-384 vectors.
- Synchronizes `17` C99 macros, `18` Rocq scalars, 48-byte `P384_P_BE` and `P384_N_BE`, 6-byte `"tls13 "` prefix, 48-byte `SHA-384("")`, `7` TLS 1.3 label strings, and `78 / 78` embedded byte arrays in [secp384r1_mlkem1024_kat_harness.c](./c/secp384r1_mlkem1024_kat_harness.c) across C99, ACSL, Rocq, and Python (`status: passed`).

### Pillar 2: Rocq 9.2 Mathematical Proofs & Print Assumptions Audit

Verified via [rocq/verify.sh](./rocq/verify.sh) (`The Rocq Prover, version 9.2.1`, Track B `SecP384r1Mlkem1024Verified` in [rocq/dune](./rocq/dune); report: [rocq_report.json](./reports/rocq_report.json)):

- **Build time**: `330.353s`
- **Audit result**: `0 Admitted`, `0` custom axioms, **36 / 36** audited theorems `Closed under the global context` in [Audit.v](./rocq/Audit.v).
- **Modules**:
  - [P384EcdhSpec.v](./rocq/P384EcdhSpec.v) (10 audited theorems): `p384_p_n_be_spec`, `bytes48_be_roundtrip`, `p384_uncompressed_roundtrip`, `p384_uncompressed_rejects_bad_tag`, `p384_uncompressed_rejects_noncanonical`, `p384_uncompressed_rejects_off_curve`, `p384_gen_mul_nonzero`, `p384_ecdh_ct_equiv`, `p384_ecdh_commutativity`, and `p384_ecdh_acvp_kat`.
  - [HybridKemSpec.v](./rocq/HybridKemSpec.v) (9 audited theorems): `hybrid_client_share_len_1665`, `hybrid_server_share_len_1665`, `hybrid_ss_len_80`, `hybrid_ss_sp800_56cr2_order`, `hybrid_client_server_agree`, `hybrid_mlkem_tamper_implicit_reject`, `hybrid_rejects_invalid_peer_point`, `hybrid_rejects_invalid_ek`, and `hybrid_secp384r1_mlkem1024_kat`.
  - [Tls13HkdfSpec.v](./rocq/Tls13HkdfSpec.v) (9 audited theorems): `tls13_empty_sha384_hash_kat`, `tls13_hkdf_label_len`, `tls13_hkdf_label_injective`, `tls13_hkdf_expand_label_len`, `tls13_derive_secret_len_48`, `tls13_traffic_keys_len_32_12`, `tls13_handshake_keys_client_server_agree`, `tls13_secp384r1_mlkem1024_schedule_kat`, and `tls13_acvp_rfc8446_sha384_kat`.
  - [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) (8 audited theorems): `negative_witness_bad_uncompressed_tag`, `negative_witness_noncanonical_x_coord`, `negative_witness_off_curve_point`, `negative_witness_zero_scalar`, `negative_witness_swapped_hybrid_ss_order`, `negative_witness_wrong_tls13_prefix`, `negative_witness_zero_context_vs_empty_hash`, and `negative_witness_swapped_hs_traffic_labels`.

### Pillar 3: Verified Frama-C 35.0 WP + RTE Replay & Upstream Cross-Replay

Executed via [run_wp_replay.sh](./scripts/run_wp_replay.sh) over all 3 core C translation units with 12/12 canonical Rocq-proved `.mlw` theories overlaid into `-wp-share` and `-wp-cache none`:

| Environment | Binary | Canonical `.mlw` | JSON Goals Valid | Total Log Goals | Unsound / Smoke | Time | Report |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Verified Fork (`framac-certc:local`) | `frama-c-verified` | 12 / 12 | **1,222 / 1,222** (`0` non-valid) | **1,244 / 1,244** | `0` unsound, **364 / 364** smoke | 106.295s | [wp_replay_report.json](./reports/wp_replay_report.json) |
| Upstream (`framac-dropin-src:local`) | `frama-c` | 12 / 12 | **1,222 / 1,222** (`0` non-valid) | **1,244 / 1,244** | `0` unsound, **364 / 364** smoke | 107.58s | [wp_upstream_cross_replay_report.json](./reports/wp_upstream_cross_replay_report.json) |

Per-translation-unit breakdown (`frama-c-verified`):

| Translation Unit | JSON Goals Valid | Total Log Goals | Unsound / Smoke |
| --- | --- | --- | --- |
| [p384_ecdh.c](./c/p384_ecdh.c) | 396 / 396 | 410 / 410 | `0` / 136 / 136 |
| [secp384r1_mlkem1024.c](./c/secp384r1_mlkem1024.c) | 422 / 422 | 426 / 426 | `0` / 125 / 125 |
| [tls13_hkdf_sha384.c](./c/tls13_hkdf_sha384.c) | 404 / 404 | 408 / 408 | `0` / 103 / 103 |

### Pillar 4: Adversarial 8-Mutant Fail-Closed Rejection Suite

Executed via [run_mutants.py](./scripts/run_mutants.py) (report: [mutants_report.json](./reports/mutants_report.json), `75.028s`): **8 / 8** single-defect C mutants (`mut_ecdh_uncompressed_tag`, `mut_ecdh_skip_lt_p`, `mut_ecdh_skip_on_curve`, `mut_ecdh_allow_zero_sk`, `mut_hybrid_ss_swap`, `mut_hybrid_skip_ek_check`, `mut_tls13_label_prefix`, `mut_tls13_label_len_be16`) rejected by both Frama-C WP (`8 / 8`) and the C KAT harness (`8 / 8`).

### Pillar 5: CompCert 3.18 7-Build 3-Arch Parity & 3 / 3 `fc-certc` Assurance Certificates

Executed via [run_compcert_cert.py](./scripts/run_compcert_cert.py) (report: [compcert_cert_report.json](./reports/compcert_cert_report.json), `43.629s`):

- **7 / 7 compiler/architecture KAT builds** (`x86_64` `ccomp`/`gcc`/`clang`, `aarch64` `ccomp-aarch64`/`gcc` under QEMU, `riscv64` `ccomp-riscv64`/`gcc` under QEMU) linking all 3 sibling C libraries (`p384`, `sha3-kdf`, `mlkem1024`), all 3 new C TUs, and [secp384r1_mlkem1024_kat_harness.c](./c/secp384r1_mlkem1024_kat_harness.c) pass ELF `readelf -h` verification and emit identical `KAT_SUMMARY_DIGEST=0905acc7bcf25cd8e0417620798315dc1ecf00607a53b8a7133d8f999da6dd33`.
- **3 / 3 `fc-certc` Assurance Certificates** (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `--slevel 256`) on [secp384r1_mlkem1024_certc_harness.c](./c/secp384r1_mlkem1024_certc_harness.c) achieve `status: certified`, `bridge_status: ok`, `17 / 21` functions certified by `CertifiedEvaChecker`, and identical digest `f3c77f31` ([x86_64](./reports/certs/secp384r1_mlkem1024_certc_x86_64_linux.cert.json), [aarch64](./reports/certs/secp384r1_mlkem1024_certc_aarch64_linux.cert.json), [riscv64](./reports/certs/secp384r1_mlkem1024_certc_riscv64_linux.cert.json)).

### Pillar 6: Master Aggregation & Checksum Pinning

Executed via [run_all_offline.sh](./scripts/run_all_offline.sh): aggregates all 5 pillar reports into [secp384r1_mlkem1024_case_study_report.json](./reports/secp384r1_mlkem1024_case_study_report.json) (`status: passed`, `563.921s`) and pins/verifies every tracked artifact (including the upstream WP cross-replay report) in [SHA256SUMS.json](./reports/SHA256SUMS.json).

---

## Offline Reproduction Commands

All Docker certification runs use `--network=none` + `docker cp` (never `-v` bind mounts on OneDrive). Stage sibling case studies (`p384-case-study`, `sha3-kdf-case-study`, `mlkem1024-case-study`) alongside `wp-why3-proofcheck/mlw_sync` and `cil-clight-bridge` from a sibling checkout of `Harvester57/Frama-C-verification`.

### 1. Full 6-Pillar Offline Certification (`framac-certc:local`)

```powershell
$cid = docker create --network=none framac-certc:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/hybrid /tmp/work/secp384r1-mlkem1024-case-study && cp -r /tmp/p384 /tmp/work/p384-case-study && cp -r /tmp/sha3kdf /tmp/work/sha3-kdf-case-study && cp -r /tmp/mlkem1024 /tmp/work/mlkem1024-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && cp -r /tmp/bridge /tmp/work/cil-clight-bridge && chmod -R u+w /tmp/work && timeout -k 10 2400 bash /tmp/work/secp384r1-mlkem1024-case-study/scripts/run_all_offline.sh'
docker cp secp384r1-mlkem1024-case-study "${cid}:/tmp/hybrid"
docker cp p384-case-study "${cid}:/tmp/p384"
docker cp sha3-kdf-case-study "${cid}:/tmp/sha3kdf"
docker cp mlkem1024-case-study "${cid}:/tmp/mlkem1024"
docker cp ../Frama-C-Verification/wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker cp ../Frama-C-Verification/cil-clight-bridge "${cid}:/tmp/bridge"
docker start -a $cid
docker cp "${cid}:/tmp/work/secp384r1-mlkem1024-case-study/reports" secp384r1-mlkem1024-case-study/
docker rm -f $cid
```

### 2. Upstream Frama-C WP Cross-Replay (`framac-dropin-src:local`)

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/hybrid /tmp/work/secp384r1-mlkem1024-case-study && cp -r /tmp/p384 /tmp/work/p384-case-study && cp -r /tmp/sha3kdf /tmp/work/sha3-kdf-case-study && cp -r /tmp/mlkem1024 /tmp/work/mlkem1024-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && chmod -R u+w /tmp/work && FRAMA_C_BIN=frama-c timeout -k 10 1800 bash /tmp/work/secp384r1-mlkem1024-case-study/scripts/run_wp_replay.sh /tmp/work/wp_upstream_cross_replay_report.json'
docker cp secp384r1-mlkem1024-case-study "${cid}:/tmp/hybrid"
docker cp p384-case-study "${cid}:/tmp/p384"
docker cp sha3-kdf-case-study "${cid}:/tmp/sha3kdf"
docker cp mlkem1024-case-study "${cid}:/tmp/mlkem1024"
docker cp ../Frama-C-Verification/wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker start -a $cid
docker cp "${cid}:/tmp/work/wp_upstream_cross_replay_report.json" secp384r1-mlkem1024-case-study/reports/
docker rm -f $cid
```

### 3. Host Verification, Lint, and Type Gates

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest secp384r1-mlkem1024-case-study/tests -n auto
python -m ruff check secp384r1-mlkem1024-case-study/tests secp384r1-mlkem1024-case-study/scripts
python -m ruff format --check secp384r1-mlkem1024-case-study/tests secp384r1-mlkem1024-case-study/scripts
python -m mypy secp384r1-mlkem1024-case-study/tests secp384r1-mlkem1024-case-study/scripts
```
