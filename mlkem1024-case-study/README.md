# Formally Verified CNSA 2.0 FIPS 203 ML-KEM-1024 Case Study (`mlkem1024-case-study/`)

An open-source, strictly offline, end-to-end formally verified ISO C99 implementation of NIST FIPS 203 ML-KEM-1024 (the CNSA 2.0 post-quantum key-encapsulation mechanism, parameter set `k = 4`, `n = 256`, `q = 3329`, `eta_1 = eta_2 = 2`, `d_u = 11`, `d_v = 5`) -- directly composing Case Study #3's verified FIPS 202 SHA-3/SHAKE sponge ([sha3-kdf-case-study](../sha3-kdf-case-study/README.md)), anchored to official NIST ACVP FIPS 203 test vectors, backed by Rocq 9.2 Track B mathematical proofs (`Mlkem1024Verified` importing `Sha3KdfVerified.KeccakSpec`), Frama-C 35.0 WP + RTE deductive verification over all 12 canonical Rocq-proved `.mlw` theories, an 8-mutant adversarial rejection suite, and CompCert 3.18 / `fc-certc` 3-architecture binary certification.

## Reference Provenance Anchors

- **NIST ACVP FIPS 203 Upstream**: `https://github.com/usnistgov/ACVP-Server`
  - **Pinned Commit**: `c719d09ba78c58c8a2083f0967c23fafb2e088bc` (`c719d09b`)
  - **Curated Manifest**: [NIST_FIPS203_ACVP_MANIFEST.json](./reference/NIST_FIPS203_ACVP_MANIFEST.json) (20 official ML-KEM-1024 vectors across `keyGen` [4], `encap` [4], `decap_valid` [4], `decap_implicit_reject` [4], `ek_check_fail` [2], and `dk_check_fail` [2], pinning SHA-256 checksums of all 4 raw ACVP JSON files and all 4 linked Case Study #3 SHA-3/Keccak files)
- **Cross-Case-Study Verified SHA-3/SHAKE Primitives**:
  - C99 headers and implementation: [sha3_kdf_types.h](../sha3-kdf-case-study/c/sha3_kdf_types.h), [sha3_keccak_spec.h](../sha3-kdf-case-study/c/sha3_keccak_spec.h), [sha3_keccak.c](../sha3-kdf-case-study/c/sha3_keccak.c)
  - Rocq 9.2 specification: [KeccakSpec.v](../sha3-kdf-case-study/rocq/KeccakSpec.v)

---

## Architecture & Verification Stack Summary

| Dimension | Specification / Implementation Detail |
| --- | --- |
| **C99 Core & Types** | [mlkem1024_types.h](./c/mlkem1024_types.h): Pure ISO C99, zero `__uint128_t`, zero dynamic allocation, zero pointer-aliasing casts, UB-free Montgomery (`QINV_U16 = 62209`) and Barrett (`BARRETT_V = 20159`) reduction, division-free `uint64_t` multiply-shift `Compress_d`, and CompCert 3.18 portability across `x86_64`, `aarch64`, and `riscv64` |
| **Layer 1: Field & NTT** | [mlkem1024_ntt_spec.h](./c/mlkem1024_ntt_spec.h), [mlkem1024_ntt.c](./c/mlkem1024_ntt.c): Closed balanced binary decision tree `MlkemZetaMont`, Montgomery/Barrett/canonical freeze, standard-domain FIPS 203 Algorithms 9-12 (`NTT`, `InvNTT`, `MultiplyNTTs`, `BaseCaseMultiply`) |
| **Layer 2: Codec & Samplers** | [mlkem1024_codec_spec.h](./c/mlkem1024_codec_spec.h), [mlkem1024_codec.c](./c/mlkem1024_codec.c): Constant-time `Compress_1`/`5`/`11` and `Decompress_1`/`5`/`11`, `ByteEncode`/`ByteDecode` for `d in {1, 5, 11, 12}` with fail-closed `mlkem_byte_decode_12_strict`, streaming `SHAKE128` `SampleNTT`, `SHAKE256` `PRF_2`, and `SamplePolyCBD_2` |
| **Layer 3: K-PKE & ML-KEM-1024** | [mlkem1024_pke_spec.h](./c/mlkem1024_pke_spec.h), [mlkem1024_pke.c](./c/mlkem1024_pke.c), [mlkem1024_kem_spec.h](./c/mlkem1024_kem_spec.h), [mlkem1024_kem.c](./c/mlkem1024_kem.c): FIPS 203 Section 6.1 `K-PKE` (`KeyGen` with `d \|\| 0x04` domain separation, `Encrypt`, `Decrypt`), Section 7.2/7.3 `check_ek`/`check_dk`, branchless `mlkem_ct_memeq`, `mlkem_ct_cmov`, `mlkem_secure_zero`, and Fujisaki-Okamoto implicit-rejection `ML-KEM.KeyGen_internal`, `Encaps_internal`, `Decaps_internal` |
| **Harnesses** | [mlkem1024_kat_harness.c](./c/mlkem1024_kat_harness.c) (all 20 pinned NIST ACVP ML-KEM-1024 vectors across 60 verified byte arrays, exhaustive 3329-point `Compress_d`/`Decompress_d` parity, exhaustive 65536 `int16_t` Barrett, constant-time primitive checks, `SHA3-256` summary digest) and single-TU [mlkem1024_certc_harness.c](./c/mlkem1024_certc_harness.c) (`fc-certc` companion) |
| **Closed Zero-Axiom ACSL** | Zero `axiom`/`axiomatic` blocks across [mlkem1024_ntt_spec.h](./c/mlkem1024_ntt_spec.h), [mlkem1024_codec_spec.h](./c/mlkem1024_codec_spec.h), [mlkem1024_pke_spec.h](./c/mlkem1024_pke_spec.h), and [mlkem1024_kem_spec.h](./c/mlkem1024_kem_spec.h) |
| **Rocq 9.2 Mathematical Proofs** | Track B `Mlkem1024Verified` theory (`Stdlib` + `Flocq` + `coq-compcert.3.18` + `Sha3KdfVerified`, strict `-w +deprecated,-deprecated-transitive-library-file`), **44 / 44** headline theorems `Closed under the global context` (`0 Admitted`, `0` custom axioms, `8` negative witnesses) |
| **WP + RTE Proof Obligations** | **1,934 / 1,934 JSON goals (`1,984 / 1,984` log goals) 100% `Valid`**, `12 / 12` canonical `.mlw`, `0` `WP_UNSOUND` diagnostics, and **535 / 535 `-wp-smoke-tests` passed** across all 4 core C TUs on both `frama-c-verified` and upstream `frama-c` |
| **Adversarial Controls** | **8 / 8 single-defect C mutants** rejected by both Frama-C WP (`8 / 8`) and the KAT harness (`8 / 8`) + **8 Rocq negative-witness theorems** ([NegativeWitnesses.v](./rocq/NegativeWitnesses.v)) |
| **Compiler Gap (C to ELF)** | **CompCert 3.18** (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`) + `gcc`/`clang` **7 / 7** parity across `x86_64`, `aarch64`, `riscv64` with identical 64-hex `SHA3-256` KAT digest `c5383f941556a4c4...` + **3 / 3 `fc-certc` Assurance Certificates** (`status: certified`, `bridge_status: ok`, `21 / 27` `CertifiedEvaChecker`-certified, digest `3bc7e905`) |
| **Full Offline Certification Time** | **384.659 seconds** unattended, strictly offline (`--network=none`) across all 6 pillars ([mlkem1024_case_study_report.json](./reports/mlkem1024_case_study_report.json)), pinned in [SHA256SUMS.json](./reports/SHA256SUMS.json) |

---

## Pillar-by-Pillar Verified Metrics

### Pillar 1: Reference Provenance, 4-Way Sync & Python FIPS 203 Evaluator

Executed via [check_spec_sync.py](./scripts/check_spec_sync.py) (report: [spec_sync_report.json](./reports/spec_sync_report.json)):

- Verifies [NIST_FIPS203_ACVP_MANIFEST.json](./reference/NIST_FIPS203_ACVP_MANIFEST.json) pinned to `usnistgov/ACVP-Server` commit `c719d09ba78c58c8a2083f0967c23fafb2e088bc` (`4 / 4` raw ACVP JSON SHA-256s) and SHA-256 / byte sizes of all **4 / 4** linked Case Study #3 files (`sha3_kdf_types.h`, `sha3_keccak_spec.h`, `sha3_keccak.c`, `KeccakSpec.v`).
- Runs an independent zero-dependency pure-Python FIPS 203 ML-KEM-1024 evaluator across all **20 / 20** official ACVP vectors (`4` `keyGen`, `4` `encap`, `4` `decap_valid`, `4` `decap_implicit_reject`, `2` `ek_check_fail`, `2` `dk_check_fail`), cross-checks all **60** embedded byte arrays in [mlkem1024_kat_harness.c](./c/mlkem1024_kat_harness.c), and verifies round-trip + tamper rejection and Montgomery NTT parity.
- Exhaustively validates division-free `uint64_t` `Compress_d`/`Decompress_d` across all `3 x 3329` points (`d in {1, 5, 11}`, max mod errors `832 <= 833`, `52 <= 53`, `1 <= 1`), all `65,536` `int16_t` Barrett reductions (`[-1664, 1664]`), and 4-way constant synchronization (`30` scalar constants + `128` `ZETAS_STD` + `128` `ZETAS_MONT` + `128` ACSL `MlkemZetaMont`) across FIPS 203, ACSL headers, C99 sources, and Rocq 9.2 (`status: passed`).

### Pillar 2: Rocq 9.2 Mathematical Proofs & Print Assumptions Audit

Verified via [rocq/verify.sh](./rocq/verify.sh) (`The Rocq Prover, version 9.2.1`, Track B `Mlkem1024Verified` importing `Sha3KdfVerified.KeccakSpec` in [rocq/dune](./rocq/dune); report: [rocq_report.json](./reports/rocq_report.json)):

- **Build time**: `37.586s`
- **Audit result**: `0 Admitted`, `0` custom axioms, **44 / 44** audited theorems `Closed under the global context` in [Audit.v](./rocq/Audit.v).
- **Modules**:
  - [MlkemField.v](./rocq/MlkemField.v) (10 audited theorems): `q_prime`, `zeta_pow_128_neg_one`, `zeta_order_256`, `mont_reduce_mod_q`, `mont_reduce_bound`, `barrett_reduce_mod_q`, `barrett_reduce_bound`, `freeze_canonical`, `compress_ct_eq_spec`, and `compress_decompress_error_bound`.
  - [MlkemNtt.v](./rocq/MlkemNtt.v) (9 audited theorems): `zetas_std_spec`, `zetas_mont_spec`, universal `ntt_add_linear`, `invntt_ntt_id`, `ntt_invntt_id`, `ntt_mul_homomorphism`, `ntt_c_bounds_no_int16_overflow`, `ntt_mont_equiv_ntt`, and `invntt_mont_equiv_invntt`.
  - [MlkemCodec.v](./rocq/MlkemCodec.v) (5 audited theorems): `byte_decode_encode_id`, `byte_encode_decode_id`, `byte_decode_12_strict_iff`, `cbd2_coeff_bound`, and `sample_ntt_coeff_bound`.
  - [MlkemSpec.v](./rocq/MlkemSpec.v) (12 audited theorems): `ct_memeq_correct`, `ct_cmov_correct`, `secure_zero_all_zero`, universal bounded-noise `kpke_decrypt_encrypt_correct`, `mlkem1024_decaps_valid_ct`, `mlkem1024_decaps_implicit_reject`, `mlkem1024_check_ek_rejects_noncanonical`, `mlkem1024_check_dk_rejects_bad_hash`, and 4 official NIST ACVP ML-KEM-1024 KAT theorems (`mlkem1024_acvp_keygen_kat`, `mlkem1024_acvp_encap_kat`, `mlkem1024_acvp_decap_valid_kat`, `mlkem1024_acvp_decap_implicit_reject_kat` via `vm_compute`).
  - [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) (8 audited theorems): concrete refutations for corrupted zeta (`negative_witness_corrupted_zeta`), dropped InvNTT scale (`negative_witness_dropped_invntt_scale`), dropped `Compress_d` rounding bias (`negative_witness_dropped_compress_bias`), missing `k = 4` domain byte (`negative_witness_missing_k4_domain_byte`), non-canonical `ek` coefficient (`negative_witness_noncanonical_ek_coeff`), bad `dk` hash (`negative_witness_bad_dk_hash`), broken FO implicit rejection (`negative_witness_broken_fo_implicit_reject`), and flipped `ct_cmov` (`negative_witness_flipped_ct_cmov`).

### Pillar 3: Verified Frama-C 35.0 WP + RTE Replay & Upstream Cross-Replay

Executed via [run_wp_replay.sh](./scripts/run_wp_replay.sh) over all 4 core C translation units with 12/12 canonical Rocq-proved `.mlw` theories overlaid into `-wp-share` ([wp_scripts/README.md](./wp_scripts/README.md)):

| Environment | Binary | Canonical `.mlw` | JSON Goals Valid | Total Log Goals | Unsound / Smoke | Time | Report |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Verified Fork (`framac-certc:local`) | `frama-c-verified` | 12 / 12 | **1,934 / 1,934** (`0` non-valid) | **1,984 / 1,984** | `0` unsound, **535 / 535** smoke | 235.135s | [wp_replay_report.json](./reports/wp_replay_report.json) |
| Upstream (`framac-dropin-src:local`) | `frama-c` | 12 / 12 | **1,934 / 1,934** (`0` non-valid) | **1,984 / 1,984** | `0` unsound, **535 / 535** smoke | 253.519s | [wp_upstream_cross_replay_report.json](./reports/wp_upstream_cross_replay_report.json) |

Per-translation-unit breakdown (`frama-c-verified`):

| Translation Unit | JSON Goals Valid | Total Log Goals | Unsound / Smoke |
| --- | --- | --- | --- |
| [mlkem1024_ntt.c](./c/mlkem1024_ntt.c) | 488 / 488 | 496 / 496 | `0` / 98 / 98 |
| [mlkem1024_codec.c](./c/mlkem1024_codec.c) | 557 / 557 | 587 / 587 | `0` / 116 / 116 |
| [mlkem1024_pke.c](./c/mlkem1024_pke.c) | 570 / 570 | 576 / 576 | `0` / 222 / 222 |
| [mlkem1024_kem.c](./c/mlkem1024_kem.c) | 319 / 319 | 325 / 325 | `0` / 99 / 99 |

### Pillar 4: Adversarial 8-Mutant Fail-Closed Rejection Suite

Executed via [run_mutants.py](./scripts/run_mutants.py) (report: [mutants_report.json](./reports/mutants_report.json), `63.413s`): **8 / 8** single-defect C mutants (`mut_mont_qinv`, `mut_barrett_v`, `mut_zeta_table`, `mut_compress_round`, `mut_ek_modulus_check`, `mut_cbd2_sign`, `mut_pke_domain_byte`, `mut_fo_cmov_flip`) rejected by both Frama-C WP (`8 / 8`) and the C KAT harness (`8 / 8`).

### Pillar 5: CompCert 3.18 7-Build 3-Arch Parity & 3 / 3 `fc-certc` Assurance Certificates

Executed via [run_compcert_cert.py](./scripts/run_compcert_cert.py) (report: [compcert_cert_report.json](./reports/compcert_cert_report.json), `41.437s`):

- **7 / 7 compiler/architecture KAT builds** (`x86_64` `ccomp`/`gcc`/`clang`, `aarch64` `ccomp-aarch64`/`gcc` under QEMU, `riscv64` `ccomp-riscv64`/`gcc` under QEMU) linking all 4 ML-KEM-1024 core TUs, [mlkem1024_kat_harness.c](./c/mlkem1024_kat_harness.c), and [sha3_keccak.c](../sha3-kdf-case-study/c/sha3_keccak.c) pass ELF `readelf -h` verification and emit identical `KAT_SUMMARY_DIGEST=c5383f941556a4c41f44423e45fffb52f64ee69e4ccad86f5217cf02818b7740`.
- **3 / 3 `fc-certc` Assurance Certificates** (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `--slevel 256`) on [mlkem1024_certc_harness.c](./c/mlkem1024_certc_harness.c) achieve `status: certified`, `bridge_status: ok`, `21 / 27` functions certified by `CertifiedEvaChecker`, and identical digest `3bc7e905` ([x86_64](./reports/certs/mlkem1024_certc_x86_64_linux.cert.json), [aarch64](./reports/certs/mlkem1024_certc_aarch64_linux.cert.json), [riscv64](./reports/certs/mlkem1024_certc_riscv64_linux.cert.json)).

### Pillar 6: Master Aggregation & Checksum Pinning

Executed via [run_all_offline.sh](./scripts/run_all_offline.sh): aggregates all 5 pillar reports into [mlkem1024_case_study_report.json](./reports/mlkem1024_case_study_report.json) (`status: passed`, `384.659s`) and pins/verifies every tracked artifact in [SHA256SUMS.json](./reports/SHA256SUMS.json).

---

## Offline Reproduction Commands

All Docker certification runs use `--network=none` + `docker cp` (never `-v` bind mounts on OneDrive).

### 1. Full 6-Pillar Offline Certification (`framac-certc:local`)

```powershell
$cid = docker create --network=none framac-certc:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/mlkem1024 /tmp/work/mlkem1024-case-study && cp -r /tmp/sha3kdf /tmp/work/sha3-kdf-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && cp -r /tmp/bridge /tmp/work/cil-clight-bridge && chmod -R u+w /tmp/work && timeout -k 10 2400 bash /tmp/work/mlkem1024-case-study/scripts/run_all_offline.sh'
docker cp mlkem1024-case-study "${cid}:/tmp/mlkem1024"
docker cp sha3-kdf-case-study "${cid}:/tmp/sha3kdf"
docker cp wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker cp cil-clight-bridge "${cid}:/tmp/bridge"
docker start -a $cid
docker cp "${cid}:/tmp/work/mlkem1024-case-study/reports" mlkem1024-case-study/
docker rm -f $cid
```

### 2. Upstream Frama-C WP Cross-Replay (`framac-dropin-src:local`)

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/mlkem1024 /tmp/work/mlkem1024-case-study && cp -r /tmp/sha3kdf /tmp/work/sha3-kdf-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && chmod -R u+w /tmp/work && FRAMA_C_BIN=frama-c timeout -k 10 1800 bash /tmp/work/mlkem1024-case-study/scripts/run_wp_replay.sh /tmp/work/wp_upstream_cross_replay_report.json'
docker cp mlkem1024-case-study "${cid}:/tmp/mlkem1024"
docker cp sha3-kdf-case-study "${cid}:/tmp/sha3kdf"
docker cp wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker start -a $cid
docker cp "${cid}:/tmp/work/wp_upstream_cross_replay_report.json" mlkem1024-case-study/reports/
docker rm -f $cid
```

### 3. Host Verification, Lint, and Type Gates

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest mlkem1024-case-study/tests -n auto
ruff check mlkem1024-case-study
ruff format --check mlkem1024-case-study
mypy mlkem1024-case-study/scripts mlkem1024-case-study/tests
```
