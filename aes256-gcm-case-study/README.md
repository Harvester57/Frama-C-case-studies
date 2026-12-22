# Formally Verified FIPS 197 AES-256 + NIST SP 800-38D AES-256-GCM + RFC 8446 TLS 1.3 Record AEAD Case Study (`aes256-gcm-case-study/`)

An open-source, strictly offline, end-to-end formally verified ISO C99 implementation of **FIPS 197 AES-256** (table-backed and table-free constant-time algebraic $\mathrm{GF}(2^8)$ S-Box/InvSBox), **NIST SP 800-38D AES-256-GCM** (branchless constant-time $\mathrm{GF}(2^{128})$ multiplication in 64-bit `(hi, lo)` split without `__uint128_t`, GHASH, `inc32` wraparound, 96-bit and general non-96-bit IV `J0` derivation, and fail-closed `open` plaintext zeroization), and **IETF RFC 8446 Section 5.2 / 5.3 / 5.4 TLS 1.3 record protection** (`TLS_AES_256_GCM_SHA384`, cipher suite `0x1302`), wired directly to the TLS 1.3 traffic keys and IVs derived in [secp384r1-mlkem1024-case-study](../secp384r1-mlkem1024-case-study/README.md).

## Reference Provenance Anchors

All upstream commits, pinned raw ACVP JSON/C# files, linked sibling manifests, and curated test vectors (`34` total across AES-256 block, GCM seal/open, and TLS 1.3 `0x1302` records) are anchored in [NIST_SP800_38D_ACVP_MANIFEST.json](./reference/NIST_SP800_38D_ACVP_MANIFEST.json):

- **NIST ACVP Reference**: `usnistgov/ACVP-Server@c719d09ba78c58c8a2083f0967c23fafb2e088bc` (`7` raw source files SHA-256 pinned covering `ACVP-AES-GCM-1.0`, `CAVS_HealthCheckTests.cs`, and `ACVP-AES-ECB-1.0`).
- **Linked Sibling Provenance**:
  - [FOUNDATION_MANIFEST.json](../aes128-case-study/reference/FOUNDATION_MANIFEST.json) (FIPS 197 AES-128 / NSA Foundation `spark-v1.0` S-Box and $\mathrm{GF}(2^8)$ foundation).
  - [PROVENANCE_MANIFEST.json](../secp384r1-mlkem1024-case-study/reference/PROVENANCE_MANIFEST.json) (Case Study #6 `tls13_rfc8446_sha384_vec0` derived `client_hs`, `server_hs`, `client_app`, and `server_app` AES-256-GCM keys and 12-byte IVs).
- **Standards**: NIST FIPS 197 (Appendix C.3), NIST SP 800-38A (Section F.1.5), NIST SP 800-38D (GCM/GMAC), and IETF RFC 8446 (Sections 5.2, 5.3, 5.4).

---

## Architecture & Verification Stack Summary

| Dimension | Specification / Implementation Detail |
| --- | --- |
| **C99 Core & Types** | [aes256_gcm_types.h](./c/aes256_gcm_types.h): Pure ISO C99, zero `__uint128_t`, zero dynamic allocation, zero pointer-aliasing casts, zero signed right-shift UB, locked constants (`AES256_ROUNDS=14`, `AES256_RK_WORDS=60`, `GCM_GF128_R_HI=0xE100000000000000ULL`, `TLS13_CIPHER_AES_256_GCM_SHA384=0x1302`), and CompCert 3.18 portability across `x86_64`, `aarch64`, and `riscv64` |
| **Layer 1: FIPS 197 AES-256 Block Cipher** | [aes256_block_spec.h](./c/aes256_block_spec.h), [aes256_block.c](./c/aes256_block.c): Full 14-round AES-256 key expansion (60 words, `i % 8 == 0` RotWord+SubWord+Rcon and `i % 8 == 4` SubWord), table-free constant-time algebraic `GF(2^8)` S-Box/InvSBox proved equivalent via pure kernel-Qed `ProofStrategy`, volatile DSE-resistant zeroization (`aes256_secure_zero`, `aes256_rk_zero`), plus `*_ref_unsafe` table reference cross-check functions |
| **Layer 2: SP 800-38D GF(2^128) & GHASH** | [ghash_gf128_spec.h](./c/ghash_gf128_spec.h), [ghash_gf128.c](./c/ghash_gf128.c): Branchless constant-time `(hi, lo)` 64-bit split $\mathrm{GF}(2^{128})$ multiplication modulo $x^{128}+x^7+x^2+x+1$ (`0xE100000000000000ULL`), `inc32` preserving upper 96 bits with `0xFFFFFFFF -> 0x00000000` wraparound, and overflow-safe GHASH over arbitrary unaligned AAD/CT + 128-bit bit-length block |
| **Layer 3: SP 800-38D AES-256-GCM AEAD** | [aes256_gcm_spec.h](./c/aes256_gcm_spec.h), [aes256_gcm.c](./c/aes256_gcm.c): Full closed functional ACSL contracts for 96-bit and general non-96-bit IV `J0` derivation, GCTR keystream XOR, constant-time tag comparison (`aes256_ct_memeq`), in-place-safe `aes256_gcm_seal`, and fail-closed `aes256_gcm_open` (`\result == 0 <==> tag == expected_tag`, plaintext recovery on success, zeroization on failure) |
| **Layer 4: RFC 8446 TLS 1.3 `0x1302` Record AEAD** | [tls13_record_aead_spec.h](./c/tls13_record_aead_spec.h), [tls13_record_aead.c](./c/tls13_record_aead.c): Full closed functional ACSL contracts for `nonce = iv XOR (0^32 \|\| be64(seq))`, 5-byte `TLSCiphertext` AAD (`0x17 \|\| 0x03 \|\| 0x03 \|\| be16(enc_len)`), exact RFC 8446 Section 5.2 limits (`TLSPlaintext <= 16384`, `TLSInnerPlaintext <= 16385`, `TLSCiphertext <= 16640`), constant-time fixed-iteration padding scan and masked copy/zeroization, all-zero inner plaintext rejection, and `UINT64_MAX` sequence-exhaustion fail-closed guard |
| **Harnesses** | Standalone KAT harness [aes256_gcm_kat_harness.c](./c/aes256_gcm_kat_harness.c) (linking all 4 verified C TUs) and single-TU `fc-certc` companion harness [aes256_gcm_certc_harness.c](./c/aes256_gcm_certc_harness.c) (pointer-based, zero struct-by-value, branchless CT unpadding, volatile DSE-resistant scrubbing) |
| **Closed Zero-Axiom ACSL** | Zero `axiom`/`axiomatic` blocks across all four `c/*_spec.h` headers |
| **Rocq 9.2 Mathematical Proofs** | Track B `Aes256GcmVerified` theory (`Stdlib`, [dune](./rocq/dune), [verify.sh](./rocq/verify.sh)), `0 Admitted`, `0` custom axioms, `73 / 73` headline theorems `Closed under the global context` in [Audit.v](./rocq/Audit.v) (`9` negative witnesses in [NegativeWitnesses.v](./rocq/NegativeWitnesses.v)) |
| **WP + RTE Proof Obligations** | All 4 C TUs replayed via [run_wp_replay.sh](./scripts/run_wp_replay.sh) with `12 / 12` canonical `.mlw`, `-wp-cache none`, `3,203 / 3,203` JSON goals (`3,273 / 3,273` log goals), `0` `WP_UNSOUND` diagnostics, `563 / 563` isolated `-wp-smoke-tests` passed, and bit-identical upstream `frama-c` cross-replay (`3,203 / 3,203` JSON, `3,273 / 3,273` log; see [wp_scripts/README.md](./wp_scripts/README.md)) |
| **Adversarial Controls** | `13 / 13` single-defect C mutants verified via [run_mutants.py](./scripts/run_mutants.py) against both Frama-C WP and the KAT harness, plus `9` Rocq negative-witness theorems |
| **Compiler Gap (C to ELF)** | CompCert 3.18 (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`) + `gcc`/`clang` `7 / 7` KAT parity (`3bf172666fb16c5504db3dcc63602c016535a736383c513e2a23192cb36963d5`) + `3 / 3` `fc-certc` Assurance Certificates over the single-TU companion harness [aes256_gcm_certc_harness.c](./c/aes256_gcm_certc_harness.c) (`0 / 0` Eva alarms, `35 / 35` `CilClightBridge_core` validated, `28 / 35` `CertifiedEvaChecker` certified, `4f65748b`; remaining `7` functions are `zero_bytes` due to DSE-resistant `volatile` store, `ghash_aad_ct`, and their `5` callers) via [run_compcert_cert.py](./scripts/run_compcert_cert.py) |

---

## Pillar-by-Pillar Verification Pipeline

1. **Pillar 1 (Provenance, 4-Way Sync & Pure-Python Evaluator)**: [check_spec_sync.py](./scripts/check_spec_sync.py) verifies `256/256` algebraic S-Box/InvSBox, `185` $\mathrm{GF}(2^{128})$ polynomial vs `(hi, lo)` checks + commutative ring laws, `34` curated NIST/ACVP/RFC 8446 vectors, sibling manifest SHA-256 pins, Case Study #6 key/IV parity, embedded KAT/certc harness vector synchronization, and 4-way Python/C/ACSL/Rocq synchronization (`reports/spec_sync_report.json`).
2. **Pillar 2 (Rocq 9.2 Proofs)**: [rocq/verify.sh](./rocq/verify.sh) compiles the Track B `Aes256GcmVerified` Rocq theory (`Stdlib`), audits `Print Assumptions` for `Closed under the global context`, and enforces zero `Admitted` / custom axioms (`reports/rocq_report.json`).
3. **Pillar 3 (Verified Frama-C 35.0 WP + RTE & Upstream Cross-Replay)**: [run_wp_replay.sh](./scripts/run_wp_replay.sh) overlays `12/12` canonical Rocq-proved `.mlw` theories, runs mandatory 2-stage `tip` + batch replay for `aes256_block.c` and full-TU SMT replay for the remaining 3 TUs, enforces `0` `WP_UNSOUND` diagnostics, and executes isolated `-wp-smoke-tests` (`reports/wp_replay_report.json`, `reports/wp_upstream_cross_replay_report.json`).
4. **Pillar 4 (Adversarial 13-Mutant Rejection)**: [run_mutants.py](./scripts/run_mutants.py) injects 13 isolated single-defect mutations into temporary copies (`mut_aes256_subword_i4`, `mut_aes256_sbox_ct_affine`, `mut_gf128_r_const`, `mut_gcm_inc32_carry`, `mut_ghash_len_bytes`, `mut_gcm_open_leak_pt`, `mut_gcm_open_skip_tag_check`, `mut_gcm_gctr_passthrough`, `mut_gcm_derive_j0_skip_ghash`, `mut_tls13_nonce_offset`, `mut_tls13_aad_version`, `mut_tls13_unprotect_skip_aad_check`, `mut_tls13_unprotect_skip_gcm_auth`) and asserts `13/13` rejection by both Frama-C WP and the KAT harness (`reports/mutants_report.json`).
5. **Pillar 5 (CompCert 3.18 3-Arch Parity & `fc-certc` Certificates)**: [run_compcert_cert.py](./scripts/run_compcert_cert.py) verifies the 7-build 3-architecture KAT matrix (`x86_64`, `aarch64`, `riscv64`) over the 4 verified library TUs and certifies the single-TU companion harness [aes256_gcm_certc_harness.c](./c/aes256_gcm_certc_harness.c) across all 3 targets with `--cert-eva --qemu-digest --slevel 256` (`0 / 0` Eva alarms, `35 / 35` `CilClightBridge_core` validated, `28 / 35` `CertifiedEvaChecker` certified; `reports/compcert_cert_report.json`, `reports/certs/*.cert.{json,html}`).
6. **Pillar 6 (Master Aggregation & SHA-256 Pinning)**: [run_all_offline.sh](./scripts/run_all_offline.sh) orchestrates all pillars, aggregates `reports/aes256_gcm_case_study_report.json`, and pins/verifies `reports/SHA256SUMS.json`.

---

## Offline Reproduction Commands

All Docker certification runs use `--network=none` + `docker cp` (never `-v` bind mounts on OneDrive).

### 1. Full 6-Pillar Offline Certification (`framac-certc:local`)

```powershell
$cid = docker create --network=none framac-certc:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/aes256gcm /tmp/work/aes256-gcm-case-study && cp -r /tmp/aes128 /tmp/work/aes128-case-study && cp -r /tmp/hybrid /tmp/work/secp384r1-mlkem1024-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && cp -r /tmp/bridge /tmp/work/cil-clight-bridge && chmod -R u+w /tmp/work && timeout -k 10 2400 bash /tmp/work/aes256-gcm-case-study/scripts/run_all_offline.sh'
docker cp aes256-gcm-case-study "${cid}:/tmp/aes256gcm"
docker cp aes128-case-study "${cid}:/tmp/aes128"
docker cp secp384r1-mlkem1024-case-study "${cid}:/tmp/hybrid"
docker cp ../Frama-C-Verification/wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker cp ../Frama-C-Verification/cil-clight-bridge "${cid}:/tmp/bridge"
docker start -a $cid
docker cp "${cid}:/tmp/work/aes256-gcm-case-study/reports" aes256-gcm-case-study/
docker rm -f $cid
```

### 2. Upstream Frama-C WP Cross-Replay (`framac-dropin-src:local`)

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/aes256gcm /tmp/work/aes256-gcm-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && chmod -R u+w /tmp/work && FRAMA_C_BIN=frama-c timeout -k 10 1800 bash /tmp/work/aes256-gcm-case-study/scripts/run_wp_replay.sh /tmp/work/wp_upstream_cross_replay_report.json'
docker cp aes256-gcm-case-study "${cid}:/tmp/aes256gcm"
docker cp ../Frama-C-Verification/wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker start -a $cid
docker cp "${cid}:/tmp/work/wp_upstream_cross_replay_report.json" aes256-gcm-case-study/reports/
docker rm -f $cid
```

### 3. Host Verification, Lint, and Type Gates

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest aes256-gcm-case-study/tests
ruff check aes256-gcm-case-study
ruff format --check aes256-gcm-case-study
mypy aes256-gcm-case-study/scripts aes256-gcm-case-study/tests
```
