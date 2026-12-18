# Formally Verified AES-128 Case Study (`aes128-case-study/`)

An open-source, strictly offline, Rocq-backed replication and extension of TrustInSoft's case study (*"From FIPS-197 to a proved C implementation of AES-128 in 48 minutes"*), anchored to the exact same public NSA Foundation reference commit and extended to close all six caveats noted in the original article.

## Reference Provenance Anchor

All specifications, tables, round constants, and test vectors in this case study trace back to the exact pinned public fork used by TrustInSoft:

- **Upstream**: `https://github.com/NationalSecurityAgency/Foundation`
- **Pinned Fork**: `https://github.com/manthonyaiello/Foundation`
- **Tag / Commit**: `spark-v1.0` (`502c5b393ad70b2116eefef75a6d201e5c4b0fcb`)
- **Snapshot Manifest**: [FOUNDATION_MANIFEST.json](./reference/FOUNDATION_MANIFEST.json) (502 repository files SHA-256 pinned; 52 AES-domain files; 13 Apache-2.0 Cryptol, Rust, and license files retained offline under [reference/foundation_cryptol/](./reference/foundation_cryptol/LICENSE))

---

## Side-by-Side Comparison: TrustInSoft (48 min) vs. Open-Source Verified Stack

| Dimension | TrustInSoft Case Study (J3 Analyzer) | This Case Study (`framac-certc:local`) |
| --- | --- | --- |
| **Reference Anchor** | `manthonyaiello/Foundation` `spark-v1.0` (`502c5b39`) | Exact same `spark-v1.0` (`502c5b39`), 502-file [FOUNDATION_MANIFEST.json](./reference/FOUNDATION_MANIFEST.json) |
| **C99 Scope** | Encryption only (13 modular functions, struct-by-value) | Encryption (13) + Decryption (12) + Constant-time algebraic S-Box & block wrappers (16) = **41 functions** in [aes128.c](./c/aes128.c) |
| **ACSL Specification** | Closed ACSL for `AES128_Encrypt` only | Closed ACSL for `AES128_Encrypt`, `AES128_Decrypt`, linear Horner `AES_GFMul`, `AES_GFInv`, `AES_Affine`, `AES_InvAffine` in [aes128_spec.h](./c/aes128_spec.h) (zero axioms, zero uninterpreted symbols) |
| **256-Byte S-Box Trust** | Trusted audited table | **Eliminated**: proved byte-for-byte equal to $\mathrm{GF}(2^8)$ inverse + affine formula in Rocq 9.2 ([AesSboxProof.v](./rocq/AesSboxProof.v), `sbox_table_eq_alg`, `inv_sbox_table_eq_alg`) |
| **End-to-End Invertibility** | Not proved (encryption only) | **Proved for all $2^{256}$ inputs** in Rocq 9.2 ([Aes128Spec.v](./rocq/Aes128Spec.v): `aes128_decrypt_encrypt_id`, `aes128_encrypt_decrypt_id`, `Closed under the global context`) |
| **Timing Side-Channel S-Box** | Table lookup only (`AES_SBOX[x]`) | Table lookup **plus** branchless, table-free constant-time `aes_gf_mul_ct`, `aes_gf_inv_ct` ($x^{254}$ chain), `aes_sbox_ct`, `aes_inv_sbox_ct`, `aes128_encrypt_block_ct`, `aes128_decrypt_block_ct` proved equal to `AES_SBox`/`AES_InvSBox`/`AES128_Encrypt`/`AES128_Decrypt` for all inputs in WP + RTE |
| **Deductive Verifier TCB** | Proprietary TrustInSoft Analyzer (J3) | Open-source **38-core Rocq-verified Frama-C 35.0 fork** + **12 canonical Rocq-proved `.mlw` WP theories** (`-wp-share` overlaid from [canonical_mlw](https://github.com/Harvester57/Frama-C-verification/tree/main/wp-why3-proofcheck/mlw_sync/canonical_mlw)) + cross-replayed on upstream Frama-C |
| **WP + RTE Proof Obligations** | 100% proved on encryption (13 functions) | **726 / 726 JSON goals (`744 / 744` total log goals) 100% `Valid`** in 75.2s on verified fork and identically **726 / 726 (`744 / 744`)** in 77.3s on upstream Frama-C |
| **Compiler Gap (C to ELF)** | Unverified (`gcc`/`clang` only) | **Closed**: CompCert 3.18 (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`) across 3 architectures (`x86_64`, `aarch64`, `riscv64`) with 7/7 bit-exact KAT digest `814d3058` + **3/3 `fc-certc` Assurance Certificates** (`CilClightBridge_core` + `CertifiedEvaChecker` 16/16 functions, digest `af530990`) |
| **Adversarial Controls** | Manual audit | **7/7 single-defect C/ACSL mutants** rejected by both Frama-C WP (`7/7`) and KAT harness (`7/7`) + **5 Rocq negative-witness theorems** ([AesNegativeWitnesses.v](./rocq/AesNegativeWitnesses.v)) |
| **Full Offline Certification Time** | ~48 minutes interactive build + proof | **177.8 seconds (~3 min)** fully unattended, offline (`--network=none`) across all 6 pillars |

---

## Pillar-by-Pillar Verified Metrics

### Pillar 0 & 1: Reference Provenance, 4-Way Sync, & C99/ACSL Implementation

- **4-Way Table & Constant Synchronization** ([check_spec_sync.py](./scripts/check_spec_sync.py), [spec_sync_report.json](./reports/spec_sync_report.json)):
  - Verifies exact byte-for-byte agreement of `SBox` (256 entries), `InvSBox` (256 entries), and `Rcon` (10 entries) across Foundation Cryptol/Rust, [aes128_spec.h](./c/aes128_spec.h), [aes128.c](./c/aes128.c), [aes128_certc_harness.c](./c/aes128_certc_harness.c), [AesSboxProof.v](./rocq/AesSboxProof.v), and [Aes128Spec.v](./rocq/Aes128Spec.v).
  - Independent Python transcription of the ACSL definitions passes 256/256 algebraic S-Box/InvSBox checks, Foundation `Example128KeyExpansion` RK10, 8 official NIST/Foundation KATs (FIPS-197 Appendix B, Appendix C.1, Foundation `AES128Example` / SP 800-38A F.1.1 blocks 1-4, NIST CAVP zero-key and ECBGFSbox), and 64 deterministic pseudo-random round-trips.
- **C99 Architecture**: [aes128.h](./c/aes128.h) and [aes128.c](./c/aes128.c) pass 4-byte `aes_word_t` columns and 16-byte `aes_block_t` states strictly by value with zero pointers, zero dynamic allocation, and zero loops.

### Pillar 2: Rocq 9.2 Algebraic & Functional Correctness Proofs

Verified via [rocq/verify.sh](./rocq/verify.sh) (`rocq-core.9.2.0`, `rocq-stdlib.9.2.0`, Track B; report: [rocq_report.json](./reports/rocq_report.json)):

- **Build time**: `38.9s`
- **Holes / Axioms**: `0 Admitted`, `0` custom axioms, `34 / 34` audited theorems report `Closed under the global context` in [Audit.v](./rocq/Audit.v).
- **Key modules and theorems**:
  - [Gf256.v](./rocq/Gf256.v): $\mathrm{GF}(2^8) = \mathbb{F}_2[x]/(x^8+x^4+x^3+x+1)$ (`0x11b`) field laws (`gf_add_comm`, `gf_add_assoc`, `gf_add_cancel`, `gf_mul_comm`, `gf_mul_assoc`, `gf_mul_distrib_l`, `gf_mul_distrib_r`, `gf_mul_inv_r`, `gf_inv_involutive`), constant multiplier equivalences (`2, 3, 9, 11, 13, 14`), and MDS column invertibility (`inv_mix_word_mix_word_id`, `mix_word_inv_mix_word_id`) over all $2^{32}$ columns.
  - [AesSboxProof.v](./rocq/AesSboxProof.v): Exhaustive 256-entry proofs `sbox_table_eq_alg`, `inv_sbox_table_eq_alg`, `inv_sbox_sbox_id`, and `sbox_inv_sbox_id`.
  - [Aes128Spec.v](./rocq/Aes128Spec.v): Universal invertibility `aes128_decrypt_encrypt_id` and `aes128_encrypt_decrypt_id` over all $2^{256}$ `(block, key)` pairs, plus `fips197_appendix_b_{encrypt,decrypt}`, `fips197_appendix_c1_{encrypt,decrypt}`, and `foundation_aes128_example_b1_{encrypt,decrypt}`.
  - [AesNegativeWitnesses.v](./rocq/AesNegativeWitnesses.v): Five negative-witness theorems proving single-bit defects in `Rcon`, `ShiftRows`, `xtime`, and `SBox` violate FIPS-197 Appendix C.1 or invertibility.

### Pillar 3: Verified Frama-C 35.0 WP + RTE Replay & Upstream Cross-Replay

Executed via [run_wp_replay.sh](./scripts/run_wp_replay.sh) with all 12 canonical Rocq-proved `.mlw` theories overlaid into `-wp-share` ([wp_scripts/README.md](./wp_scripts/README.md)):

| Environment | Binary | Canonical `.mlw` | JSON Goals Valid | Total Log Goals | Breakdown | Time | Report |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Verified Fork (`framac-certc:local`) | `frama-c-verified` | 12 / 12 | **726 / 726** (`0` non-valid) | **744 / 744** | Qed 683, Alt-Ergo 20, Z3 14, CVC5 6, Script 3 (774/774 Qed subgoals), Term 9, Unreach 9 | 75.2s | [wp_replay_report.json](./reports/wp_replay_report.json) |
| Upstream (`framac-dropin-src:local`) | `frama-c` | 12 / 12 | **726 / 726** (`0` non-valid) | **744 / 744** | Qed 683, Alt-Ergo 21, Z3 13, CVC5 6, Script 3 (774/774 Qed subgoals), Term 9, Unreach 9 | 77.3s | [wp_upstream_cross_replay_report.json](./reports/wp_upstream_cross_replay_report.json) |

### Pillar 4: Adversarial 7-Mutant Fail-Closed Rejection Suite

Executed via [run_mutants.py](./scripts/run_mutants.py) in isolated temporary directories ([mutants_report.json](./reports/mutants_report.json)):

| Mutant ID | Injected Single Defect | Target Function | WP Rejected | KAT Rejected |
| --- | --- | --- | --- | --- |
| `mut_rcon` | Round 9 `Rcon` `0x1b` -> `0x1c` | `aes128_encrypt_block` | Yes (1/46 non-valid) | Yes (`rc=10`) |
| `mut_shiftrows` | Swapped byte `c1.b1` -> `c2.b1` | `aes_shift_rows` | Yes (1/17 non-valid) | Yes (`rc=10`) |
| `mut_xtime` | Removed `0x1b` modular reduction mask | `aes_xtime` | Yes (1/4 non-valid) | Yes (`rc=10`) |
| `mut_sbox_1bit` | Flipped 1 bit in `AES_SBOX[0x53]` (`0xed` -> `0xec`) | `aes_sbox` | Yes (1/3 non-valid) | Yes (`rc=12`) |
| `mut_missing_round` | Omitted round 9 in encryption | `aes128_encrypt_block` | Yes (1/44 non-valid) | Yes (`rc=10`) |
| `mut_inv_mixcol` | Replaced `0x0e` multiplier with `0x0d` | `aes_inv_mix_word` | Yes (1/43 non-valid) | Yes (`rc=10`) |
| `mut_sbox_ct_affine` | Altered affine constant `0x63` -> `0x62` | `aes_sbox_ct` | Yes (1/7 non-valid) | Yes (`rc=10`) |

### Pillar 5: CompCert 3.18 3-Architecture Certification & `fc-certc` Assurance Certificates

Executed via [run_compcert_cert.py](./scripts/run_compcert_cert.py) ([compcert_cert_report.json](./reports/compcert_cert_report.json)):

- **Direct CompCert 3.18 + Oracle 7-Build Matrix** ([aes128.c](./c/aes128.c) + [aes128_kat_harness.c](./c/aes128_kat_harness.c)):
  - `x86_64-linux`: `ccomp -fstruct-passing -O2`, `gcc -O2`, `clang -O2` -> ELF `EM_X86_64`, exit `0`, digest `814d3058`
  - `aarch64-linux`: `ccomp-aarch64 -fstruct-passing -O2`, `aarch64-linux-gnu-gcc -O2` (via `qemu-aarch64`) -> ELF `EM_AARCH64`, exit `0`, digest `814d3058`
  - `riscv64-linux`: `ccomp-riscv64 -fstruct-passing -O2`, `riscv64-linux-gnu-gcc -O2` (via `qemu-riscv64`) -> ELF `EM_RISCV`, exit `0`, digest `814d3058`
- **`fc-certc` Translation Validation & Assurance Certificates** ([aes128_certc_harness.c](./c/aes128_certc_harness.c)):
  - `x86_64-linux`: `status=certified`, `bridge=ok`, `CertifiedEvaChecker` 16/16 functions, digest `af530990` ([JSON](./reports/certs/aes128_certc_x86_64_linux.cert.json), [HTML](./reports/certs/aes128_certc_x86_64_linux.cert.html))
  - `aarch64-linux`: `status=certified`, `bridge=ok`, `CertifiedEvaChecker` 16/16 functions, digest `af530990` ([JSON](./reports/certs/aes128_certc_aarch64_linux.cert.json), [HTML](./reports/certs/aes128_certc_aarch64_linux.cert.html))
  - `riscv64-linux`: `status=certified`, `bridge=ok`, `CertifiedEvaChecker` 16/16 functions, digest `af530990` ([JSON](./reports/certs/aes128_certc_riscv64_linux.cert.json), [HTML](./reports/certs/aes128_certc_riscv64_linux.cert.html))

---

## Offline Reproduction Commands

All Docker certification runs use `--network=none` + `docker cp` (never `-v` bind mounts on OneDrive).

### 1. Full 6-Pillar Offline Certification (`framac-certc:local`)

```powershell
$cid = docker create --network=none framac-certc:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/aes128 /tmp/work/aes128 && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && cp -r /tmp/bridge /tmp/work/cil-clight-bridge && chmod -R u+w /tmp/work && bash /tmp/work/aes128/scripts/run_all_offline.sh'
docker cp aes128-case-study "${cid}:/tmp/aes128"
docker cp wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker cp cil-clight-bridge "${cid}:/tmp/bridge"
docker start -a $cid
docker cp "${cid}:/tmp/work/aes128/reports" aes128-case-study/
docker rm -f $cid
```

### 2. Upstream Frama-C WP Cross-Replay (`framac-dropin-src:local`)

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/aes128 /tmp/work/aes128 && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && chmod -R u+w /tmp/work && FRAMA_C_BIN=frama-c bash /tmp/work/aes128/scripts/run_wp_replay.sh /tmp/work/wp_upstream_cross_replay_report.json'
docker cp aes128-case-study "${cid}:/tmp/aes128"
docker cp wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker start -a $cid
docker cp "${cid}:/tmp/work/wp_upstream_cross_replay_report.json" aes128-case-study/reports/
docker rm -f $cid
```

### 3. Host Verification, Lint, and Type Gates

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest aes128-case-study/tests
ruff check aes128-case-study
ruff format --check aes128-case-study
mypy aes128-case-study/scripts aes128-case-study/tests
```

Master aggregated report: [aes128_case_study_report.json](./reports/aes128_case_study_report.json) and artifact checksums: [SHA256SUMS.json](./reports/SHA256SUMS.json).
