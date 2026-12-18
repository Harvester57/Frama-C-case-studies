# Formally Verified CNSA 2.0 SHA-3 / SHAKE, SHA-384, HMAC-SHA-384 & HKDF-SHA-384 Case Study (`sha3-kdf-case-study/`)

An open-source, strictly offline, end-to-end formally verified ISO C99 implementation of the CNSA 2.0 symmetric hashing and key-derivation suite -- FIPS 202 SHA-3 (`SHA3-256`, `SHA3-384`, `SHA3-512`) and `SHAKE128`/`SHAKE256` (including a reusable bounded streaming sponge for ML-KEM-1024), FIPS 180-4 `SHA-384`, FIPS 198-1 / RFC 2104 `HMAC-SHA-384`, and RFC 5869 `HKDF-SHA-384` -- anchored to NSA's public Foundation Cryptol specifications and pinned NIST/RFC test vectors, backed by Rocq 9.2 mathematical proofs, Frama-C 35.0 WP + RTE deductive verification over canonical Rocq-proved `.mlw` theories, adversarial mutant rejection, and CompCert 3.18 / `fc-certc` 3-architecture binary certification.

## Reference Provenance Anchors

- **NSA Foundation Cryptol Upstream**: `https://github.com/NationalSecurityAgency/Foundation`
  - **Branch / Commit**: `main` (`470fd9bf109e5d6efe4d721bc1da618d67642bc9`, 2026-11-19)
  - **Snapshot Manifest**: [FOUNDATION_MANIFEST.json](./reference/FOUNDATION_MANIFEST.json) (26 Apache-2.0 / U.S. Government public-domain Cryptol and license files retained offline under [reference/foundation_cryptol/](./reference/foundation_cryptol/LICENSE); HKDF is explicitly recorded as absent from upstream Foundation at commit `470fd9bf`)
  - **Core Cryptol Modules**: [Keccak/StepMappings.cry](./reference/foundation_cryptol/algorithms/Keccak/StepMappings.cry), [Keccak/Main.cry](./reference/foundation_cryptol/algorithms/Keccak/Main.cry), [sponge/Main.cry](./reference/foundation_cryptol/shared/sponge/Main.cry), [SHA3/SHA3_256.cry](./reference/foundation_cryptol/algorithms/SHA3/SHA3_256.cry), [SHAKE/Main.cry](./reference/foundation_cryptol/algorithms/SHAKE/Main.cry), [SHA2/SHA384.cry](./reference/foundation_cryptol/algorithms/SHA2/SHA384.cry), [SHA2/Preprocessing.cry](./reference/foundation_cryptol/algorithms/SHA2/Preprocessing.cry), [SHA2/Functions.cry](./reference/foundation_cryptol/algorithms/SHA2/Functions.cry), and [HMAC/Main.cry](./reference/foundation_cryptol/algorithms/HMAC/Main.cry)
- **Pinned NIST / RFC Test Vectors**: [NIST_RFC_MANIFEST.json](./reference/NIST_RFC_MANIFEST.json) (34 vectors across FIPS 202 SHA-3, FIPS 202 SHAKE, FIPS 180-4 SHA-384, RFC 4231 HMAC-SHA-384, and RFC 5869 HKDF-SHA-384, cross-verified against Python `hashlib` / `hmac`)

---

## Architecture & Verification Stack Summary

| Dimension | Specification / Implementation Detail |
| --- | --- |
| **C99 Core & Types** | [sha3_kdf_types.h](./c/sha3_kdf_types.h): Pure ISO C99, zero `__uint128_t`, zero dynamic allocation, zero `uint64_t*`/`uint8_t*` aliasing casts, explicit `(len_hi, len_lo)` 128-bit SHA-384 bit counter, and CompCert 3.18 portability across `x86_64`, `aarch64`, and `riscv64` |
| **Layer 1: FIPS 202 Keccak / SHA-3 / SHAKE** | [sha3_keccak_spec.h](./c/sha3_keccak_spec.h), [sha3_keccak.c](./c/sha3_keccak.c): Constant-time Keccak-f[1600] (`theta`, `rho_pi`, `chi`, `iota` with `1 <= r <= 63` rotations), ML-KEM-1024-ready bounded streaming sponge (`keccak_init`, `keccak_absorb`, `keccak_pad_block`, `keccak_finalize`, `keccak_squeeze`), and one-shot `sha3_256`, `sha3_384`, `sha3_512`, `shake128`, `shake256` |
| **Layer 2: FIPS 180-4 SHA-384** | [sha384_spec.h](./c/sha384_spec.h), [sha384_core.c](./c/sha384_core.c): Pure C99 `(len_hi, len_lo)` 128-bit bit-length accumulator (`sha384_add_bits`), explicit big-endian loads/stores, 80-round `sha384_compress_block`, streaming `sha384_init`/`sha384_update`/`sha384_final`, and one-shot `sha384_hash` |
| **Layer 3: FIPS 198-1 HMAC & RFC 5869 HKDF** | [hmac_hkdf_spec.h](./c/hmac_hkdf_spec.h), [hmac_hkdf.c](./c/hmac_hkdf.c): `secure_zero`, branchless `ct_memeq`, `hmac_prepare_pads`, `hmac_sha384` (short and `>128`-byte keys), `hkdf_block_counter`, `hkdf_sha384_extract` (zero-length salt -> 48 zero bytes), fail-closed `hkdf_sha384_expand` (`okm_len > 12240` -> `-1`), and `hkdf_sha384` |
| **Harnesses** | [sha3_kdf_kat_harness.c](./c/sha3_kdf_kat_harness.c) (all 34 manifest vectors, streaming parity, 128-bit carry boundary, `ct_memeq`, `secure_zero`, HKDF overflow) and single-TU [sha3_kdf_certc_harness.c](./c/sha3_kdf_certc_harness.c) (`fc-certc` companion) |
| **Closed Zero-Axiom ACSL** | Zero `axiom`/`axiomatic` blocks across [sha3_keccak_spec.h](./c/sha3_keccak_spec.h), [sha384_spec.h](./c/sha384_spec.h), and [hmac_hkdf_spec.h](./c/hmac_hkdf_spec.h) |
| **Rocq 9.2 Mathematical Proofs** | Track B `Sha3KdfVerified` theory (`Stdlib` + `Flocq` + `coq-compcert.3.18`, strict `-w +deprecated,-deprecated-transitive-library-file`), **53 / 53** headline theorems `Closed under the global context` (`0 Admitted`, `0` custom axioms, `8` negative witnesses) |
| **WP + RTE Proof Obligations** | **1,257 / 1,257 JSON goals (`1,295 / 1,295` log goals) 100% `Valid`**, `12 / 12` canonical `.mlw`, `0` `WP_UNSOUND` diagnostics, and **308 / 308 `-wp-smoke-tests` passed** across all 3 core C TUs on both `frama-c-verified` and upstream `frama-c` |
| **Adversarial Controls** | **8 / 8 single-defect C mutants** rejected by both Frama-C WP (`8 / 8`) and the KAT harness (`8 / 8`) + **8 Rocq negative-witness theorems** ([NegativeWitnesses.v](./rocq/NegativeWitnesses.v)) |
| **Compiler Gap (C to ELF)** | **CompCert 3.18** (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`) + `gcc`/`clang` **7 / 7** parity across `x86_64`, `aarch64`, `riscv64` with identical 96-hex KAT digest `be881f710a242777...` + **3 / 3 `fc-certc` Assurance Certificates** (`17 / 17` functions `CertifiedEvaChecker`-certified, digest `9bcaf097`) |
| **Full Offline Certification Time** | **313.701 seconds** unattended, strictly offline (`--network=none`) across all 6 pillars ([sha3_kdf_case_study_report.json](./reports/sha3_kdf_case_study_report.json)) |

---

## Pillar-by-Pillar Verified Metrics

### Pillar 1: Reference Provenance, 4-Way Sync & Python ACSL Evaluator

Executed via [check_spec_sync.py](./scripts/check_spec_sync.py) (report: [spec_sync_report.json](./reports/spec_sync_report.json)):

- Verifies SHA-256 and byte sizes of all **26 / 26** retained files in [FOUNDATION_MANIFEST.json](./reference/FOUNDATION_MANIFEST.json) (`470fd9bf109e5d6efe4d721bc1da618d67642bc9`).
- Cross-checks all **34 / 34** vectors in [NIST_RFC_MANIFEST.json](./reference/NIST_RFC_MANIFEST.json) against Python `hashlib` / `hmac` and [sha3_kdf_kat_harness.c](./c/sha3_kdf_kat_harness.c).
- Verifies 4-way synchronization (Cryptol/Reference, ACSL, C99, Rocq) of 24 Keccak round constants, 24 `RHO` shifts, 24 `PI` indices, domain/padding constants (`0x06`, `0x1F`, `0x80`), 8 SHA-384 IV words, 80 SHA-384 `K` constants, HMAC `ipad`/`opad` (`0x36`/`0x5C`), and `HKDF_MAX_OKM_LEN = 12240`.
- Runs an independent pure-Python ACSL evaluator over all 34 manifest vectors plus carry, `ct_memeq`, and HKDF overflow boundaries (`status: passed`).

### Pillar 2: Rocq 9.2 Mathematical Proofs & Print Assumptions Audit

Verified via [rocq/verify.sh](./rocq/verify.sh) (`The Rocq Prover, version 9.2.1`, Track B `Sha3KdfVerified` in [rocq/dune](./rocq/dune); report: [rocq_report.json](./reports/rocq_report.json)):

- **Build time**: `40.537s`
- **Audit result**: `0 Admitted`, `0` custom axioms, **53 / 53** audited theorems `Closed under the global context` in [Audit.v](./rocq/Audit.v).
- **Modules**:
  - [KeccakSpec.v](./rocq/KeccakSpec.v) (22 audited theorems): bit-to-lane isomorphism (`lane_of_bits_inv`, `bits_of_lane_inv`), bijectivity of `theta`, `rho`, `pi`, `chi`, `iota`, `round`, and 24-round `keccak_f1600_bijective`, `pad10star1_injective`, `sha3_shake_domain_disjoint`, output length theorems, and 6 NIST FIPS 202 KAT theorems (`vm_compute`).
  - [Sha384Spec.v](./rocq/Sha384Spec.v) (7 audited theorems): `sha384_pad_length_multiple_128`, `sha384_pad_injective`, `sha384_output_len_48`, `sha384_deterministic`, and 3 NIST FIPS 180-4 KAT theorems (`vm_compute`).
  - [HmacHkdfSpec.v](./rocq/HmacHkdfSpec.v) (16 audited theorems): `hmac_key_norm_len_128`, `hmac_ipad_neq_opad`, `hmac_output_len_48`, `ct_memeq_binary`, `ct_memeq_correct`, `secure_zero_len`, `secure_zero_all_zero`, `hkdf_extract_len_48`, `hkdf_expand_len_exact`, `hkdf_expand_rejects_overflow`, 3 RFC 4231 HMAC-SHA-384 KATs, and 3 RFC 5869 HKDF-SHA-384 KATs (`vm_compute`).
  - [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) (8 audited theorems): concrete refutations for corrupted Keccak `RC`, wrong `RHO` shift, swapped `0x06`/`0x1F` domain byte, dropped `0x80` pad end bit, corrupted SHA-384 `K`, `ipad == opad` collapse, HKDF counter-0 bug, and broken `ct_memeq`.

### Pillar 3: Verified Frama-C 35.0 WP + RTE Replay & Upstream Cross-Replay

Executed via [run_wp_replay.sh](./scripts/run_wp_replay.sh) over all 3 core C translation units with 12/12 canonical Rocq-proved `.mlw` theories overlaid into `-wp-share` ([wp_scripts/README.md](./wp_scripts/README.md)):

| Environment | Binary | Canonical `.mlw` | JSON Goals Valid | Total Log Goals | Unsound / Smoke | Time | Report |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Verified Fork (`framac-certc:local`) | `frama-c-verified` | 12 / 12 | **1,257 / 1,257** (`0` non-valid) | **1,295 / 1,295** | `0` unsound, **308 / 308** smoke | 179.122s | [wp_replay_report.json](./reports/wp_replay_report.json) |
| Upstream (`framac-dropin-src:local`) | `frama-c` | 12 / 12 | **1,257 / 1,257** (`0` non-valid) | **1,295 / 1,295** | `0` unsound, **308 / 308** smoke | 167.308s | [wp_upstream_cross_replay_report.json](./reports/wp_upstream_cross_replay_report.json) |

Per-translation-unit breakdown (`frama-c-verified`):

| Translation Unit | JSON Goals Valid | Total Log Goals | Unsound / Smoke |
| --- | --- | --- | --- |
| [sha3_keccak.c](./c/sha3_keccak.c) | 521 / 521 | 535 / 535 | `0` / 124 / 124 |
| [sha384_core.c](./c/sha384_core.c) | 420 / 420 | 436 / 436 | `0` / 79 / 79 |
| [hmac_hkdf.c](./c/hmac_hkdf.c) | 316 / 316 | 324 / 324 | `0` / 105 / 105 |

### Pillar 4: Adversarial 8-Mutant Fail-Closed Rejection Suite

Executed via [run_mutants.py](./scripts/run_mutants.py) (report: [mutants_report.json](./reports/mutants_report.json)): **8 / 8** single-defect C mutants (`mut_keccak_rc`, `mut_keccak_rho`, `mut_domain_sep_swap`, `mut_pad_drop_end_bit`, `mut_sha384_k`, `mut_sha384_len_carry_drop`, `mut_hmac_ipad_opad_swap`, `mut_hkdf_counter_zero`) rejected by both Frama-C WP (`8 / 8`) and the C KAT harness (`8 / 8`).

### Pillar 5: CompCert 3.18 7-Build 3-Arch Parity & 3 / 3 `fc-certc` Assurance Certificates

Executed via [run_compcert_cert.py](./scripts/run_compcert_cert.py) (report: [compcert_cert_report.json](./reports/compcert_cert_report.json)):

- **7 / 7 compiler/architecture KAT builds** (`x86_64` `ccomp`/`gcc`/`clang`, `aarch64` `ccomp-aarch64`/`gcc` under QEMU, `riscv64` `ccomp-riscv64`/`gcc` under QEMU) pass ELF `readelf -h` verification and emit identical `KAT_SUMMARY_DIGEST=be881f710a24277766471641d8ca19c09fe82295c44edf65d8504085a24a8c567f9878a972f59566538a4f2287c3b8c9`.
- **3 / 3 `fc-certc` Assurance Certificates** (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `--slevel 256`) achieve `status: certified`, `bridge_status: ok`, **17 / 17** functions certified by `CertifiedEvaChecker`, and identical digest `9bcaf097` ([x86_64](./reports/certs/sha3_kdf_certc_x86_64_linux.cert.json), [aarch64](./reports/certs/sha3_kdf_certc_aarch64_linux.cert.json), [riscv64](./reports/certs/sha3_kdf_certc_riscv64_linux.cert.json)).

---

## Offline Reproduction Commands

All Docker certification runs use `--network=none` + `docker cp` (never `-v` bind mounts on OneDrive).

### 1. Full 6-Pillar Offline Certification (`framac-certc:local`)

```powershell
$cid = docker create --network=none framac-certc:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/sha3kdf /tmp/work/sha3kdf && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && cp -r /tmp/bridge /tmp/work/cil-clight-bridge && chmod -R u+w /tmp/work && timeout -k 10 2400 bash /tmp/work/sha3kdf/scripts/run_all_offline.sh'
docker cp sha3-kdf-case-study "${cid}:/tmp/sha3kdf"
docker cp wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker cp cil-clight-bridge "${cid}:/tmp/bridge"
docker start -a $cid
docker cp "${cid}:/tmp/work/sha3kdf/reports" sha3-kdf-case-study/
docker rm -f $cid
```

### 2. Upstream Frama-C WP Cross-Replay (`framac-dropin-src:local`)

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/sha3kdf /tmp/work/sha3kdf && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && chmod -R u+w /tmp/work && FRAMA_C_BIN=frama-c timeout -k 10 1800 bash /tmp/work/sha3kdf/scripts/run_wp_replay.sh /tmp/work/wp_upstream_cross_replay_report.json'
docker cp sha3-kdf-case-study "${cid}:/tmp/sha3kdf"
docker cp wp-why3-proofcheck/mlw_sync "${cid}:/tmp/wp_mlw"
docker start -a $cid
docker cp "${cid}:/tmp/work/wp_upstream_cross_replay_report.json" sha3-kdf-case-study/reports/
docker rm -f $cid
```

### 3. Host Verification, Lint, and Type Gates

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest sha3-kdf-case-study/tests -n auto
ruff check sha3-kdf-case-study
ruff format --check sha3-kdf-case-study
mypy sha3-kdf-case-study/scripts sha3-kdf-case-study/tests
```
