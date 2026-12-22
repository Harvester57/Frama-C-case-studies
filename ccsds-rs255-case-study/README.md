# Formally Verified CCSDS RS(255,223) Telemetry Coding Case Study (`ccsds-rs255-case-study/`)

An open-source, strictly offline, clean-room ISO C99 + closed ACSL + Rocq 9.2 + Frama-C 35.0 WP/RTE + CompCert 3.18 + `fc-certc` formal verification case study covering the spacecraft telemetry channel coding and framing stack:

- **CCSDS 131.0-B-5**: TM Synchronization and Channel Coding (Reed-Solomon RS(255,223) over $\mathrm{GF}(2^8)$ mod `0x187`, Berlekamp dual-basis representation, shortened virtual fill $Q$, Figure 4-1/4-2 symbol interleaving $I \in \{1..5\}$ with untransposed systematic information block and interleaved check symbols, CRC-16-CCITT, Section 10 pseudo-randomizer, 32-bit Attached Sync Marker `0x1ACFFC1D`)
- **CCSDS 132.0-B-3**: TM Space Data Link Protocol (single $(223 \cdot I)$-byte TM Transfer Frame with 6-byte primary header enforcing `tf_version == 0`, $(223 \cdot I - 8)$-byte data field, and 1 trailing 2-byte big-endian CRC-16 FECF)
- **CCSDS 133.0-B-2**: Space Packet Protocol (6-byte big-endian primary header with strict Version 0 enforcement)

---

## Reference Provenance & External Differential Oracle

All algebraic parameters, basis vectors, generator polynomial coefficients, and 24 curated test vectors are pinned in [CCSDS_131_133_MANIFEST.json](./reference/CCSDS_131_133_MANIFEST.json) and independently cross-checked against external upstream references (never vendored into this repository):

- **RS(255,223) External C Oracle**: `https://github.com/ka9q/libfec` (`LGPL-2.1`, external test oracle only, zero LGPL code in repo) pinned at commit `7c6706fb969c3f8fe6ec7778b2472762e0d88acc` (17 source/header SHA-256 digests pinned in manifest). Differential testing verified both the pure-Python evaluator and the compiled clean-room C99 implementation (`ccsds_gf256.c` + `ccsds_rs255.c`) across **170 / 170** randomized and edge-case vectors (`ENC_CONV`, `ENC_DUAL`, `DEC_CONV`, `DEC_DUAL`, `pad` in `0..222`, `0..16` scattered/burst errors, `17..20` uncorrectable errors) with **0 mismatches** and exact byte parity on `Taltab[256]`, `Tal1tab[256]`, `CCSDS_poly[33]`, and `CCSDS_alpha_to[256]`.
- **Space Packet Header Cross-Check**: `https://github.com/nasa/cFE` (`Apache-2.0`) `modules/msg/fsw/inc/ccsds_hdr.h` pinned at commit `d69c5adb21b55c78f8e307f5b62dfff61ed4d877` (SHA-256 `555b4747fe883edb6a15d2f9eaa8b89a3bb4e47157e1ab1dbd0a74bf47c59e3c`).

---

## Architecture & Module Layout

| Layer | Specification Header (Closed ACSL) | C99 Translation Unit | Scope |
| --- | --- | --- | --- |
| Shared Types | [ccsds_rs255_types.h](./c/ccsds_rs255_types.h) | -- | Locked CCSDS 131/132/133 constants, `ccsds_spp_hdr_t`, `ccsds_tm_hdr_t` |
| Layer 1: Finite Field & Dual Basis | [ccsds_gf256_spec.h](./c/ccsds_gf256_spec.h) | [ccsds_gf256.c](./c/ccsds_gf256.c) | Branchless $\mathrm{GF}(2^8)$ (`0x187`) arithmetic, $x^{254}$ inverse, Berlekamp `tal`/`tal1` transforms, palindromic `g(x)` |
| Layer 2: RS(255,223) Codec | [ccsds_rs255_spec.h](./c/ccsds_rs255_spec.h) | [ccsds_rs255.c](./c/ccsds_rs255.c) | Conventional & dual-basis encode/decode (syndromes, bounded BM, Chien, Forney with `FCR=112`, fail-closed zero-syndrome re-check), shortened fill $Q$, interleaving $I=1..5$ |
| Layer 3: Sync, CRC, & PRNG | [ccsds_sync_crc_spec.h](./c/ccsds_sync_crc_spec.h) | [ccsds_sync_crc.c](./c/ccsds_sync_crc.c) | CRC-16-CCITT (`0x1021`, init `0xFFFF`), Section 10 LFSR PRNG (`0xFF`, period 255), ASM (`0x1ACFFC1D`) |
| Layer 4: Packet & Frame Stack | [ccsds_packet_spec.h](./c/ccsds_packet_spec.h) | [ccsds_packet.c](./c/ccsds_packet.c) | SPP primary header encode/decode, TM Transfer Frame pack/unpack with FECF, end-to-end CADU TX/RX |
| Harnesses | -- | [ccsds_rs255_kat_harness.c](./c/ccsds_rs255_kat_harness.c), [ccsds_rs255_certc_harness.c](./c/ccsds_rs255_certc_harness.c) | 24-vector + exhaustive KAT harness and self-contained `fc-certc` 3-arch companion harness |

---

## Six Verification Pillars

### Pillar 1: 4-Way Spec Sync & Independent Pure-Python Evaluator

Executed via [check_spec_sync.py](./scripts/check_spec_sync.py) (report: [spec_sync_report.json](./reports/spec_sync_report.json)):

- Verifies 4-way synchronization of `tal_conv_to_dual` (8 bytes), `tal1_dual_to_conv` (8 bytes), `rs_gen_poly` (33 bytes), and `CcsdsRsGenLeaf` / `CCSDS_RS_GEN_LEAVES_TBL` (17 symmetric leaves) across Manifest/Python, C99 (including `CERTC_TAL`/`CERTC_TAL1`/`CERTC_RS_GEN_POLY` in [ccsds_rs255_certc_harness.c](./c/ccsds_rs255_certc_harness.c)), ACSL, and Rocq 9.2, plus 25 locked `#define` constants in [ccsds_rs255_types.h](./c/ccsds_rs255_types.h).
- Independently verifies all $256 \times 256$ $\mathrm{GF}(2^8)$ multiplications, $256$ $x^{254}$ inverses, $64$ Berlekamp trace-orthogonality pairs $\mathrm{Tr}(\ell_j \gamma^m) = \delta_{j,m}$, $256$-entry dual-basis bijection, all 32 roots of $g(x)$, CRC-16 `"123456789" == 0x29B1`, PRNG first 8 bytes `FF 48 0E C0 9A 0D 70 BC` and period 255, and all 24 curated manifest vectors.

### Pillar 2: Rocq 9.2 Algebraic & Functional Correctness Proofs

Verified via [rocq/verify.sh](./rocq/verify.sh) (`rocq-core.9.2.1`, Track B `CcsdsRs255Verified`; report: [rocq_report.json](./reports/rocq_report.json)):

- Zero `Admitted`, zero custom axioms, **57 / 57** audited theorems report `Closed under the global context` under `Print Assumptions` in [Audit.v](./rocq/Audit.v).
- Modules:
  - [CcsdsGf256.v](./rocq/CcsdsGf256.v) (19 theorems): $\mathrm{GF}(2^8)$ (`0x187`) field laws, multiplicative order 255 for $\alpha$ and $\beta = \alpha^{11}$, exact order 85 for $\gamma = \alpha^{117}$ ($\gcd(117, 255) = 3$), Berlekamp trace-orthogonality, and dual-basis bijection.
  - [CcsdsRsPoly.v](./rocq/CcsdsRsPoly.v) (5 theorems): Palindromic $g(x)$, all 32 roots $\alpha^{11 j}$ ($j=112..143$), universal zero-syndrome encoding theorem, and dual-basis encoder equivalence.
  - [CcsdsRsDecode.v](./rocq/CcsdsRsDecode.v) (13 theorems): Universal zero-error and single-error recovery, minimum distance $d_{\min} \ge 33$, bounded-distance uniqueness for $t \le 16$, decoder soundness (with `el <= 16` BM LFSR guard), and 8 oracle-verified KAT theorems (16 scattered, 16-byte burst, dual-basis 16-error, 17-error rejection, shortened $Q=32$, and $I=5$ untransposed-systematic 80-byte burst).
  - [CcsdsFrameSpec.v](./rocq/CcsdsFrameSpec.v) (8 theorems): CRC-16 check value and universal single-bit error detection, PRNG Table 10-1 first 8 bytes, period 255, involutive derandomizer, SPP/TM round-trips (strict version `0`), and end-to-end 16-error CADU recovery.
  - [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) (12 theorems): Concrete refutation theorems for wrong field polynomial, dual-basis corruption, generator coefficient defect, Forney FCR defect, 17-error uncorrectable pattern, wrong CRC-16 init, wrong PRNG tap, non-zero SPP version, corrupted ASM, corrupted FECF, valid-CRC non-zero `tf_version` CADU RX rejection, and BM LFSR length `el = 17 > 16` with `deg_lam = 16` rejection.

### Pillar 3: Verified Frama-C 35.0 WP + RTE Replay & Upstream Cross-Replay

Executed via [run_wp_replay.sh](./scripts/run_wp_replay.sh) with 12/12 canonical Rocq-proved `.mlw` theories overlaid into `-wp-share`, `-wp-cache none`, fail-closed `WP_UNSOUND_RE` scanning, and isolated Stage 3 `-wp-smoke-tests` (`alt-ergo,cvc5`) ([wp_scripts/README.md](./wp_scripts/README.md)):

| Translation Unit | Mode | JSON Goals Valid | Total Log Goals | Unsound Diags | Smoke Tests |
| --- | --- | --- | --- | --- | --- |
| [ccsds_gf256.c](./c/ccsds_gf256.c) | 2-stage Qed `ProofStrategy` + SMT | 206 / 206 | 212 / 212 | 0 | 7 / 7 passed |
| [ccsds_rs255.c](./c/ccsds_rs255.c) | Direct Alt-Ergo / Z3 / CVC5 | 1,207 / 1,207 | 1,211 / 1,211 | 0 | 331 / 331 passed |
| [ccsds_sync_crc.c](./c/ccsds_sync_crc.c) | Direct Alt-Ergo / Z3 / CVC5 | 91 / 91 | 99 / 99 | 0 | 24 / 24 passed |
| [ccsds_packet.c](./c/ccsds_packet.c) | Direct Alt-Ergo / Z3 / CVC5 | 411 / 411 | 417 / 417 | 0 | 79 / 79 passed |
| **Total** | **4 / 4 TUs, 12 / 12 canonical `.mlw`** | **1,915 / 1,915** | **1,939 / 1,939** | **0** | **441 / 441 passed** |

- Verified Fork (`framac-certc:local`, `frama-c-verified`): [wp_replay_report.json](./reports/wp_replay_report.json)
- Upstream Cross-Replay (`framac-dropin-src:local`, `frama-c`): [wp_upstream_cross_replay_report.json](./reports/wp_upstream_cross_replay_report.json)

### Pillar 4: Adversarial 13-Mutant Fail-Closed Rejection Suite

Executed via [run_mutants.py](./scripts/run_mutants.py) in isolated temporary directories with 12/12 canonical `.mlw` theories and `-wp-cache none` ([mutants_report.json](./reports/mutants_report.json)):

| Mutant ID | Injected Single Defect | Target Location | WP Rejected | KAT Rejected |
| --- | --- | --- | --- | --- |
| `mut_gf256_poly` | Reduction poly `0x87` -> `0x1B` | `ccsds_gf256.c:ccsds_gf_xtime` | Yes (`1/4` non-valid) | Yes (`rc=2`) |
| `mut_dual_basis_col` | Dual-basis column 0 `0x8D` -> `0x8C` | `ccsds_gf256.c:ccsds_conv_to_dual_raw` | Yes (`1/30` non-valid) | Yes (`rc=16`) |
| `mut_rs_gen_coeff` | Generator coeff `g_1` `0x5B` -> `0x5A` | `ccsds_rs255.c:ccsds_rs_gen_poly_at` | Yes (`1/3` non-valid) | Yes (`rc=30`) |
| `mut_forney_fcr_exp` | Forney exponent `FCR-1` -> `FCR` | `ccsds_rs255.c:ccsds_rs_forney_mag` | Yes (`1/10` non-valid) | Yes (`rc=33`) |
| `mut_bm_degree_guard` | BM `el`/degree guard `CCSDS_RS_T` -> `CCSDS_RS_PARITY` | `ccsds_rs255.c:ccsds_rs_berlekamp_massey` | Yes (`2/148` non-valid) | Yes (`rc=72`) |
| `mut_rs_encode_conv_noop` | No-op / zero-parity LFSR skip | `ccsds_rs255.c:ccsds_rs_encode_conv` | Yes (`2/36` non-valid) | Yes (`rc=30`) |
| `mut_rs_syndromes_zero` | Zeroed syndrome output `syn[i] = 0U` | `ccsds_rs255.c:ccsds_rs_syndromes_conv` | Yes (`1/55` non-valid) | Yes (`rc=33`) |
| `mut_rs_postcheck_disabled` | Disabled post-correction zero-syndrome re-check | `ccsds_rs255.c:ccsds_rs_decode_conv_padded` | Yes (`1/133` non-valid) | Yes (`rc=90`) |
| `mut_rs_virtual_fill_guard` | Disabled virtual-fill `err_pos[0] < pad` guard | `ccsds_rs255.c:ccsds_rs_decode_conv_padded` | Yes (`1/133` non-valid) | Yes (`rc=93`) |
| `mut_crc16_init` | CRC-16 initial seed `0xFFFF` -> `0x0000` | `ccsds_sync_crc.c:ccsds_crc16_ccitt` | Yes (`1/20` non-valid) | Yes (`rc=20`) |
| `mut_prng_tap` | LFSR feedback tap `s >> 3` -> `s >> 2` | `ccsds_sync_crc.c:ccsds_prng_byte` | Yes (`1/16` non-valid) | Yes (`rc=23`) |
| `mut_spp_version_check` | SPP Version==0 guard `ver != 0` -> `ver > 7` | `ccsds_packet.c:ccsds_spp_decode_header` | Yes (`1/32` non-valid) | Yes (`rc=75`) |
| `mut_cadu_tx_skip_prng` | Skipped Section 10 PRNG randomization | `ccsds_packet.c:ccsds_cadu_tx_packet` | Yes (`1/47` non-valid) | Yes (`rc=58`) |

### Pillar 5: CompCert 3.18 3-Architecture Certification & `fc-certc` Assurance Certificates

Executed via [run_compcert_cert.py](./scripts/run_compcert_cert.py) ([compcert_cert_report.json](./reports/compcert_cert_report.json)):

- **7-Build 3-Arch KAT Matrix**: Compiles all 4 core TUs + [ccsds_rs255_kat_harness.c](./c/ccsds_rs255_kat_harness.c) across `x86_64-linux` (`ccomp`, `gcc`, `clang`), `aarch64-linux` (`ccomp-aarch64`, `aarch64-linux-gnu-gcc` via `qemu-aarch64`), and `riscv64-linux` (`ccomp-riscv64`, `riscv64-linux-gnu-gcc` via `qemu-riscv64`), asserting verified ELF `e_machine` headers and 7/7 identical `KAT_SUMMARY_DIGEST=d7bfe4aa17eac7f1883766e99b8cc03c37d2e8ff0ee4d13dafda86ab035d92fc`.
- **`fc-certc` Translation Validation & Assurance Certificates**: Certifies [ccsds_rs255_certc_harness.c](./c/ccsds_rs255_certc_harness.c) (`--cert-eva --qemu-digest --slevel 256`, `alarms=0/0`, `bridge=ok`, `CertifiedEvaChecker` **25/25 functions**, identical digest `1067a44e`) across all 3 architectures:
  - `x86_64-linux` (`EM_X86_64`): [JSON](./reports/certs/ccsds_rs255_certc_x86_64_linux.cert.json), [HTML](./reports/certs/ccsds_rs255_certc_x86_64_linux.cert.html)
  - `aarch64-linux` (`EM_AARCH64`): [JSON](./reports/certs/ccsds_rs255_certc_aarch64_linux.cert.json), [HTML](./reports/certs/ccsds_rs255_certc_aarch64_linux.cert.html)
  - `riscv64-linux` (`EM_RISCV`): [JSON](./reports/certs/ccsds_rs255_certc_riscv64_linux.cert.json), [HTML](./reports/certs/ccsds_rs255_certc_riscv64_linux.cert.html)

---

## Offline Reproduction Commands

All Docker certification runs use `--network=none` + `docker cp` (never `-v` bind mounts on Windows OneDrive).

### 1. Full 6-Pillar Offline Certification (`framac-certc:local`)

```powershell
$cid = docker create --network=none framac-certc:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/ccsds /tmp/work/ccsds-rs255-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && cp -r /tmp/bridge /tmp/work/cil-clight-bridge && chmod -R u+w /tmp/work && bash /tmp/work/ccsds-rs255-case-study/scripts/run_all_offline.sh'
docker cp ccsds-rs255-case-study "${cid}:/tmp/ccsds"
docker cp ..\Frama-C-Verification\wp-why3-proofcheck\mlw_sync "${cid}:/tmp/wp_mlw"
docker cp ..\Frama-C-Verification\cil-clight-bridge "${cid}:/tmp/bridge"
docker start -a $cid
docker cp "${cid}:/tmp/work/ccsds-rs255-case-study/reports" ccsds-rs255-case-study/
docker rm -f $cid
```

### 2. Upstream Frama-C WP Cross-Replay (`framac-dropin-src:local`)

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work && cp -r /tmp/ccsds /tmp/work/ccsds-rs255-case-study && cp -r /tmp/wp_mlw /tmp/work/wp_mlw && chmod -R u+w /tmp/work && FRAMA_C_BIN=frama-c bash /tmp/work/ccsds-rs255-case-study/scripts/run_wp_replay.sh /tmp/work/wp_upstream_cross_replay_report.json'
docker cp ccsds-rs255-case-study "${cid}:/tmp/ccsds"
docker cp ..\Frama-C-Verification\wp-why3-proofcheck\mlw_sync "${cid}:/tmp/wp_mlw"
docker start -a $cid
docker cp "${cid}:/tmp/work/wp_upstream_cross_replay_report.json" ccsds-rs255-case-study/reports/
docker rm -f $cid
```

### 3. Host Verification, Lint, and Type Gates

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest ccsds-rs255-case-study/tests
ruff check ccsds-rs255-case-study
ruff format --check ccsds-rs255-case-study
mypy ccsds-rs255-case-study/scripts ccsds-rs255-case-study/tests
```

Master aggregated report: [ccsds_rs255_case_study_report.json](./reports/ccsds_rs255_case_study_report.json) and artifact checksums: [SHA256SUMS.json](./reports/SHA256SUMS.json).
