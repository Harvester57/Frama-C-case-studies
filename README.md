# Formally Verified C99 Cryptographic & Safety-Critical Case Studies (`Frama-C-case-studies`)

End-to-end formally verified ISO C99 cryptographic and safety-critical/aerospace implementations proved with closed, zero-axiom ACSL, Rocq `9.2` (Track B), Frama-C `35.0` WP + RTE over all 12 canonical Rocq-proved `.mlw` theories, adversarial mutation rejection suites, CompCert `3.18` 3-architecture parity (`x86_64`, `aarch64`, `riscv64`), and `fc-certc` translation validation.

This repository is the companion case-study corpus to:

- **[Harvester57/Frama-C-verification](https://github.com/Harvester57/Frama-C-verification)**: Rocq `9.2` models of Frama-C, the 12 canonical Rocq-proved `.mlw` WP background theories (`wp-why3-proofcheck/mlw_sync/canonical_mlw`), and the `fc-certc` CompCert `3.18` translation validator (`cil-clight-bridge`).
- **[Harvester57/Frama-C-verified-fork](https://github.com/Harvester57/Frama-C-verified-fork)**: directly compilable verified Frama-C `35.0` fork and Docker images.

The initial five case studies were migrated here with full commit history from `Harvester57/Frama-C-verification`.

---

## Case Study Corpus

Every figure below is relayed from the committed JSON certification reports inside each case study directory (`reports/*_case_study_report.json` and `reports/wp_upstream_cross_replay_report.json`).

| Case Study | Standard / Scope | Rocq Theorems (`Admitted`) | WP + RTE Goals (JSON / Log) | Upstream WP Cross-Replay | Mutants Rejected (WP / KAT) | KAT Builds (`ccomp`/`gcc`/`clang`) | `fc-certc` 3-Arch Certs | Docs |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| **`aes128-case-study`** | NIST FIPS 197 AES-128 (encrypt, decrypt, CT algebraic S-Box; NSA Foundation `spark-v1.0`) | `34` (`0`) | `726 / 726` (`744 / 744`) | `726 / 726` | `7 / 7` (`7 / 7`) | `7 / 7` | `3 / 3` | [README](./aes128-case-study/README.md) |
| **`p384-case-study`** | NIST FIPS 186-5 P-384 arithmetic & pre-hashed ECDSA (NSA Foundation Cryptol pin) | `75` (`0`) | `4,624 / 4,624` (`4,668 / 4,668`) | `4,624 / 4,624` | `7 / 7` (`7 / 7`) | `7 / 7` | `3 / 3` | [README](./p384-case-study/README.md) |
| **`sha3-kdf-case-study`** | NIST FIPS 202 SHA-3/SHAKE, FIPS 180-4 SHA-384, HMAC-SHA-384 & HKDF-SHA-384 | `53` (`0`) | `1,257 / 1,257` (`1,295 / 1,295`) | `1,257 / 1,257` | `8 / 8` (`8 / 8`) | `7 / 7` | `3 / 3` | [README](./sha3-kdf-case-study/README.md) |
| **`mlkem1024-case-study`** | NIST FIPS 203 ML-KEM-1024 (composing `sha3-kdf-case-study` Keccak sponge; NIST ACVP) | `44` (`0`) | `1,934 / 1,934` (`1,984 / 1,984`) | `1,934 / 1,934` | `8 / 8` (`8 / 8`) | `7 / 7` | `3 / 3` | [README](./mlkem1024-case-study/README.md) |
| **`ecgdsa-case-study`** | BSI TR-03111 / RFC 5639 `brainpoolP256r1` + `brainpoolP384r1` EC-GDSA (general-`a` Jacobian/RCB CT curves) | `170` (`0`) | `9,969 / 9,969` (`10,053 / 10,053`) | `9,969 / 9,969` | `16 / 16` (`16 / 16`) | `14 / 14` | `6 / 6` | [README](./ecgdsa-case-study/README.md) |
| **`secp384r1-mlkem1024-case-study`** | RFC 10024 `SecP384r1MLKEM1024` (`0x11ED`) + RFC 8446 TLS 1.3 HKDF-SHA-384 (`0x1302`, composing `p384`, `sha3-kdf`, `mlkem1024`) | `36` (`0`) | `1,222 / 1,222` (`1,244 / 1,244`) | `1,222 / 1,222` | `8 / 8` (`8 / 8`) | `7 / 7` | `3 / 3` | [README](./secp384r1-mlkem1024-case-study/README.md) |
| **`ccsds-rs255-case-study`** | CCSDS 131.0-B-5 RS(255,223) (conv + Berlekamp dual-basis, fill, `I=1..5`, PRNG, ASM), 132.0-B-3 TM Frame/CRC-16 & 133.0-B-2 SPP (`ka9q/libfec` + `nasa/cFE` oracle) | `57` (`0`) | `1,915 / 1,915` (`1,939 / 1,939`) | `1,915 / 1,915` | `13 / 13` (`13 / 13`) | `7 / 7` | `3 / 3` | [README](./ccsds-rs255-case-study/README.md) |
| **`aes256-gcm-case-study`** | NIST FIPS 197 AES-256 + SP 800-38D AES-256-GCM + RFC 8446 TLS 1.3 `0x1302` record AEAD (CT algebraic S-Box, branchless `GF(2^128)`/GHASH, CT unpadding; NIST ACVP) | `73` (`0`) | `3,203 / 3,203` (`3,273 / 3,273`) | `3,203 / 3,203` | `13 / 13` (`13 / 13`) | `7 / 7` | `3 / 3` | [README](./aes256-gcm-case-study/README.md) |
| **`mldsa87-case-study`** | NIST FIPS 204 ML-DSA-87 (composing `sha3-kdf-case-study` Keccak sponge; NIST ACVP + Galois Cryptol) | `68` (`0`) | `3,983 / 3,983` (`4,041 / 4,041`) | `3,983 / 3,983` | `8 / 8` (`8 / 8`) | `7 / 7` | `3 / 3` | [README](./mldsa87-case-study/README.md) |
| **`ccsds-sdls-ep-case-study`** | CCSDS 355.0-B-2 / 355.1-B-1-aligned SDLS-EP profile (TC/TM, OTAR, Key/SA Mgmt, MC) & RS(255,223) CADU link (composing `aes256-gcm` + `ccsds-rs255`; 37 self-generated 3-way vectors + 2 `nasa/CryptoLib` raw AES-256-GCM fixtures) | `74` (`0`) | `6,113 / 6,113` (`6,197 / 6,197`) | `6,113 / 6,113` | `11 / 11` (`11 / 11`) | `7 / 7` | `3 / 3` (`36/48` CertEva harness) | [README](./ccsds-sdls-ep-case-study/README.md) |
| **`tls13-cnsa2-case-study`** | IETF RFC 8446 + RFC 10024 (`0x11ED`) + `draft-ietf-tls-mldsa` (`0x0906`) + custom pinned raw-key profile (inspired by RFC 7250; not RFC 7250 wire-compliant) CNSA 2.0 1-RTT TLS 1.3 handshake (server-auth & mTLS), record AEAD & bounded `KeyUpdate` (composing all 6 sibling CNSA 2.0 case studies; 31 2-way vectors incl. 2 ACVP KDF fixtures + 23 3-way Rocq witnesses; 0 Z3 `4.13.3` goals) | `57` (`0`) | `8,635 / 8,635` (`8,691 / 8,691`) | `8,635 / 8,635` | `15 / 15` (`15 / 15`) | `7 / 7` | `3 / 3` (`36/55` CertEva harness) | [README](./tls13-cnsa2-case-study/README.md) |
| **`anssi-x509-case-study`** | Upstream `ANSSI-FR/x509-parser` (`6f3bae3c`, 5 ANSSI C TUs: 19,953 baseline / 22,264 hardened LOC + verified 6th `x509-pki-bridge.c` TU) re-verified on Frama-C 35.0 (`0` `WP_UNSOUND`, no Eva-WP chaining, `0` Z3 `4.13.3` goals, `236/236` fn coverage, `832/832` vacuity + `160/160` API smoke) + P-384/SHA-384 PKI bridge (composing `p384` + `sha3-kdf`; 33 vectors; 55 Rocq Theorems + 24 Lemmas) | `55` (`0`) | `15,452 / 15,452` (`15,558 / 15,558`) | `15,452 / 15,452` | `15 / 15` (`15 / 15`) | `7 / 7` | `3 / 3` (`26/26` CertEva, `117/117` ACSL) | [README](./anssi-x509-case-study/README.md) |

---

## NIST ACVP, Wycheproof & OpenSSL 3.5.7 Differential Validation (`acvp-conformance`)

In addition to per-case-study KATs, [acvp-conformance](./acvp-conformance/README.md) validates all six unmodified verified C99 cryptographic case studies (`aes256-gcm`, `aes128`, `sha3-kdf`, `p384`, `mlkem1024`, `mldsa87`) against external authoritative oracles:

- **NIST ACVP & CAVP (`25` suites, `33,403` upstream vectors):** **`13,168 / 13,168` executed passed, `0` failed, `20,235` explicitly skipped by scope/alignment, `0` unaccounted** (all AFT/VOT/MCT loops + four 1 GiB streaming LDT vectors per toolchain), **`25 / 25` bit-exact** between `gcc` ASan/UBSan/LSan and CompCert (`ccomp`), plus **`48 / 48` 3-arch spot-check vectors bit-exact** across `x86_64`, `aarch64` (QEMU), and `riscv64` (QEMU).
- **C2SP Project Wycheproof + NIST ACVP HKDF / TLS 1.3 KDF (`15` suites, `5,403` upstream vectors):** **`2,367 / 2,367` executed passed, `0` failed, `3,036` skipped, `0` unaccounted** across all 12 adversarial Wycheproof suites (AES-GCM, HKDF-SHA-384, HMAC-SHA-384, ECDSA P-384 P1363, ML-KEM-1024, ML-DSA-87) plus `KDA-HKDF-Sp800-56Cr1/r2` and `TLS-v1.3-KDF-RFC8446`, **`15 / 15` bit-exact** between `gcc` ASan/UBSan/LSan and CompCert.
- **OpenSSL 3.5.7 Native Differential Fuzzing (`9` targets, `3` compilers):** **`205,500` iterations / `494,176` checks (`436,168` valid + `58,008` adversarial) per compiler (`616,500` cumulative iterations / `1,482,528` checks across `gcc` ASan/UBSan/LSan, `clang` UBSan-trap, and CompCert)** directly against OpenSSL 3.5.7 `libcrypto.so.3` with **`0` mismatches, `0` sanitizer findings, and 3-way bit-exact verdict digests**.
- **Manifests & reports:** [ACVP_MANIFEST.json](./acvp-conformance/ACVP_MANIFEST.json), [WYCHEPROOF_HKDF_MANIFEST.json](./acvp-conformance/WYCHEPROOF_HKDF_MANIFEST.json), [acvp_conformance_report.json](./acvp-conformance/reports/acvp_conformance_report.json), [acvp_compcert_parity_report.json](./acvp-conformance/reports/acvp_compcert_parity_report.json), [wycheproof_hkdf_report.json](./acvp-conformance/reports/wycheproof_hkdf_report.json), [openssl_diff_fuzz_report.json](./acvp-conformance/reports/openssl_diff_fuzz_report.json), and [SHA256SUMS.json](./acvp-conformance/reports/SHA256SUMS.json).

---

## Six-Pillar Certification Architecture

Every case study follows the same six-pillar offline verification pipeline (documented in [`./.agents/skills/framac-wp-case-study/SKILL.md`](./.agents/skills/framac-wp-case-study/SKILL.md)):

1. **Specification Traceability & 4-Way Sync**: pins upstream Cryptol / NIST ACVP / BSI test vectors in `reference/*_MANIFEST.json` and cross-checks constants and reference evaluators across C99, ACSL, Rocq, and Python (`scripts/check_spec_sync.py`).
2. **Rocq `9.2` Mathematical Proofs**: proves field, group, sponge, lattice, or cipher algebra and negative witnesses in Rocq (`rocq/verify.sh`) with zero `Admitted` and zero custom axioms (`Print Assumptions`).
3. **Closed ACSL + Frama-C `35.0` WP + RTE Replay**: verifies all C translation units under `-wp -wp-rte -wp-cache none` with all 12 canonical Rocq-proved `.mlw` theories overlaid, fail-closed `WP_UNSOUND` diagnostic gating, an isolated `-wp-smoke-tests` vacuity pass, and identical goal counts across both `frama-c-verified` and upstream `frama-c` (`scripts/run_wp_replay.sh`).
4. **Adversarial Mutant Rejection**: injects targeted cryptographic and boundary defects and confirms every mutant is rejected by both WP and the KAT suite (`scripts/run_mutants.py`).
5. **CompCert `3.18` + GCC + Clang 3-Architecture Parity**: compiles and executes KAT harnesses across `x86_64`, `aarch64`, and `riscv64` (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`, `gcc`, `clang` + QEMU user-mode + `readelf -h`) and asserts byte-identical output digests (`scripts/run_compcert_cert.py`).
6. **`fc-certc` Translation Validation & SHA-256 Binding**: validates compiled binaries against the verified Frama-C/CompCert Clight bridge across all three target architectures and binds every source, script, certificate, and JSON report in `reports/SHA256SUMS.json`.

---

## Quick Start (Windows PowerShell)

### 1. Host Verification Suite & Linters

Validates all committed certification reports, `SHA256SUMS.json` manifests, 4-way spec synchronization, Rocq/ACSL hygiene, LF line endings, and relative Markdown links across all twelve case studies:

```powershell
$env:PYTHONIOENCODING = "utf-8"
python -m pytest -n auto
$lintTargets = @((Resolve-Path "*-case-study/tests").Path) + @((Resolve-Path "tls13-cnsa2-case-study/scripts").Path) + @((Resolve-Path "anssi-x509-case-study/scripts").Path) + @((Resolve-Path "acvp-conformance/tests").Path) + @((Resolve-Path "acvp-conformance/scripts").Path)
python -m ruff check $lintTargets
python -m ruff format --check $lintTargets
python -m mypy tls13-cnsa2-case-study/tests anssi-x509-case-study/tests acvp-conformance/tests
python -m mypy tls13-cnsa2-case-study/scripts
python -m mypy anssi-x509-case-study/scripts
python -m mypy acvp-conformance/scripts
```

### 2. Offline Docker Certification Replay

Full Rocq, WP/RTE, mutant, CompCert `3.18`, and `fc-certc` replays run strictly offline (`--network=none`) inside `framac-certc:local` and `framac-dropin-src:local` via `docker create` + `docker cp` + `docker start -a` + `docker rm -f` (avoiding `-v` bind mounts on OneDrive).

Stage the target case study directory alongside `wp-why3-proofcheck/mlw_sync/canonical_mlw` and `cil-clight-bridge` from a sibling checkout of [Harvester57/Frama-C-verification](https://github.com/Harvester57/Frama-C-verification) (`sha3-kdf-case-study` when replaying `mlkem1024-case-study` or `mldsa87-case-study`; `p384-case-study`, `sha3-kdf-case-study`, and `mlkem1024-case-study` when replaying `secp384r1-mlkem1024-case-study`; `aes128-case-study` and `secp384r1-mlkem1024-case-study` when replaying `aes256-gcm-case-study`; `aes256-gcm-case-study` and `ccsds-rs255-case-study` when replaying `ccsds-sdls-ep-case-study`; `p384-case-study`, `sha3-kdf-case-study`, `mlkem1024-case-study`, `secp384r1-mlkem1024-case-study`, `aes256-gcm-case-study`, and `mldsa87-case-study` when replaying `tls13-cnsa2-case-study`; `p384-case-study` and `sha3-kdf-case-study` when replaying `anssi-x509-case-study`). See each case study's `README.md` for its exact replay command.
