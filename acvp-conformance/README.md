# NIST ACVP & CAVP Offline Conformance Suite

End-to-end offline conformance validation of the repository's unmodified formally verified ISO C99 cryptographic implementations against pinned official **NIST ACVP-Server** (`v1.1.0.44`) JSON test suites and **NIST CSRC CAVP SP 800-38D** AES-256-GCM test vectors, cross-checked for bit-exact parity between `gcc` (`-fsanitize=address,undefined` with LeakSanitizer) and the **CompCert** verified C compiler across `x86_64-linux`, `aarch64-linux` (QEMU), and `riscv64-linux` (QEMU).

## Headline Results

All results below are taken verbatim from [acvp_conformance_report.json](./reports/acvp_conformance_report.json) and [acvp_compcert_parity_report.json](./reports/acvp_compcert_parity_report.json) generated in an offline (`--network=none`) `framac-certc:local` container with zero host bind mounts:

| Metric | Value |
| :--- | :--- |
| Overall conformance status | `passed` |
| Manifest verification (`ACVP_MANIFEST.json`) | `passed` (46 ACVP JSON files + 2 CAVP RSP files; SHA-256 `518ab6f670454af9...`) |
| Suites evaluated | **25** (23 official ACVP JSON suites + 2 official CAVP RSP suites) |
| Total upstream test groups | **1,875** |
| Total upstream vectors | **33,403** |
| Executed vectors | **13,168** (`13,168` passed, **`0` failed**) |
| Explicitly skipped vectors | **20,235** (100% itemized by scope/alignment reason) |
| Unaccounted vectors | **`0`** (`13,168 + 20,235 = 33,403`) |
| Full-corpus `gcc_asan_ubsan` vs `compcert_x86_64` parity | **25 / 25 suites bit-exact** (overall verdict digest `20c9a7d6bbfef58e...`) |
| 3-arch CompCert cross-arch spot-check (`x86_64` / `aarch64` / `riscv64`) | **48 / 48 vectors bit-exact** across all 4 builds (digest `a54f5a1154395eb8...`) |
| Total offline container wall time | `877.845s` (`14m 38s`, including 4 x 1 GiB LDT streaming per toolchain = 8 GiB total) |

### Extended External Oracles: Wycheproof + ACVP HKDF/TLS 1.3 KDF & OpenSSL 3.5.7 Differential Fuzzing

| Validation Track | Report | Scope | Executed / Checks | Failures / Mismatches | Compiler Parity |
| :--- | :--- | :--- | ---: | ---: | :--- |
| **C2SP Wycheproof + NIST ACVP HKDF / TLS 1.3 KDF** | [wycheproof_hkdf_report.json](./reports/wycheproof_hkdf_report.json) | 12 Wycheproof suites (`cb2308fa`) + 3 ACVP HKDF/TLS 1.3 KDF suites (`v1.1.0.44`), `5,403` upstream vectors | **2,367 / 2,367** passed (`3,036` skipped, `0` unaccounted) | **`0`** | **15 / 15 bit-exact** (`gcc_asan_ubsan` vs `compcert_x86_64`, digest `0e6da5482711...`) |
| **OpenSSL 3.5.7 Native Differential Fuzzing** | [openssl_diff_fuzz_report.json](./reports/openssl_diff_fuzz_report.json) | 9 targets across all 6 case studies vs `/usr/lib/x86_64-linux-gnu/libcrypto.so.3` (`OpenSSL 3.5.7`) | **205,500** iters / **494,176** checks per compiler (**616,500** iters / **1,482,528** checks across 3 compilers) | **`0`** | **3-way bit-exact** (`gcc_asan_ubsan`, `clang_ubsan_trap`, `compcert_x86_64`, digest `65c090066139...`) |

## Anti-Gaming & Scope Guarantees

1. **Unmodified verified C99 targets**: Every C conformance runner in [c/](./c/) links directly against the unmodified verified C99 sources under [aes256-gcm-case-study](../aes256-gcm-case-study/c/), [aes128-case-study](../aes128-case-study/c/), [sha3-kdf-case-study](../sha3-kdf-case-study/c/), [p384-case-study](../p384-case-study/c/), [mlkem1024-case-study](../mlkem1024-case-study/c/), and [mldsa87-case-study](../mldsa87-case-study/c/).
2. **Fail-closed corpus integrity**: [run_acvp_conformance.py](./scripts/run_acvp_conformance.py) verifies byte length and SHA-256 of all 48 pinned corpus files against [ACVP_MANIFEST.json](./ACVP_MANIFEST.json) before compiling or executing any vector.
3. **Zero unaccounted vectors**: Every suite strictly enforces `executed_passed + executed_failed + sum(skipped_by_reason.values()) == total_upstream_vectors`.
4. **Verbatim failure reporting**: Any mismatch is recorded verbatim (`tgId`, `tcId`, `testType`, `expected`, `actual`, `detail`) and fails the run with a non-zero exit code; no vector is silently filtered.
5. **Fail-closed GCM decryption leak check**: On every `FAIL` vector in `CAVP-AES-256-GCM-Decrypt` (`Taglen == 128`), [acvp_runner_aes_gcm.c](./c/acvp_runner_aes_gcm.c) pre-fills the plaintext buffer with `0xA5` sentinel bytes before calling `aes256_gcm_open` and asserts both rejection (`rc != 0`) and complete zeroization (`zeroed == 1`).

## Upstream Corpus Provenance

- **NIST ACVP-Server**: `usnistgov/ACVP-Server` tag `v1.1.0.44`, commit `c719d09ba78c58c8a2083f0967c23fafb2e088bc` (`gen-val/json-files/`, 23 suites / 46 JSON files), fetched and pinned via [fetch_acvp_corpus.py](./scripts/fetch_acvp_corpus.py).
- **NIST CSRC CAVP SP 800-38D (GCMVS)**: `gcmtestvectors.zip` (`9,154,174` bytes, SHA-256 `f9fc479e134cde2980b3bb7cddbcb567b2cd96fd753835243ed067699f26a023`), supplying `gcmEncryptExtIV256.rsp` (525 groups, 7,875 vectors, SHA-256 `4448b4998c3f58cd...`) and `gcmDecrypt256.rsp` (525 groups, 7,875 vectors, SHA-256 `ed318735a517d5a8...`).
  - **Rationale**: Upstream `usnistgov/ACVP-Server` `gen-val/json-files/ACVP-AES-GCM-1.0` registers only `keyLen == 128` (60 vectors, 0 AES-256-GCM vectors). Those 60 vectors are explicitly accounted as `keylen_out_of_scope_128`, while the official NIST CAVP SP 800-38D AES-256-GCM `.rsp` files provide complete encrypt and decrypt coverage.

## Toolchains & Multi-Architecture Parity

Exact compiler version strings captured verbatim inside offline container `framac-certc:local` (`Linux-7.0.14-linuxkit-x86_64-with-glibc2.41`, Python `3.14.10`):

| Toolchain ID | Target | Compiler & Exact Version String | Flags / Runtime | ELF Verified | Coverage & Digest |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `gcc_asan_ubsan` | `x86_64-linux` | `gcc (Debian 14.2.0-19) 14.2.0` | `-std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined` (`detect_leaks=1`) | 5/5 `EM_X86_64` | Full 25 suites (`13,168/13,168`) + 48/48 spot-check |
| `compcert_x86_64` | `x86_64-linux` | `The CompCert C verified compiler, version 3.17` | `-fstruct-passing -O2` | 5/5 `EM_X86_64` | Full 25 suites (`13,168/13,168`, 25/25 bit-exact) + 48/48 spot-check |
| `compcert_aarch64` | `aarch64-linux` | `The CompCert C verified compiler, version 3.17` (`ccomp-aarch64`) | `-fstruct-passing -O2` (`qemu-aarch64 -L /usr/aarch64-linux-gnu`) | 5/5 `EM_AARCH64` | 48/48 cross-arch spot-check (`1.81s`, bit-exact) |
| `compcert_riscv64` | `riscv64-linux` | `The CompCert C verified compiler, version 3.17` (`ccomp-riscv64`) | `-fstruct-passing -O2` (`qemu-riscv64 -L /usr/riscv64-linux-gnu`) | 5/5 `EM_RISCV` | 48/48 cross-arch spot-check (`1.80s`, bit-exact) |

All 4 toolchains across all 3 ISAs produced the identical cross-architecture spot-check SHA-256 digest `a54f5a1154395eb8bdfcf19128d6d693c86a9faac1b9622a28947d1abbddea1a` across all 5 runners.

## Per-Suite Conformance Matrix (25 / 25 Suites)

| Suite ID | Case Study Target | Groups | Upstream | Passed | Failed | Skipped | GCC-ASan (s) | CompCert x86_64 (s) | Parity | Verdict Digest (prefix) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: | :--- |
| `ACVP-AES-GCM-1.0` | [aes256-gcm-case-study](../aes256-gcm-case-study/README.md) | 4 | 60 | 0 | 0 | 60 | 0.000 | 0.000 | exact | `e3b0c44298fc` |
| `ACVP-AES-ECB-1.0` | [aes256-gcm](../aes256-gcm-case-study/README.md) + [aes128](../aes128-case-study/README.md) | 36 | 2,144 | 1,422 | 0 | 722 | 8.189 | 31.322 | exact | `1e6280325067` |
| `SHA3-256-2.0` | [sha3-kdf-case-study](../sha3-kdf-case-study/README.md) | 3 | 1,199 | 153 | 0 | 1,046 | 98.327 | 48.807 | exact | `6900ffe84495` |
| `SHA3-384-2.0` | [sha3-kdf-case-study](../sha3-kdf-case-study/README.md) | 3 | 943 | 120 | 0 | 823 | 123.661 | 60.515 | exact | `39d174dda60a` |
| `SHA3-512-2.0` | [sha3-kdf-case-study](../sha3-kdf-case-study/README.md) | 3 | 687 | 88 | 0 | 599 | 177.161 | 91.714 | exact | `47e517d88aed` |
| `SHAKE-128-1.0` | [sha3-kdf-case-study](../sha3-kdf-case-study/README.md) | 3 | 1,905 | 237 | 0 | 1,668 | 2.555 | 1.438 | exact | `2206a7d7ac8b` |
| `SHAKE-256-1.0` | [sha3-kdf-case-study](../sha3-kdf-case-study/README.md) | 3 | 1,661 | 211 | 0 | 1,450 | 3.089 | 1.496 | exact | `1533032256a2` |
| `SHAKE-128-FIPS202` | [sha3-kdf-case-study](../sha3-kdf-case-study/README.md) | 1 | 269 | 269 | 0 | 0 | 0.073 | 0.065 | exact | `be54a32e9477` |
| `SHAKE-256-FIPS202` | [sha3-kdf-case-study](../sha3-kdf-case-study/README.md) | 1 | 237 | 41 | 0 | 196 | 0.023 | 0.019 | exact | `cc915320e167` |
| `SHA2-384-1.0` | [sha3-kdf-case-study](../sha3-kdf-case-study/README.md) | 3 | 1,029 | 134 | 0 | 895 | 15.325 | 15.201 | exact | `f032522c1007` |
| `HMAC-SHA2-384-1.0` | [sha3-kdf-case-study](../sha3-kdf-case-study/README.md) | 13 | 975 | 975 | 0 | 0 | 0.096 | 0.046 | exact | `0623fe466f3b` |
| `HMAC-SHA2-384-2.0` | [sha3-kdf-case-study](../sha3-kdf-case-study/README.md) | 1 | 150 | 150 | 0 | 0 | 0.032 | 0.008 | exact | `421a00c2b50d` |
| `ML-KEM-keyGen-FIPS203` | [mlkem1024-case-study](../mlkem1024-case-study/README.md) | 3 | 75 | 25 | 0 | 50 | 0.610 | 1.381 | exact | `252e135755b4` |
| `ML-KEM-encapDecap-FIPS203` | [mlkem1024-case-study](../mlkem1024-case-study/README.md) | 12 | 165 | 55 | 0 | 110 | 0.051 | 0.074 | exact | `73fc9489335d` |
| `ML-DSA-keyGen-FIPS204` | [mldsa87-case-study](../mldsa87-case-study/README.md) | 3 | 75 | 25 | 0 | 50 | 0.567 | 5.637 | exact | `531a04f47551` |
| `ML-DSA-sigGen-FIPS204` | [mldsa87-case-study](../mldsa87-case-study/README.md) | 24 | 360 | 90 | 0 | 270 | 1.159 | 0.771 | exact | `73b2382d07f0` |
| `ML-DSA-sigVer-FIPS204` | [mldsa87-case-study](../mldsa87-case-study/README.md) | 12 | 180 | 45 | 0 | 135 | 0.378 | 0.212 | exact | `91c66603c7a9` |
| `ECDSA-KeyGen-FIPS186-5` | [p384-case-study](../p384-case-study/README.md) | 24 | 72 | 6 | 0 | 66 | 0.934 | 0.623 | exact | `03166ae3fc5a` |
| `ECDSA-KeyVer-FIPS186-5` | [p384-case-study](../p384-case-study/README.md) | 12 | 36 | 3 | 0 | 33 | 0.005 | 0.000 | exact | `da6933897df2` |
| `ECDSA-KeyVer-1.0` | [p384-case-study](../p384-case-study/README.md) | 15 | 45 | 3 | 0 | 42 | 0.001 | 0.008 | exact | `ea959c5ba2bf` |
| `ECDSA-SigGen-FIPS186-5` | [p384](../p384-case-study/README.md) + [sha3-kdf](../sha3-kdf-case-study/README.md) | 288 | 2,880 | 60 | 0 | 2,820 | 17.807 | 10.543 | exact | `b6a07eb45dcb` |
| `ECDSA-SigVer-FIPS186-5` | [p384](../p384-case-study/README.md) + [sha3-kdf](../sha3-kdf-case-study/README.md) | 28 | 196 | 28 | 0 | 168 | 1.099 | 0.556 | exact | `c81470e0088b` |
| `ECDSA-SigVer-1.0` | [p384](../p384-case-study/README.md) + [sha3-kdf](../sha3-kdf-case-study/README.md) | 330 | 2,310 | 28 | 0 | 2,282 | 1.074 | 0.627 | exact | `43b1d9250f5a` |
| `CAVP-AES-256-GCM-Encrypt` | [aes256-gcm-case-study](../aes256-gcm-case-study/README.md) | 525 | 7,875 | 7,875 | 0 | 0 | 1.743 | 3.407 | exact | `c578ea7019f3` |
| `CAVP-AES-256-GCM-Decrypt` | [aes256-gcm-case-study](../aes256-gcm-case-study/README.md) | 525 | 7,875 | 1,125 | 0 | 6,750 | 0.116 | 0.385 | exact | `69063c851303` |
| **Total** | **All 6 cryptographic case studies** | **1,875** | **33,403** | **13,168** | **0** | **20,235** | **454.073s** | **274.854s** | **25/25** | `20c9a7d6bbfe` |

## Explicit Skip Accounting & Technical Notes

Every single skipped vector (`20,235` total) is accounted under a specific scope or alignment reason in [acvp_conformance_report.json](./reports/acvp_conformance_report.json):

- **Truncated AES-GCM decryption tags (`decrypt_taglen_lt_128_out_of_scope`: `6,750`)**: `aes256_gcm_open` enforces full 128-bit NIST SP 800-38D tags (`GCM_TAG_BYTES = 16`). All `1,125` `Taglen == 128` decrypt vectors (559 valid plaintext recoveries + 566 authentication failures with `0xA5` sentinel zeroization verified) and all `7,875` encrypt vectors (comparing full ciphertext and `Taglen / 8` tag prefix across 32..128-bit tag lengths) are executed.
- **Bit-oriented hash/XOF lengths (`non_byte_aligned_msg_len`: `5,574`; `non_byte_aligned_out_len`: `1,091`)**: The verified C99 SHA-3, SHAKE, and SHA-384 APIs operate on byte-oriented buffers (`uint8_t *`). Every byte-aligned AFT, VOT, and MCT vector is executed.
- **Out-of-scope curves, parameter sets, and key lengths**:
  - ECDSA non-P-384 curves (`B-*`, `K-*`, `P-192`, `P-224`, `P-256`, `P-521`): `5,084`
  - AES-192 ECB (`keylen_out_of_scope_192`): `722`; ACVP AES-128 GCM (`keylen_out_of_scope_128`): `60`
  - ML-DSA-44 / ML-DSA-65: `410`; ML-KEM-512 / ML-KEM-768: `160`
- **Out-of-scope ECDSA hash algorithms and modes**:
  - `SP800-106` randomized hashing (`sp800_106_randomized_hashing_out_of_scope`): `197`
  - Unimplemented legacy/other hash algorithms (`SHA-1`, `SHA2-224`, `SHA2-256`, `SHA2-512`, `SHA2-512/224`, `SHA2-512/256`, `SHA3-224`): `130`
  - Supported P-384 hashes verified empirically against NIST FIPS 186-5 vectors: `SHA2-384`, `SHA3-256` (16 zero-byte left pad + 32 B), `SHA3-384`, `SHA3-512` (leftmost 48 B), `SHAKE-128` (256-bit / 32 B output left-padded with 16 zero bytes to 48 B), and `SHAKE-256` (leftmost 384 bits / 48 B of 512-bit output).
- **ML-DSA HashML-DSA pre-hash (`prehash_out_of_scope`: `45`)**: All `90` ML-DSA-87 `sigGen` and `45` `sigVer` vectors covering pure external, internal, and `externalMu` interfaces (both deterministic and hedged) are executed; `preHash` (HashML-DSA) is out of scope of [mldsa87-case-study](../mldsa87-case-study/README.md).
- **Multi-GiB LDT streaming (`ldt_gt_1gib_impractical`: `12`)**:
  - All four **1 GiB** LDT streaming vectors (`SHA2-384-1.0` `tcId=1026`, `SHA3-256-2.0` `tcId=1197`, `SHA3-384-2.0` `tcId=940`, `SHA3-512-2.0` `tcId=686` — **4 GiB per toolchain, 8 GiB total**) are executed and verified bit-exact under both `gcc_asan_ubsan` and `compcert_x86_64`.
  - The remaining twelve 2/4/8 GiB LDT vectors (56 GiB per toolchain, 112 GiB total; projected ~140 min across both toolchains) are skipped by default when `--ldt-max-bytes` is `1073741824` (1 GiB). Full 60 GiB/toolchain replay is supported via `--ldt-max-bytes 8589934592` (or `--include-ldt`).

## Directory Structure

- [ACVP_MANIFEST.json](./ACVP_MANIFEST.json): Pinned SHA-256 manifest for all 46 ACVP JSON files and 2 CAVP RSP files.
- [WYCHEPROOF_HKDF_MANIFEST.json](./WYCHEPROOF_HKDF_MANIFEST.json): Pinned SHA-256 manifest for all 12 C2SP Wycheproof JSON suites and 3 NIST ACVP HKDF / TLS 1.3 KDF suites.
- [c/acvp_hex_io.h](./c/acvp_hex_io.h): Shared pure ISO C99 hex codec and line-protocol I/O helpers.
- [c/acvp_runner_aes_gcm.c](./c/acvp_runner_aes_gcm.c): AES-256-GCM (seal + fail-closed open) and AES-128/256-ECB (AFT + MCT) runner.
- [c/acvp_runner_sha3_kdf.c](./c/acvp_runner_sha3_kdf.c): SHA3-256/384/512, SHAKE-128/256, SHA-384, HMAC-SHA-384, and HKDF-SHA-384 (AFT/VOT/MCT/LDT/extract/expand) runner.
- [c/acvp_runner_p384.c](./c/acvp_runner_p384.c): ECDSA P-384 KeyGen, KeyVer, SigVer (raw & P1363), and SigGen (upstream verify + CT/non-CT sign-verify round-trip) runner.
- [c/acvp_runner_mlkem1024.c](./c/acvp_runner_mlkem1024.c): FIPS 203 ML-KEM-1024 keyGen, encaps, decaps, ek/dk check runner.
- [c/acvp_runner_mldsa87.c](./c/acvp_runner_mldsa87.c): FIPS 204 ML-DSA-87 keyGen, sign/verify (external pure, internal, externalMu) runner.
- [fuzz/diff_fuzz_sym_hash.c](./fuzz/diff_fuzz_sym_hash.c): Native C99 OpenSSL 3.5.7 `dlopen` differential fuzzer (`200,000` iters / `450,008` checks across AES-256-GCM, AES-128/256-ECB, SHA-3/SHAKE, SHA-384, HMAC-SHA-384, HKDF-SHA-384).
- [fuzz/diff_fuzz_asym_pqc.c](./fuzz/diff_fuzz_asym_pqc.c): Native C99 OpenSSL 3.5.7 `dlopen` differential fuzzer (`5,500` iters / `44,168` checks across ECDSA P-384, ML-KEM-1024 incl. implicit rejection, and ML-DSA-87 incl. deterministic/internal/externalMu).
- [scripts/fetch_acvp_corpus.py](./scripts/fetch_acvp_corpus.py): Upstream ACVP/CAVP corpus fetcher and fail-closed SHA-256 verifier.
- [scripts/fetch_wycheproof_hkdf_corpus.py](./scripts/fetch_wycheproof_hkdf_corpus.py): Upstream Wycheproof + ACVP HKDF/TLS 1.3 KDF corpus fetcher and verifier.
- [scripts/run_acvp_conformance.py](./scripts/run_acvp_conformance.py): Multi-toolchain ACVP/CAVP conformance, CompCert parity, and cross-arch spot-check driver.
- [scripts/run_docker_conformance.py](./scripts/run_docker_conformance.py): Offline `--network=none` ephemeral Docker orchestrator for ACVP/CAVP (zero `-v` bind mounts).
- [scripts/run_wycheproof_hkdf.py](./scripts/run_wycheproof_hkdf.py): Multi-toolchain Wycheproof + ACVP HKDF/TLS 1.3 KDF conformance and parity driver.
- [scripts/run_docker_wycheproof_hkdf.py](./scripts/run_docker_wycheproof_hkdf.py): Offline `--network=none` ephemeral Docker orchestrator for Wycheproof + ACVP HKDF/TLS 1.3 KDF.
- [scripts/run_openssl_diff_fuzz.py](./scripts/run_openssl_diff_fuzz.py): 3-compiler (`gcc` ASan/UBSan/LSan, `clang` UBSan-trap, CompCert) OpenSSL 3.5.7 differential fuzzing driver.
- [scripts/run_docker_openssl_diff_fuzz.py](./scripts/run_docker_openssl_diff_fuzz.py): Offline `--network=none` ephemeral Docker orchestrator for OpenSSL 3.5.7 differential fuzzing.
- [tests/test_acvp_conformance.py](./tests/test_acvp_conformance.py): Pytest verification suite for ACVP/CAVP manifests, reports, hygiene, and `SHA256SUMS.json`.
- [tests/test_wycheproof_hkdf.py](./tests/test_wycheproof_hkdf.py): Pytest verification suite for Wycheproof + ACVP HKDF/TLS 1.3 KDF manifests and report.
- [tests/test_openssl_diff_fuzz.py](./tests/test_openssl_diff_fuzz.py): Pytest verification suite for the 3-compiler OpenSSL 3.5.7 differential fuzzing report and hygiene.
- [reports/acvp_conformance_report.json](./reports/acvp_conformance_report.json): Full ACVP/CAVP conformance report with per-suite vector accounting and verdict digests.
- [reports/acvp_compcert_parity_report.json](./reports/acvp_compcert_parity_report.json): GCC-ASan/UBSan vs CompCert x86_64/aarch64/riscv64 parity report.
- [reports/wycheproof_hkdf_report.json](./reports/wycheproof_hkdf_report.json): Full 15-suite Wycheproof + ACVP HKDF/TLS 1.3 KDF conformance and parity report.
- [reports/openssl_diff_fuzz_report.json](./reports/openssl_diff_fuzz_report.json): Full 3-compiler OpenSSL 3.5.7 differential fuzzing campaign report.
- [reports/SHA256SUMS.json](./reports/SHA256SUMS.json): SHA-256 integrity manifest covering all committed conformance sources, fuzzers, scripts, tests, documentation, and reports.

## Reproducing Offline

1. Verify pinned corpus integrity offline:
   ```bash
   python acvp-conformance/scripts/fetch_acvp_corpus.py --verify-only
   python acvp-conformance/scripts/fetch_wycheproof_hkdf_corpus.py --verify-only
   ```
2. Run the offline Docker conformance & differential fuzzing campaigns (`--network=none`, zero `-v` bind mounts):
   ```bash
   python acvp-conformance/scripts/run_docker_conformance.py --timeout 1800
   python acvp-conformance/scripts/run_docker_wycheproof_hkdf.py --timeout 600
   python acvp-conformance/scripts/run_docker_openssl_diff_fuzz.py --timeout 1200
   ```
3. Run host QA tests, linter, formatter check, and static type check:
   ```bash
   pytest acvp-conformance/tests
   ruff check acvp-conformance/scripts acvp-conformance/tests
   ruff format --check acvp-conformance/scripts acvp-conformance/tests
   mypy acvp-conformance/scripts acvp-conformance/tests
   ```
