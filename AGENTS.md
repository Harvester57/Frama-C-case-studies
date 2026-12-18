# Frama-C Case Studies Workspace Rules

## 1. Scope & Toolchain Provenance

- This repository hosts end-to-end formally verified ISO C99 case studies proved with closed ACSL, Rocq `9.2` (Track B), Frama-C `35.0` WP + RTE (replayed on both the verified fork and upstream Frama-C), adversarial mutant suites, CompCert `3.18` 3-architecture parity, and `fc-certc` translation validation.
- Companion toolchain repositories (expected as sibling checkouts during offline Docker certification):
  - `../Frama-C-Verification` ([Harvester57/Frama-C-verification](https://github.com/Harvester57/Frama-C-verification)): Rocq models of Frama-C, the 12 canonical Rocq-proved `.mlw` WP theories (`wp-why3-proofcheck/mlw_sync/canonical_mlw`), and the `fc-certc` translation validator (`cil-clight-bridge`).
  - `../frama-c-verified` ([Harvester57/Frama-C-verified-fork](https://github.com/Harvester57/Frama-C-verified-fork)): directly compilable verified Frama-C fork and Docker images.
- Detailed engineering workflow, WP proof strategies, canonical `.mlw` overlay, and `fc-certc` certification recipes live in [`./.agents/skills/framac-wp-case-study/SKILL.md`](./.agents/skills/framac-wp-case-study/SKILL.md).

## 2. Offline Docker Execution Under Docker VMM on OneDrive

- Never use `-v` host bind mounts on Windows OneDrive paths (`dune build`, `why3`, `ocamlopt`, and `frama-c` can hang under Docker VMM).
- Always execute offline (`--network=none`) ephemeral containers using `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f`, copying inputs into a writable `/tmp/work` directory inside the container.
- Always bound container Rocq/WP commands with `timeout -k 10 <seconds>` and remove temporary containers when finished.

## 3. Verification & Hygiene Discipline

- Enforce across every case study:
  - Zero `Admitted` and zero custom `Axiom`/`Parameter`/`Conjecture` declarations in Rocq (`Print Assumptions` audited in `rocq/verify.sh`).
  - Zero `axiom`/`axiomatic` blocks in ACSL specifications (`c/*_spec.h`).
  - Strict WP hardening: 12/12 canonical `.mlw` overlay, `-wp-cache none`, fail-closed `WP_UNSOUND` diagnostic gate, isolated `-wp-smoke-tests` vacuity pass, and identical goal counts on upstream Frama-C cross-replay.
  - Zero `.lia.cache`/`.nia.cache`/`.nra.cache` files, LF line endings (`\n`), explicit `./` or `../` relative Markdown links, and zero emojis.
- Register every new case study in [`./pyproject.toml`](./pyproject.toml), [`./.github/workflows/ci.yml`](./.github/workflows/ci.yml), and [`./README.md`](./README.md).
