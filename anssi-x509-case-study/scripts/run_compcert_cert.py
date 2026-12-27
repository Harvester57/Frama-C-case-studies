#!/usr/bin/env python3
"""CompCert 3.18 3-architecture certification & fc-certc bridge runner for
anssi-x509-case-study.

Runs strictly offline inside framac-certc:local (--network=none):
  1. Compiles all 6 verified ANSSI x509-parser + PKI bridge C99 TUs plus the KAT
     harness together with the verified read-only sibling C libraries (12 C TUs):
       - p384-case-study/c/{p384_field,p384_scalar,p384_curve,p384_ecdsa}.c
       - sha3-kdf-case-study/c/sha384_core.c
       - anssi-x509-case-study/c/{x509-utils,x509-common,x509-crl-parser,
         x509-cert-parser,x509-parser,x509-pki-bridge,anssi_x509_kat_harness}.c
     7-build 3-architecture parity matrix:
       - x86_64-linux:  ccomp -fstruct-passing -O2, gcc -std=c99 -O0, gcc -std=c99 -O2,
                        clang -std=c99 -O0, clang -std=c99 -O2
       - aarch64-linux: ccomp-aarch64 -fstruct-passing -O2 (QEMU user-mode)
       - riscv64-linux: ccomp-riscv64 -fstruct-passing -O2 (QEMU user-mode)
     Verifies ELF e_machine headers, exit code 0, and 7/7 bit-exact
     KAT_SUMMARY_DIGEST=<64-hex> parity.
  2. Builds cil-clight-bridge/fc_certc tools (if needed) and certifies
     c/anssi_x509_certc_harness.c across x86_64-linux, aarch64-linux, and
     riscv64-linux (--cert-eva --qemu-digest --slevel 256), writing JSON and
     HTML Assurance Certificates to reports/certs/.
  3. Writes reports/compcert_cert_report.json.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import subprocess
import tempfile
import time
from typing import Any

LOCAL_KAT_SOURCES: tuple[str, ...] = (
    "x509-utils.c",
    "x509-common.c",
    "x509-crl-parser.c",
    "x509-cert-parser.c",
    "x509-parser.c",
    "x509-pki-bridge.c",
    "anssi_x509_kat_harness.c",
)

REQUIRED_CERTIFIED_PARSER_FUNCTIONS: tuple[str, ...] = (
    "certc_parse_id_len",
    "certc_parse_integer",
    "certc_check_extensions_seq",
    "certc_parse_x509_cert_core",
    "certc_parse_x509_crl_core",
    "certc_parse_x509_cert_relaxed",
    "certc_parse_x509_crl_relaxed",
)
MIN_CERTC_ACSL_TOTAL = 15

SIBLING_SPECS: tuple[tuple[str, str, tuple[str, ...]], ...] = (
    ("p384", "p384-case-study", ("p384_field.c", "p384_scalar.c", "p384_curve.c", "p384_ecdsa.c")),
    ("sha3", "sha3-kdf-case-study", ("sha384_core.c",)),
)

KAT_DIGEST_RE = re.compile(r"^KAT_SUMMARY_DIGEST=([0-9a-fA-F]{64})$")
CERTC_DIGEST_RE = re.compile(r"^CERTC_DIGEST=[0-9a-f]{8}$")

BUILD_MATRIX: list[dict[str, Any]] = [
    {
        "id": "x86_64_ccomp",
        "target": "x86_64-linux",
        "compiler": "ccomp",
        "cmd": ["ccomp", "-fstruct-passing", "-O2"],
        "elf_expected": "EM_X86_64",
        "readelf_pattern": r"Advanced Micro Devices X86-64",
        "runner": [],
    },
    {
        "id": "aarch64_ccomp",
        "target": "aarch64-linux",
        "compiler": "ccomp-aarch64",
        "cmd": ["ccomp-aarch64", "-fstruct-passing", "-O2"],
        "elf_expected": "EM_AARCH64",
        "readelf_pattern": r"AArch64",
        "runner": ["qemu-aarch64", "-L", "/usr/aarch64-linux-gnu"],
    },
    {
        "id": "riscv64_ccomp",
        "target": "riscv64-linux",
        "compiler": "ccomp-riscv64",
        "cmd": ["ccomp-riscv64", "-fstruct-passing", "-O2"],
        "elf_expected": "EM_RISCV",
        "readelf_pattern": r"RISC-V",
        "runner": ["qemu-riscv64", "-L", "/usr/riscv64-linux-gnu"],
    },
    {
        "id": "x86_64_gcc_O0",
        "target": "x86_64-linux",
        "compiler": "gcc",
        "cmd": ["gcc", "-std=c99", "-O0"],
        "elf_expected": "EM_X86_64",
        "readelf_pattern": r"Advanced Micro Devices X86-64",
        "runner": [],
    },
    {
        "id": "x86_64_gcc_O2",
        "target": "x86_64-linux",
        "compiler": "gcc",
        "cmd": ["gcc", "-std=c99", "-O2"],
        "elf_expected": "EM_X86_64",
        "readelf_pattern": r"Advanced Micro Devices X86-64",
        "runner": [],
    },
    {
        "id": "x86_64_clang_O0",
        "target": "x86_64-linux",
        "compiler": "clang",
        "cmd": ["clang", "-std=c99", "-O0"],
        "elf_expected": "EM_X86_64",
        "readelf_pattern": r"Advanced Micro Devices X86-64",
        "runner": [],
    },
    {
        "id": "x86_64_clang_O2",
        "target": "x86_64-linux",
        "compiler": "clang",
        "cmd": ["clang", "-std=c99", "-O2"],
        "elf_expected": "EM_X86_64",
        "readelf_pattern": r"Advanced Micro Devices X86-64",
        "runner": [],
    },
]

CERTC_TARGETS: tuple[str, ...] = ("x86_64-linux", "aarch64-linux", "riscv64-linux")

CERTC_HARNESS_SCOPE = (
    "Standalone single-TU certification harness (c/anssi_x509_certc_harness.c) "
    "distinct from the 20k-LOC multi-TU ANSSI x509-parser production library"
)


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cmd(cmd: list[str], cwd: pathlib.Path | None = None, timeout: int = 360) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd is not None else None,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )


def find_sibling_c_dir(
    case_dir: pathlib.Path,
    explicit: pathlib.Path | None,
    sibling_name: str,
    sentinel_files: tuple[str, ...],
) -> pathlib.Path:
    candidates: list[pathlib.Path] = []
    if explicit is not None:
        candidates.append(explicit)
    candidates.extend(
        [
            case_dir.parent / sibling_name / "c",
            pathlib.Path("/tmp/work") / sibling_name / "c",
        ]
    )
    for cand in candidates:
        if all((cand / name).is_file() for name in sentinel_files):
            return cand.resolve()
    joined = ", ".join(sentinel_files)
    raise RuntimeError(f"Could not locate {sibling_name}/c containing {joined}")


def inspect_elf(binary: pathlib.Path, pattern: str) -> tuple[bool, str]:
    res = run_cmd(["readelf", "-h", str(binary)], timeout=15)
    machine = "unknown"
    if res.returncode == 0:
        for line in res.stdout.splitlines():
            if "Machine:" in line:
                machine = line.split("Machine:", 1)[1].strip()
                break
    return bool(re.search(pattern, machine)), machine


def parse_kat_digest(stdout: str) -> str:
    for line in stdout.splitlines():
        m = KAT_DIGEST_RE.match(line.strip())
        if m:
            return m.group(1).lower()
    return ""


def run_kat_matrix(
    c_dir: pathlib.Path,
    sibling_dirs: dict[str, pathlib.Path],
) -> tuple[list[dict[str, Any]], bool, str | None]:
    inc_flags: list[str] = [f"-I{c_dir}"]
    src_paths: list[str] = []
    for key, _sib_name, sources in SIBLING_SPECS:
        sdir = sibling_dirs[key]
        inc_flags.append(f"-I{sdir}")
        src_paths.extend(str(sdir / name) for name in sources)
    src_paths.extend(str(c_dir / name) for name in LOCAL_KAT_SOURCES)

    for p in src_paths:
        if not pathlib.Path(p).is_file():
            raise RuntimeError(f"Missing KAT build source: {p}")

    results: list[dict[str, Any]] = []
    digests: set[str] = set()

    with tempfile.TemporaryDirectory(prefix="anssi_x509_compcert_kat_") as td:
        tmp = pathlib.Path(td)
        for entry in BUILD_MATRIX:
            t0 = time.monotonic()
            out_bin = tmp / f"kat_{entry['id']}"
            compile_cmd = [
                "opam",
                "exec",
                "--",
                *entry["cmd"],
                *inc_flags,
                *src_paths,
                "-o",
                str(out_bin),
            ]
            cc_res = run_cmd(compile_cmd, cwd=tmp, timeout=420)
            compiled = cc_res.returncode == 0 and out_bin.is_file()
            elf_ok = False
            elf_machine = "not_compiled"
            run_rc = -1
            digest = ""
            error = ""

            if not compiled:
                error = (cc_res.stderr or cc_res.stdout)[-500:]
            else:
                elf_ok, elf_machine = inspect_elf(out_bin, entry["readelf_pattern"])
                exec_cmd = [*entry["runner"], str(out_bin)]
                ex_res = run_cmd(exec_cmd, cwd=tmp, timeout=360)
                run_rc = ex_res.returncode
                digest = parse_kat_digest(ex_res.stdout)
                if run_rc != 0:
                    error = (ex_res.stderr or ex_res.stdout)[-500:]
                elif digest:
                    digests.add(digest)
                else:
                    error = f"Missing KAT_SUMMARY_DIGEST in stdout: {ex_res.stdout[:200]!r}"

            ok = compiled and elf_ok and run_rc == 0 and bool(digest)
            rec = {
                "id": entry["id"],
                "target": entry["target"],
                "compiler": entry["compiler"],
                "compiled": compiled,
                "elf_expected": entry["elf_expected"],
                "elf_machine": elf_machine,
                "elf_verified": elf_ok,
                "exit_code": run_rc,
                "kat_digest": digest,
                "binary_sha256": sha256_file(out_bin) if compiled else None,
                "passed": ok,
                "error": error or None,
                "elapsed_seconds": round(time.monotonic() - t0, 3),
            }
            results.append(rec)
            print(
                f"[compcert] {entry['id']}: passed={ok} elf={elf_machine} "
                f"rc={run_rc} digest={digest[:16]}... ({rec['elapsed_seconds']}s)"
            )

    all_ok = all(r["passed"] for r in results) and len(digests) == 1
    ref_digest = next(iter(digests)) if len(digests) == 1 else None
    return results, all_ok, ref_digest


def find_bridge_dir(case_dir: pathlib.Path, explicit: pathlib.Path | None) -> pathlib.Path | None:
    if explicit is not None and explicit.is_dir():
        return explicit
    for cand in (
        pathlib.Path("/tmp/work/cil-clight-bridge"),
        case_dir.parent / "cil-clight-bridge",
        case_dir.parent.parent / "Frama-C-Verification" / "cil-clight-bridge",
    ):
        if (cand / "fc_certc" / "fc_certc.py").is_file():
            return cand
    return None


def run_fc_certc_certs(
    c_dir: pathlib.Path,
    bridge_dir: pathlib.Path,
    certs_dir: pathlib.Path,
) -> tuple[list[dict[str, Any]], bool]:
    fc_dir = bridge_dir / "fc_certc"
    tools_dir = fc_dir / "_bin"
    certs_dir.mkdir(parents=True, exist_ok=True)

    if not (tools_dir / "export_cil_sexp.cmxs").is_file() or not (tools_dir / "cil_clight_validator.exe").is_file():
        print("[fc-certc] Building export_cil_sexp.cmxs and cil_clight_validator.exe...")
        b_res = run_cmd(["opam", "exec", "--", "bash", str(fc_dir / "build_tools.sh")], cwd=fc_dir, timeout=180)
        if b_res.returncode != 0:
            raise RuntimeError(f"fc-certc build_tools.sh failed:\n{b_res.stderr or b_res.stdout}")

    harness_c = c_dir / "anssi_x509_certc_harness.c"
    if not harness_c.is_file():
        raise RuntimeError(f"Missing fc-certc harness: {harness_c}")

    cert_results: list[dict[str, Any]] = []
    cert_digests: set[str] = set()

    with tempfile.TemporaryDirectory(prefix="anssi_x509_fc_certc_") as td:
        tmp = pathlib.Path(td)
        for target in CERTC_TARGETS:
            t0 = time.monotonic()
            tag = target.replace("-", "_")
            out_bin = tmp / f"anssi_x509_certc_{tag}"
            cert_json = certs_dir / f"anssi_x509_certc_{tag}.cert.json"
            cert_html = certs_dir / f"anssi_x509_certc_{tag}.cert.html"
            cmd = [
                "opam",
                "exec",
                "--",
                "python3",
                str(fc_dir / "fc_certc.py"),
                str(harness_c),
                "-o",
                str(out_bin),
                "--target",
                target,
                "--cert-eva",
                "--qemu-digest",
                "--slevel",
                "256",
                "--cert",
                str(cert_json),
                "--html",
                str(cert_html),
                "--tools-dir",
                str(tools_dir),
                "--timeout",
                "300",
            ]
            res = run_cmd(cmd, cwd=tmp, timeout=360)
            cert_data: dict[str, Any] = {}
            if cert_json.is_file():
                cert_data = json.loads(cert_json.read_text(encoding="utf-8"))

            status = str(cert_data.get("status", "failed"))
            bridge_status = cert_data.get("bridge_validation", {}).get("status")
            qemu_info = cert_data.get("compcert_compilation", {}).get("qemu_execution", {})
            digest = ""
            if isinstance(qemu_info, dict):
                digest = str(qemu_info.get("digest") or qemu_info.get("stdout") or "").strip()
            if not digest and out_bin.is_file():
                runner_map: dict[str, list[str]] = {
                    "x86_64-linux": [],
                    "aarch64-linux": ["qemu-aarch64", "-L", "/usr/aarch64-linux-gnu"],
                    "riscv64-linux": ["qemu-riscv64", "-L", "/usr/riscv64-linux-gnu"],
                }
                ex = run_cmd([*runner_map[target], str(out_bin)], cwd=tmp, timeout=120)
                if ex.returncode == 0:
                    digest = ex.stdout.strip()
            if digest:
                cert_digests.add(digest)

            bridge_val = cert_data.get("bridge_validation") or {}
            cert_eva_fns = bridge_val.get("certified_eva_functions")
            checked_fns = bridge_val.get("functions_checked")
            cert_eva_results = bridge_val.get("certified_eva_results") or []
            certified_fn_set: set[str] = {
                str(item["function"])
                for item in cert_eva_results
                if isinstance(item, dict) and item.get("status") == "certified" and "function" in item
            }
            outside_fragment_fns: list[str] = [
                str(item["function"])
                for item in cert_eva_results
                if isinstance(item, dict) and item.get("status") != "certified" and "function" in item
            ]
            missing_required_parser_fns: list[str] = [
                fn
                for fn in REQUIRED_CERTIFIED_PARSER_FUNCTIONS
                if fn in outside_fragment_fns or fn not in certified_fn_set
            ]
            cert_eva_ratio = (
                f"{cert_eva_fns}/{checked_fns}"
                if isinstance(cert_eva_fns, int) and isinstance(checked_fns, int)
                else None
            )
            fv_info = cert_data.get("framac_verification") or {}
            ub_gate = fv_info.get("ub_and_spec_gate") or {}
            alarms_valid = ub_gate.get("alarms_valid", fv_info.get("alarms_valid"))
            alarms_total = ub_gate.get("alarms_total", fv_info.get("alarms_total"))
            acsl_total = ub_gate.get("acsl_total")
            acsl_valid = ub_gate.get("acsl_valid")
            acsl_unproved = ub_gate.get("acsl_unproved", 0)
            compcert_info = cert_data.get("compcert_compilation") or {}
            elf_arch_verified = compcert_info.get("elf_arch_verified")
            digest_valid = bool(CERTC_DIGEST_RE.match(digest))
            ok = (
                res.returncode == 0
                and status == "certified"
                and bridge_status == "ok"
                and alarms_total == 0
                and isinstance(acsl_total, int)
                and isinstance(acsl_valid, int)
                and acsl_total >= MIN_CERTC_ACSL_TOTAL
                and acsl_valid == acsl_total
                and acsl_unproved == 0
                and elf_arch_verified is True
                and isinstance(checked_fns, int)
                and checked_fns > 0
                and isinstance(cert_eva_fns, int)
                and cert_eva_fns > 0
                and (cert_eva_fns + len(outside_fragment_fns) == checked_fns)
                and len(missing_required_parser_fns) == 0
                and digest_valid
                and cert_json.is_file()
                and cert_html.is_file()
            )
            rec = {
                "target": target,
                "status": status,
                "exit_code": res.returncode,
                "cert_json": f"reports/certs/{cert_json.name}",
                "cert_html": f"reports/certs/{cert_html.name}",
                "elf_machine": compcert_info.get("elf_machine_expected"),
                "elf_arch_verified": elf_arch_verified,
                "alarms_valid": alarms_valid,
                "alarms_total": alarms_total,
                "acsl_valid": acsl_valid,
                "acsl_total": acsl_total,
                "acsl_unproved": acsl_unproved,
                "bridge_status": bridge_status,
                "certified_eva_functions": cert_eva_fns,
                "functions_checked": checked_fns,
                "certified_eva_ratio": cert_eva_ratio,
                "outside_fragment_functions": outside_fragment_fns,
                "required_parser_functions_certified": len(missing_required_parser_fns) == 0,
                "missing_required_parser_functions": missing_required_parser_fns,
                "harness_scope": CERTC_HARNESS_SCOPE,
                "digest": digest,
                "passed": ok,
                "stderr_tail": (res.stderr or res.stdout)[-400:] if not ok else None,
                "elapsed_seconds": round(time.monotonic() - t0, 3),
            }
            cert_results.append(rec)
            print(
                f"[fc-certc] {target}: status={status} passed={ok} "
                f"bridge={bridge_status} cert_eva={cert_eva_ratio} "
                f"acsl={acsl_valid}/{acsl_total} "
                f"outside_fragment={len(outside_fragment_fns)} "
                f"missing_core={len(missing_required_parser_fns)} "
                f"digest={digest} ({rec['elapsed_seconds']}s)"
            )

    all_ok = all(r["passed"] for r in cert_results) and len(cert_digests) == 1
    return cert_results, all_ok


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="CompCert 3.18 3-arch parity and fc-certc certificate runner.")
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--bridge-dir", type=pathlib.Path, default=None, help="Path to cil-clight-bridge/")
    parser.add_argument("--p384-c-dir", type=pathlib.Path, default=None, help="Path to p384-case-study/c")
    parser.add_argument("--sha3-c-dir", type=pathlib.Path, default=None, help="Path to sha3-kdf-case-study/c")
    parser.add_argument("--certc-only", action="store_true", help="Run only fc-certc harness certification")
    args = parser.parse_args(argv)

    script_dir = pathlib.Path(__file__).resolve().parent
    case_dir = script_dir.parent
    c_dir = case_dir / "c"
    reports_dir = case_dir / "reports"
    reports_dir.mkdir(parents=True, exist_ok=True)
    out_path = args.out or (reports_dir / "compcert_cert_report.json")

    t_start = time.monotonic()

    kat_builds: list[dict[str, Any]] = []
    kat_ok: bool | None = None
    kat_digest: str | None = None
    if not args.certc_only:
        explicit_map: dict[str, pathlib.Path | None] = {
            "p384": args.p384_c_dir,
            "sha3": args.sha3_c_dir,
        }
        sibling_dirs: dict[str, pathlib.Path] = {}
        for key, sib_name, sources in SIBLING_SPECS:
            sibling_dirs[key] = find_sibling_c_dir(case_dir, explicit_map[key], sib_name, sources)
        kat_builds, kat_ok, kat_digest = run_kat_matrix(c_dir, sibling_dirs)

    bridge_dir = find_bridge_dir(case_dir, args.bridge_dir)
    if bridge_dir is None:
        raise SystemExit("ERROR: cil-clight-bridge directory not found; cannot run fc-certc certification.")

    certc_runs, certc_ok = run_fc_certc_certs(c_dir, bridge_dir, reports_dir / "certs")
    overall_ok = certc_ok if args.certc_only else (bool(kat_ok) and certc_ok)

    report = {
        "status": "passed" if overall_ok else "failed",
        "kat_matrix_total": len(kat_builds),
        "kat_matrix_passed": sum(1 for r in kat_builds if r["passed"]),
        "kat_digest_parity": kat_ok,
        "kat_reference_digest": kat_digest,
        "kat_builds": kat_builds,
        "fc_certc_total": len(certc_runs),
        "fc_certc_passed": sum(1 for r in certc_runs if r["passed"]),
        "fc_certc_parity": certc_ok,
        "fc_certc_harness_scope": CERTC_HARNESS_SCOPE,
        "fc_certc_runs": certc_runs,
        "elapsed_seconds": round(time.monotonic() - t_start, 3),
    }
    out_path.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(
        f"[compcert-cert] Summary: KAT={report['kat_matrix_passed']}/{report['kat_matrix_total']} "
        f"(digest={kat_digest}), fc-certc={report['fc_certc_passed']}/{report['fc_certc_total']}, "
        f"status={report['status']}."
    )
    return 0 if overall_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
