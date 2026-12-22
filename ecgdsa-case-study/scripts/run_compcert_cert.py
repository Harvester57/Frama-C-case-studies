#!/usr/bin/env python3
"""CompCert 3.18 3-architecture certification & fc-certc bridge runner for ecgdsa-case-study.

Runs strictly offline inside framac-certc:local (--network=none) for dual-curve
BSI TR-03111 v2.10 ECGDSA (RFC 5639 brainpoolP256r1 + brainpoolP384r1):
  1. Compiles c/bp256_{field,scalar,curve,ecgdsa,kat_harness}.c and
     c/bp384_{field,scalar,curve,ecgdsa,kat_harness}.c across 7 compiler/architecture builds
     per curve (14 builds total):
     - x86_64-linux:  ccomp -fstruct-passing -O2, gcc -std=c99 -O2, clang -std=c99 -O2
     - aarch64-linux: ccomp-aarch64 -fstruct-passing -O2, aarch64-linux-gnu-gcc -std=c99 -O2 (QEMU)
     - riscv64-linux: ccomp-riscv64 -fstruct-passing -O2, riscv64-linux-gnu-gcc -std=c99 -O2 (QEMU)
     Verifies ELF e_machine headers, exit code 0, and 7/7 bit-exact KAT digest parity per curve.
  2. Builds cil-clight-bridge/fc_certc tools (if needed) and certifies c/bp256_certc_harness.c
     and c/bp384_certc_harness.c across x86_64-linux, aarch64-linux, and riscv64-linux
     (6 Assurance Certificates total), writing JSON and HTML certificates to reports/certs/.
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

KAT_SOURCES: tuple[str, ...] = (
    "bp256_field.c",
    "bp256_scalar.c",
    "bp256_curve.c",
    "bp256_ecgdsa.c",
    "bp256_kat_harness.c",
)

BP384_KAT_SOURCES: tuple[str, ...] = (
    "bp384_field.c",
    "bp384_scalar.c",
    "bp384_curve.c",
    "bp384_ecgdsa.c",
    "bp384_kat_harness.c",
)

CURVE_SPECS: tuple[dict[str, Any], ...] = (
    {
        "curve": "brainpoolP256r1",
        "prefix": "bp256",
        "kat_sources": KAT_SOURCES,
        "certc_harness": "bp256_certc_harness.c",
    },
    {
        "curve": "brainpoolP384r1",
        "prefix": "bp384",
        "kat_sources": BP384_KAT_SOURCES,
        "certc_harness": "bp384_certc_harness.c",
    },
)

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
        "id": "x86_64_gcc",
        "target": "x86_64-linux",
        "compiler": "gcc",
        "cmd": ["gcc", "-std=c99", "-O2"],
        "elf_expected": "EM_X86_64",
        "readelf_pattern": r"Advanced Micro Devices X86-64",
        "runner": [],
    },
    {
        "id": "x86_64_clang",
        "target": "x86_64-linux",
        "compiler": "clang",
        "cmd": ["clang", "-std=c99", "-O2"],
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
        "id": "aarch64_gcc",
        "target": "aarch64-linux",
        "compiler": "aarch64-linux-gnu-gcc",
        "cmd": ["aarch64-linux-gnu-gcc", "-std=c99", "-O2"],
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
        "id": "riscv64_gcc",
        "target": "riscv64-linux",
        "compiler": "riscv64-linux-gnu-gcc",
        "cmd": ["riscv64-linux-gnu-gcc", "-std=c99", "-O2"],
        "elf_expected": "EM_RISCV",
        "readelf_pattern": r"RISC-V",
        "runner": ["qemu-riscv64", "-L", "/usr/riscv64-linux-gnu"],
    },
]

CERTC_TARGETS: tuple[str, ...] = ("x86_64-linux", "aarch64-linux", "riscv64-linux")


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cmd(cmd: list[str], cwd: pathlib.Path | None = None, timeout: int = 180) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd is not None else None,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )


def inspect_elf(binary: pathlib.Path, pattern: str) -> tuple[bool, str]:
    res = run_cmd(["readelf", "-h", str(binary)], timeout=15)
    machine = "unknown"
    if res.returncode == 0:
        for line in res.stdout.splitlines():
            if "Machine:" in line:
                machine = line.split("Machine:", 1)[1].strip()
                break
    return bool(re.search(pattern, machine)), machine


def run_kat_matrix(
    c_dir: pathlib.Path,
    curve: str = "brainpoolP256r1",
    prefix: str = "bp256",
    kat_sources: tuple[str, ...] = KAT_SOURCES,
) -> tuple[list[dict[str, Any]], bool, str | None]:
    src_paths = [str(c_dir / name) for name in kat_sources]
    for p in src_paths:
        if not pathlib.Path(p).is_file():
            raise RuntimeError(f"Missing KAT build source: {p}")

    results: list[dict[str, Any]] = []
    digests: set[str] = set()

    with tempfile.TemporaryDirectory(prefix=f"{prefix}_compcert_kat_") as td:
        tmp = pathlib.Path(td)
        for entry in BUILD_MATRIX:
            t0 = time.monotonic()
            build_id = f"{prefix}_{entry['id']}"
            out_bin = tmp / f"kat_{build_id}"
            compile_cmd = ["opam", "exec", "--", *entry["cmd"], *src_paths, "-o", str(out_bin)]
            cc_res = run_cmd(compile_cmd, cwd=tmp, timeout=240)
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
                ex_res = run_cmd(exec_cmd, cwd=tmp, timeout=180)
                run_rc = ex_res.returncode
                digest = ex_res.stdout.strip()
                if run_rc != 0:
                    error = (ex_res.stderr or ex_res.stdout)[-500:]
                elif digest:
                    digests.add(digest)

            ok = compiled and elf_ok and run_rc == 0 and bool(digest)
            rec = {
                "id": build_id,
                "curve": curve,
                "prefix": prefix,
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
                f"[compcert:{prefix}] {build_id}: passed={ok} elf={elf_machine} "
                f"rc={run_rc} digest={digest} ({rec['elapsed_seconds']}s)"
            )

    all_ok = all(r["passed"] for r in results) and len(digests) == 1
    ref_digest = next(iter(digests)) if len(digests) == 1 else None
    return results, all_ok, ref_digest


def find_bridge_dir(case_dir: pathlib.Path, explicit: pathlib.Path | None) -> pathlib.Path | None:
    if explicit is not None and explicit.is_dir():
        return explicit
    for cand in (pathlib.Path("/tmp/work/cil-clight-bridge"), case_dir.parent / "cil-clight-bridge"):
        if (cand / "fc_certc" / "fc_certc.py").is_file():
            return cand
    return None


def ensure_fc_certc_tools(bridge_dir: pathlib.Path) -> pathlib.Path:
    fc_dir = bridge_dir / "fc_certc"
    tools_dir = fc_dir / "_bin"
    if not (tools_dir / "export_cil_sexp.cmxs").is_file() or not (tools_dir / "cil_clight_validator.exe").is_file():
        print("[fc-certc] Building export_cil_sexp.cmxs and cil_clight_validator.exe...")
        b_res = run_cmd(["opam", "exec", "--", "bash", str(fc_dir / "build_tools.sh")], cwd=fc_dir, timeout=180)
        if b_res.returncode != 0:
            raise RuntimeError(f"fc-certc build_tools.sh failed:\n{b_res.stderr or b_res.stdout}")
    return tools_dir


def run_fc_certc_certs(
    c_dir: pathlib.Path,
    bridge_dir: pathlib.Path,
    certs_dir: pathlib.Path,
    curve: str = "brainpoolP256r1",
    prefix: str = "bp256",
    harness_name: str = "bp256_certc_harness.c",
) -> tuple[list[dict[str, Any]], bool, str | None]:
    fc_dir = bridge_dir / "fc_certc"
    certs_dir.mkdir(parents=True, exist_ok=True)
    tools_dir = ensure_fc_certc_tools(bridge_dir)

    harness_c = c_dir / harness_name
    if not harness_c.is_file():
        raise RuntimeError(f"Missing fc-certc harness: {harness_c}")

    cert_results: list[dict[str, Any]] = []
    cert_digests: set[str] = set()

    with tempfile.TemporaryDirectory(prefix=f"{prefix}_fc_certc_") as td:
        tmp = pathlib.Path(td)
        for target in CERTC_TARGETS:
            t0 = time.monotonic()
            tag = target.replace("-", "_")
            out_bin = tmp / f"{prefix}_certc_{tag}"
            cert_json = certs_dir / f"{prefix}_certc_{tag}.cert.json"
            cert_html = certs_dir / f"{prefix}_certc_{tag}.cert.html"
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
            fc_verif = cert_data.get("framac_verification", {})
            ub_gate = fc_verif.get("ub_and_spec_gate", {}) if isinstance(fc_verif, dict) else {}
            alarms_valid = (
                ub_gate.get("alarms_valid")
                if isinstance(ub_gate, dict) and "alarms_valid" in ub_gate
                else fc_verif.get("alarms_valid")
                if isinstance(fc_verif, dict)
                else None
            )
            alarms_total = (
                ub_gate.get("alarms_total")
                if isinstance(ub_gate, dict) and "alarms_total" in ub_gate
                else fc_verif.get("alarms_total")
                if isinstance(fc_verif, dict)
                else None
            )
            alarms_unproved = ub_gate.get("alarms_unproved") if isinstance(ub_gate, dict) else None
            bridge_val = cert_data.get("bridge_validation", {})
            bridge_status = bridge_val.get("status") if isinstance(bridge_val, dict) else None
            certified_eva_functions = (
                bridge_val.get("certified_eva_functions") if isinstance(bridge_val, dict) else None
            )
            functions_checked = bridge_val.get("functions_checked") if isinstance(bridge_val, dict) else None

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

            alarms_ok = (alarms_total == 0) and (alarms_unproved in (0, None))
            fcts_ok = (
                isinstance(functions_checked, int)
                and functions_checked > 0
                and certified_eva_functions == functions_checked
            )
            ok = (
                res.returncode == 0
                and status == "certified"
                and bridge_status == "ok"
                and alarms_ok
                and fcts_ok
                and bool(digest)
                and cert_json.is_file()
                and cert_html.is_file()
            )
            rec = {
                "curve": curve,
                "prefix": prefix,
                "target": target,
                "status": status,
                "exit_code": res.returncode,
                "cert_json": f"reports/certs/{cert_json.name}",
                "cert_html": f"reports/certs/{cert_html.name}",
                "elf_machine": cert_data.get("compcert_compilation", {}).get("elf_machine_expected"),
                "alarms_valid": alarms_valid,
                "alarms_total": alarms_total,
                "bridge_status": bridge_status,
                "certified_eva_functions": certified_eva_functions,
                "functions_checked": functions_checked,
                "digest": digest,
                "passed": ok,
                "stderr_tail": (res.stderr or res.stdout)[-400:] if not ok else None,
                "elapsed_seconds": round(time.monotonic() - t0, 3),
            }
            cert_results.append(rec)
            print(
                f"[fc-certc:{prefix}] {target}: status={status} passed={ok} "
                f"alarms={alarms_total} bridge={bridge_status} "
                f"fcts={certified_eva_functions}/{functions_checked} "
                f"digest={digest} ({rec['elapsed_seconds']}s)"
            )

    all_ok = all(r["passed"] for r in cert_results) and len(cert_digests) == 1
    ref_digest = next(iter(cert_digests)) if len(cert_digests) == 1 else None
    return cert_results, all_ok, ref_digest


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="CompCert 3.18 3-arch parity and fc-certc certificate runner.")
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--bridge-dir", type=pathlib.Path, default=None, help="Path to cil-clight-bridge/")
    args = parser.parse_args(argv)

    script_dir = pathlib.Path(__file__).resolve().parent
    case_dir = script_dir.parent
    c_dir = case_dir / "c"
    reports_dir = case_dir / "reports"
    reports_dir.mkdir(parents=True, exist_ok=True)
    out_path = args.out or (reports_dir / "compcert_cert_report.json")

    bridge_dir = find_bridge_dir(case_dir, args.bridge_dir)
    if bridge_dir is None:
        raise SystemExit("ERROR: cil-clight-bridge directory not found; cannot run fc-certc certification.")

    t_start = time.monotonic()
    all_kat_builds: list[dict[str, Any]] = []
    all_certc_runs: list[dict[str, Any]] = []
    curves_report: dict[str, dict[str, Any]] = {}
    all_kat_ok = True
    all_certc_ok = True

    for spec in CURVE_SPECS:
        curve = str(spec["curve"])
        prefix = str(spec["prefix"])
        kat_sources: tuple[str, ...] = spec["kat_sources"]
        certc_harness = str(spec["certc_harness"])

        kat_builds, kat_ok, kat_digest = run_kat_matrix(
            c_dir,
            curve=curve,
            prefix=prefix,
            kat_sources=kat_sources,
        )
        certc_runs, certc_ok, cert_digest = run_fc_certc_certs(
            c_dir,
            bridge_dir,
            reports_dir / "certs",
            curve=curve,
            prefix=prefix,
            harness_name=certc_harness,
        )
        all_kat_builds.extend(kat_builds)
        all_certc_runs.extend(certc_runs)
        all_kat_ok = all_kat_ok and kat_ok
        all_certc_ok = all_certc_ok and certc_ok

        curves_report[curve] = {
            "curve": curve,
            "prefix": prefix,
            "kat_matrix_total": len(kat_builds),
            "kat_matrix_passed": sum(1 for r in kat_builds if r["passed"]),
            "kat_digest_parity": kat_ok,
            "kat_digest": kat_digest,
            "builds": kat_builds,
            "fc_certc_total": len(certc_runs),
            "fc_certc_passed": sum(1 for r in certc_runs if r["passed"]),
            "fc_certc_parity": certc_ok,
            "cert_digest": cert_digest,
            "certs": certc_runs,
        }

    overall_ok = all_kat_ok and all_certc_ok
    bp256_kat_digest = curves_report["brainpoolP256r1"]["kat_digest"]

    report = {
        "status": "passed" if overall_ok else "failed",
        "total_builds": len(all_kat_builds),
        "passed_builds": sum(1 for r in all_kat_builds if r["passed"]),
        "total_certs": len(all_certc_runs),
        "passed_certs": sum(1 for r in all_certc_runs if r["passed"]),
        "kat_matrix_total": len(all_kat_builds),
        "kat_matrix_passed": sum(1 for r in all_kat_builds if r["passed"]),
        "kat_digest_parity": all_kat_ok,
        "kat_reference_digest": bp256_kat_digest,
        "kat_reference_digests": {name: c["kat_digest"] for name, c in curves_report.items()},
        "kat_builds": all_kat_builds,
        "fc_certc_total": len(all_certc_runs),
        "fc_certc_passed": sum(1 for r in all_certc_runs if r["passed"]),
        "fc_certc_parity": all_certc_ok,
        "fc_certc_runs": all_certc_runs,
        "curves": curves_report,
        "elapsed_seconds": round(time.monotonic() - t_start, 3),
    }
    out_path.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(
        f"[compcert-cert] Summary: KAT={report['kat_matrix_passed']}/{report['kat_matrix_total']} "
        f"(bp256={curves_report['brainpoolP256r1']['kat_digest']}, "
        f"bp384={curves_report['brainpoolP384r1']['kat_digest']}), "
        f"fc-certc={report['fc_certc_passed']}/{report['fc_certc_total']} "
        f"(bp256={curves_report['brainpoolP256r1']['cert_digest']}, "
        f"bp384={curves_report['brainpoolP384r1']['cert_digest']}), "
        f"status={report['status']}."
    )
    return 0 if overall_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
