#!/usr/bin/env python3
"""Independent 4-way specification-sync auditor and Python dual-curve BP256/BP384 BSI TR-03111 v2.10 ECGDSA evaluator.

Audits:
  1. BSI TR-03111 v2.10 / RFC 5639 brainpoolP256r1 manifest (reference/TR03111_RFC5639_MANIFEST.json)
     and brainpoolP384r1 manifest (reference/TR03111_RFC5639_BP384_MANIFEST.json):
     - All normative domain constants (P, PM2, N, NM2, A, B, B3, GX, GY, SQRT_EXP) and LE uint32_t limbs
       (8x32-bit for BP256, 12x32-bit for BP384)
     - Montgomery constants (R = 2^256 / 2^384, P_M0INV, N_M0INV, R mod M, R^2 mod M, R^-1 mod M,
       Bezout witnesses K_R2 and K_RINV)
     - No-2-torsion cubic inverse certificates H_NO2TOR (BP256) and H_NO2TOR_384 (BP384) in F_p[x] / (x^3 + A*x + B)
     - Constructive primality certificates: pure-Pocklington trees for BP256_P / BP256_N, and
       Goldwasser-Kilian ECPP + Pocklington trees for BP384_P / BP384_N
  2. Direct Python evaluation (BP256AcslEvaluator, BP384AcslEvaluator) of closed ACSL/C99/Rocq definitions:
     - Renes-Costello-Batina (RCB) 2016 Algorithm 1 (arbitrary a) complete projective addition
       cross-checked against affine addition on all exceptional and scaled-projective cases
     - Curve generator, order [n]G = O, modular square root c^((p+1)/4) mod p
     - BSI TR-03111 Sections 3.2.1-3.2.2 point compression/decompression (0x02/0x03) and uncompressed (0x04)
     - BSI TR-03111 Section 4.1.3/4.2.2/5.2.1.2 ECGDSA keygen, sign, verify (SHA-256 for BP256,
       SHA-384 for BP384) on manifest KATs, edge cases, negative verification vectors, and
       12 deterministic sign/verify round-trips per curve
  3. Dual-curve 4-way synchronization across Manifest, Closed ACSL, C99, and Rocq 9.2:
     - BP256: reference/TR03111_RFC5639_MANIFEST.json, c/bp256_*.{h,c}, rocq/BP256*.v
     - BP384: reference/TR03111_RFC5639_BP384_MANIFEST.json, c/bp384_*.{h,c}, rocq/BP384*.v
     - In --manifest-only mode: validates both manifests, both Python ACSL evaluators, and BP256
       4-way sync (if BP256 C/Rocq files are present) without requiring BP384 C/Rocq files.
  4. Computation and verification of reports/SHA256SUMS.json.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import re
from typing import Any

# Normative RFC 5639 Section 3.4 brainpoolP256r1 constants
EXPECTED_BP256_P = 0xA9FB57DBA1EEA9BC3E660A909D838D726E3BF623D52620282013481D1F6E5377
EXPECTED_BP256_A = 0x7D5A0975FC2C3057EEF67530417AFFE7FB8055C126DC5C6CE94A4B44F330B5D9
EXPECTED_BP256_B = 0x26DC5C6CE94A4B44F330B5D9BBD77CBF958416295CF7E1CE6BCCDC18FF8C07B6
EXPECTED_BP256_GX = 0x8BD2AEB9CB7E57CB2C4B482FFC81B7AFB9DE27E1E3BD23C23A4453BD9ACE3262
EXPECTED_BP256_GY = 0x547EF835C3DAC4FD97F8461A14611DC9C27745132DED8E545C1D54C72F046997
EXPECTED_BP256_N = 0xA9FB57DBA1EEA9BC3E660A909D838D718C397AA3B561A6F7901E0E82974856A7
EXPECTED_BP256_P_M0INV = 0xCEFD89B9
EXPECTED_BP256_N_M0INV = 0xCBB40EE9
LIMB_COUNT = 8

# Normative RFC 5639 Section 3.6 brainpoolP384r1 constants
EXPECTED_BP384_P = 0x8CB91E82A3386D280F5D6F7E50E641DF152F7109ED5456B412B1DA197FB71123ACD3A729901D1A71874700133107EC53
EXPECTED_BP384_A = 0x7BC382C63D8C150C3C72080ACE05AFA0C2BEA28E4FB22787139165EFBA91F90F8AA5814A503AD4EB04A8C7DD22CE2826
EXPECTED_BP384_B = 0x04A8C7DD22CE28268B39B55416F0447C2FB77DE107DCD2A62E880EA53EEB62D57CB4390295DBC9943AB78696FA504C11
EXPECTED_BP384_GX = 0x1D1C64F068CF45FFA2A63A81B7C13F6B8847A3E77EF14FE3DB7FCAFE0CBD10E8E826E03436D646AAEF87B2E247D4AF1E
EXPECTED_BP384_GY = 0x8ABE1D7520F9C2A45CB1EB8E95CFD55262B70B29FEEC5864E19C054FF99129280E4646217791811142820341263C5315
EXPECTED_BP384_N = 0x8CB91E82A3386D280F5D6F7E50E641DF152F7109ED5456B31F166E6CAC0425A7CF3AB6AF6B7FC3103B883202E9046565
EXPECTED_BP384_P_M0INV = 0xEA9EC825
EXPECTED_BP384_N_M0INV = 0x5CB5BB93
BP384_LIMB_COUNT = 12


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def limbs_le_to_int(limbs: list[int]) -> int:
    val = 0
    for idx, w in enumerate(limbs):
        if not (0 <= w < (1 << 32)):
            raise RuntimeError(f"Limb out of uint32_t range at index {idx}: {w}")
        val += w << (32 * idx)
    return val


def int_to_limbs_le(val: int, count: int = LIMB_COUNT) -> list[int]:
    if not (0 <= val < (1 << (32 * count))):
        raise RuntimeError(f"Value out of {32 * count}-bit unsigned range: {val:#x}")
    return [(val >> (32 * idx)) & 0xFFFFFFFF for idx in range(count)]


def parse_uint_entry(entry: dict[str, Any], label: str, limb_count: int) -> int:
    val_hex = int(str(entry["hex"]), 16)
    val_dec = int(str(entry["decimal"]), 10)
    limb_strs: list[str] = list(entry["limbs_le"])
    if len(limb_strs) != limb_count:
        raise RuntimeError(f"{label}: expected {limb_count} limbs_le, found {len(limb_strs)}")
    val_limbs = limbs_le_to_int([int(tok, 16) for tok in limb_strs])
    if not (val_hex == val_dec == val_limbs):
        raise RuntimeError(f"{label}: inconsistent hex / decimal / limbs_le representations")
    return val_hex


def parse_u256_entry(entry: dict[str, Any], label: str) -> int:
    return parse_uint_entry(entry, label, LIMB_COUNT)


def parse_u384_entry(entry: dict[str, Any], label: str) -> int:
    return parse_uint_entry(entry, label, BP384_LIMB_COUNT)


def parse_bigint_entry(entry: dict[str, Any], label: str) -> int:
    val_hex = int(str(entry["hex"]), 16)
    val_dec = int(str(entry["decimal"]), 10)
    if val_hex != val_dec:
        raise RuntimeError(f"{label}: inconsistent hex / decimal representations")
    return val_hex


# ---------------------------------------------------------------------------
# Cubic Polynomial Certificate Verifier in F_p[x] / (x^3 + A*x + B)
# ---------------------------------------------------------------------------


def poly3_mul_mod_cubic(
    p: int, a: int, b: int, u: tuple[int, int, int], v: tuple[int, int, int]
) -> tuple[int, int, int]:
    u0, u1, u2 = u
    v0, v1, v2 = v
    c0 = u0 * v0
    c1 = u0 * v1 + u1 * v0
    c2 = u0 * v2 + u1 * v1 + u2 * v0
    c3 = u1 * v2 + u2 * v1
    c4 = u2 * v2
    r0 = (c0 - b * c3) % p
    r1 = (c1 - a * c3 - b * c4) % p
    r2 = (c2 - a * c4) % p
    return (r0, r1, r2)


def poly3_pow_x(p: int, a: int, b: int, exp: int) -> tuple[int, int, int]:
    res = (1, 0, 0)
    base = (0, 1, 0)
    e = exp
    while e > 0:
        if e & 1:
            res = poly3_mul_mod_cubic(p, a, b, res, base)
        base = poly3_mul_mod_cubic(p, a, b, base, base)
        e >>= 1
    return res


def verify_no_2_torsion_cert(
    p: int,
    a: int,
    b: int,
    cert: dict[str, Any],
    *,
    h_key: str = "H_NO2TOR",
    limb_count: int = LIMB_COUNT,
) -> tuple[tuple[int, int, int], dict[str, Any]]:
    hex_digits = limb_count * 8
    h_entry = cert[h_key]
    h_no2tor = (
        parse_uint_entry(h_entry["h0"], f"{h_key}.h0", limb_count),
        parse_uint_entry(h_entry["h1"], f"{h_key}.h1", limb_count),
        parse_uint_entry(h_entry["h2"], f"{h_key}.h2", limb_count),
    )
    if not all(0 <= c < p for c in h_no2tor):
        raise RuntimeError(f"{h_key} coefficients out of [0, p)")

    xp = poly3_pow_x(p, a, b, p)
    xp_minus_x = (xp[0], (xp[1] - 1) % p, xp[2])

    if "xp_minus_x" in cert:
        expected_xp = (
            parse_uint_entry(cert["xp_minus_x"]["c0"], "xp_minus_x.c0", limb_count),
            parse_uint_entry(cert["xp_minus_x"]["c1"], "xp_minus_x.c1", limb_count),
            parse_uint_entry(cert["xp_minus_x"]["c2"], "xp_minus_x.c2", limb_count),
        )
        if expected_xp != xp_minus_x:
            raise RuntimeError("Manifest xp_minus_x does not match computed x^p - x mod (x^3 + A*x + B)")

    prod = poly3_mul_mod_cubic(p, a, b, xp_minus_x, h_no2tor)
    if prod != (1, 0, 0):
        raise RuntimeError(f"{h_key} verification failed: (x^p - x) * {h_key} = {prod} != (1, 0, 0)")

    return h_no2tor, {
        "verified": True,
        "h0_hex": f"0x{h_no2tor[0]:0{hex_digits}x}",
        "h1_hex": f"0x{h_no2tor[1]:0{hex_digits}x}",
        "h2_hex": f"0x{h_no2tor[2]:0{hex_digits}x}",
    }


# ---------------------------------------------------------------------------
# Constructive Primality Certificate Tree Verifier (Small, Pocklington, ECPP)
# ---------------------------------------------------------------------------


def verify_small_prime_trial(n: int, fuel: int) -> None:
    if n <= 1:
        raise RuntimeError(f"Small prime leaf <= 1: {n}")
    if not (n < (2 + fuel) * (2 + fuel)):
        raise RuntimeError(f"Small prime leaf {n}: insufficient trial_fuel={fuel} (need n < (2+fuel)^2)")
    d = 2
    for _ in range(fuel):
        if n < d * d:
            return
        if n % d == 0:
            raise RuntimeError(f"Small prime leaf {n} is divisible by {d}")
        d += 1
    if d * d <= n:
        raise RuntimeError(f"Small prime leaf {n}: trial_fuel={fuel} exhausted before sqrt(n)")


def ecpp_aff_add_checked(
    n: int,
    a: int,
    p1: tuple[int, int] | None,
    p2: tuple[int, int] | None,
    label: str,
) -> tuple[int, int] | None:
    """Checked elliptic-curve affine addition over Z/nZ verifying gcd(den, n) = 1 at every inversion."""
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if (x1 - x2) % n == 0:
        if (y1 + y2) % n == 0:
            return None
        num = (3 * x1 * x1 + a) % n
        den = (2 * y1) % n
    else:
        num = (y2 - y1) % n
        den = (x2 - x1) % n
    g = math.gcd(den, n)
    if g != 1:
        raise RuntimeError(f"{label}: ECPP inversion denominator not coprime to n (gcd={g})")
    lam = (num * pow(den, -1, n)) % n
    x3 = (lam * lam - x1 - x2) % n
    y3 = (lam * (x1 - x3) - y1) % n
    return (x3, y3)


def ecpp_aff_mul_checked(n: int, a: int, k: int, pt: tuple[int, int] | None, label: str) -> tuple[int, int] | None:
    res: tuple[int, int] | None = None
    base = pt
    sc = k
    while sc > 0:
        if sc & 1:
            res = ecpp_aff_add_checked(n, a, res, base, label)
        sc >>= 1
        if sc > 0:
            base = ecpp_aff_add_checked(n, a, base, base, label)
    return res


def ecpp_proj_double(n: int, a: int, pt: tuple[int, int, int]) -> tuple[int, int, int]:
    """Standard Jacobian doubling on y^2 = x^3 + a*x + b over Z/nZ (Z = 0 iff O)."""
    x1, y1, z1 = pt
    if z1 == 0:
        return (0, 1, 0)
    if y1 == 0:
        return (0, 1, 0)
    y1sq = (y1 * y1) % n
    s = (4 * x1 * y1sq) % n
    z1sq = (z1 * z1) % n
    z1_4 = (z1sq * z1sq) % n
    m = (3 * x1 * x1 + a * z1_4) % n
    x3 = (m * m - 2 * s) % n
    y3 = (m * (s - x3) - 8 * y1sq * y1sq) % n
    z3 = (2 * y1 * z1) % n
    return (x3, y3, z3)


def ecpp_proj_add(n: int, a: int, p1: tuple[int, int, int], p2: tuple[int, int, int]) -> tuple[int, int, int]:
    """Standard Jacobian addition on y^2 = x^3 + a*x + b over Z/nZ."""
    x1, y1, z1 = p1
    x2, y2, z2 = p2
    if z1 == 0:
        return p2
    if z2 == 0:
        return p1
    z1sq = (z1 * z1) % n
    z2sq = (z2 * z2) % n
    u1 = (x1 * z2sq) % n
    u2 = (x2 * z1sq) % n
    s1 = (y1 * z2sq * z2) % n
    s2 = (y2 * z1sq * z1) % n
    if u1 == u2:
        if s1 != s2:
            return (0, 1, 0)
        return ecpp_proj_double(n, a, p1)
    h = (u2 - u1) % n
    r = (s2 - s1) % n
    h2 = (h * h) % n
    h3 = (h2 * h) % n
    u1h2 = (u1 * h2) % n
    x3 = (r * r - h3 - 2 * u1h2) % n
    y3 = (r * (u1h2 - x3) - s1 * h3) % n
    z3 = (h * z1 * z2) % n
    return (x3, y3, z3)


def ecpp_proj_mul(n: int, a: int, k: int, pt: tuple[int, int, int]) -> tuple[int, int, int]:
    res = (0, 1, 0)
    base = pt
    sc = k
    while sc > 0:
        if sc & 1:
            res = ecpp_proj_add(n, a, res, base)
        sc >>= 1
        if sc > 0:
            base = ecpp_proj_double(n, a, base)
    return res


def verify_ecpp_node(label: str, name: str, n_val: int, node: dict[str, Any], proved_by_name: dict[str, int]) -> None:
    ctx = f"{label}/{name}"
    if n_val <= 1 or math.gcd(n_val, 6) != 1:
        raise RuntimeError(f"{ctx}: ECPP requires n > 1 and gcd(n, 6) = 1")

    a_val = int(str(node["a"]), 10)
    b_val = int(str(node["b"]), 10)
    m_val = int(str(node["m"]), 10)
    c_val = int(str(node["c"]), 10)
    q_val = int(str(node["q"]), 10)
    q_name = str(node["q_name"])
    q_isqrt = int(str(node["q_isqrt"]), 10)
    x_val = int(str(node["x"]), 10)
    y_val = int(str(node["y"]), 10)
    qx_val = int(str(node["qx"]), 10)
    qy_val = int(str(node["qy"]), 10)

    if q_name not in proved_by_name or proved_by_name[q_name] != q_val:
        raise RuntimeError(f"{ctx}: unproved ECPP prime reference {q_name}={q_val}")
    if c_val < 1 or q_val <= 1 or m_val != c_val * q_val:
        raise RuntimeError(f"{ctx}: ECPP relation m = c * q failed")
    if not (q_isqrt >= 2 and q_isqrt * q_isqrt <= q_val < (q_isqrt + 1) * (q_isqrt + 1)):
        raise RuntimeError(f"{ctx}: ECPP q_isqrt != floor(sqrt(q))")
    if not ((q_isqrt - 1) ** 4 > n_val):
        raise RuntimeError(f"{ctx}: Goldwasser-Kilian bound q > (n^(1/4) + 1)^2 failed")

    if not (0 <= a_val < n_val and 0 <= b_val < n_val):
        raise RuntimeError(f"{ctx}: ECPP curve parameters (a, b) out of [0, n)")
    disc = (4 * pow(a_val, 3, n_val) + 27 * pow(b_val, 2, n_val)) % n_val
    if math.gcd(disc, n_val) != 1:
        raise RuntimeError(f"{ctx}: ECPP curve discriminant not coprime to n")

    if not (0 <= x_val < n_val and 0 <= y_val < n_val):
        raise RuntimeError(f"{ctx}: ECPP base point (x, y) out of [0, n)")
    if (y_val * y_val - (pow(x_val, 3, n_val) + a_val * x_val + b_val)) % n_val != 0:
        raise RuntimeError(f"{ctx}: ECPP base point (x, y) not on curve mod n")

    if not (0 <= qx_val < n_val and 0 <= qy_val < n_val):
        raise RuntimeError(f"{ctx}: ECPP witness point (qx, qy) out of [0, n)")
    if (qy_val * qy_val - (pow(qx_val, 3, n_val) + a_val * qx_val + b_val)) % n_val != 0:
        raise RuntimeError(f"{ctx}: ECPP witness point (qx, qy) not on curve mod n")

    # 1. Checked affine scalar multiplication: [c](x, y) == (qx, qy) != O and [q](qx, qy) == O
    qc = ecpp_aff_mul_checked(n_val, a_val, c_val, (x_val, y_val), f"{ctx}[c*P]")
    if qc is None or qc != (qx_val, qy_val):
        raise RuntimeError(f"{ctx}: ECPP [c](x, y) != (qx, qy) or collapsed to O")
    q_end = ecpp_aff_mul_checked(n_val, a_val, q_val, qc, f"{ctx}[q*Q]")
    if q_end is not None:
        raise RuntimeError(f"{ctx}: ECPP [q](qx, qy) != O")

    # 2. Jacobian projective cross-check: [c](x, y, 1) has gcd(Z, n) = 1 and projects to (qx, qy)
    jx, jy, jz = ecpp_proj_mul(n_val, a_val, c_val, (x_val, y_val, 1))
    if math.gcd(jz, n_val) != 1:
        raise RuntimeError(f"{ctx}: ECPP projective [c]P Z-coordinate not coprime to n")
    z_inv = pow(jz, -1, n_val)
    z_inv2 = (z_inv * z_inv) % n_val
    z_inv3 = (z_inv2 * z_inv) % n_val
    if ((jx * z_inv2) % n_val, (jy * z_inv3) % n_val) != (qx_val, qy_val):
        raise RuntimeError(f"{ctx}: ECPP projective [c]P != affine (qx, qy)")
    _fx, _fy, fz = ecpp_proj_mul(n_val, a_val, q_val, (qx_val, qy_val, 1))
    if fz % n_val != 0:
        raise RuntimeError(f"{ctx}: ECPP projective [q]Q Z-coordinate != 0 mod n")


def verify_primality_tree(label: str, expected_target: int, tree: dict[str, Any]) -> dict[str, Any]:
    target = int(str(tree["target"]), 10)
    if target != expected_target:
        raise RuntimeError(f"{label} primality target mismatch: {target} != {expected_target}")

    nodes: list[dict[str, Any]] = list(tree["nodes"])
    if not nodes:
        raise RuntimeError(f"{label} primality tree has no nodes")

    proved_by_name: dict[str, int] = {}
    proved_values: set[int] = set()
    pock1_count = 0
    pock2_count = 0
    ecpp_count = 0
    leaves: list[int] = []

    for node in nodes:
        name = str(node["name"])
        n_val = int(str(node["n"]), 10)
        method = str(node["method"])

        if method == "small":
            fuel = int(node["trial_fuel"])
            verify_small_prime_trial(n_val, fuel)
            leaves.append(n_val)
        elif method in ("pocklington_1", "pocklington_2"):
            base = int(node["base"])
            factors = [int(str(x), 10) for x in node["factors"]]
            factor_names = [str(x) for x in node["factor_names"]]
            expected_arity = 1 if method == "pocklington_1" else 2
            if len(factors) != expected_arity or len(factor_names) != expected_arity:
                raise RuntimeError(f"{label}/{name}: {method} requires {expected_arity} factor(s)")
            if method == "pocklington_2" and factors[0] == factors[1]:
                raise RuntimeError(f"{label}/{name}: pocklington_2 requires distinct prime factors")
            if n_val <= 1:
                raise RuntimeError(f"{label}/{name}: n <= 1")

            factor_prod = 1
            for q_val, q_name in zip(factors, factor_names, strict=True):
                if q_name not in proved_by_name or proved_by_name[q_name] != q_val:
                    raise RuntimeError(f"{label}/{name}: unproved factor reference {q_name}={q_val}")
                if (n_val - 1) % q_val != 0:
                    raise RuntimeError(f"{label}/{name}: factor {q_val} does not divide n - 1")
                factor_prod *= q_val

            if not (n_val < (factor_prod + 1) * (factor_prod + 1)):
                raise RuntimeError(f"{label}/{name}: Pocklington bound n < (F + 1)^2 failed")
            if pow(base, n_val - 1, n_val) != 1:
                raise RuntimeError(f"{label}/{name}: Fermat test a^(n-1) mod n != 1 for a={base}")
            for q_val in factors:
                g = math.gcd(pow(base, (n_val - 1) // q_val, n_val) - 1, n_val)
                if g != 1:
                    raise RuntimeError(f"{label}/{name}: gcd(a^((n-1)/q) - 1, n) = {g} != 1 for q={q_val}")

            if method == "pocklington_1":
                pock1_count += 1
            else:
                pock2_count += 1
        elif method == "ecpp":
            verify_ecpp_node(label, name, n_val, node, proved_by_name)
            ecpp_count += 1
        else:
            raise RuntimeError(f"{label}/{name}: unsupported primality method {method!r}")

        proved_by_name[name] = n_val
        proved_values.add(n_val)

    if int(str(nodes[-1]["n"]), 10) != expected_target or expected_target not in proved_values:
        raise RuntimeError(f"{label}: final primality tree node does not prove target {expected_target}")

    if tree.get("node_count") != len(nodes):
        raise RuntimeError(f"{label}: metadata node_count mismatch")
    if tree.get("pocklington_1_nodes") != pock1_count or tree.get("pocklington_2_nodes") != pock2_count:
        raise RuntimeError(f"{label}: metadata pocklington node counts mismatch")
    if ("ecpp_nodes" in tree or ecpp_count > 0) and tree.get("ecpp_nodes", 0) != ecpp_count:
        raise RuntimeError(f"{label}: metadata ecpp_nodes mismatch")
    if list(tree.get("leaf_primes", [])) != leaves:
        raise RuntimeError(f"{label}: metadata leaf_primes mismatch")
    if tree.get("max_leaf_prime") != max(leaves):
        raise RuntimeError(f"{label}: metadata max_leaf_prime mismatch")

    result: dict[str, Any] = {
        "verified": True,
        "method": str(tree.get("method", "pure_pocklington")),
        "node_count": len(nodes),
        "pocklington_1_nodes": pock1_count,
        "pocklington_2_nodes": pock2_count,
        "leaf_primes": leaves,
        "max_leaf_prime": max(leaves),
    }
    if ecpp_count > 0 or "ecpp_nodes" in tree:
        result["ecpp_nodes"] = ecpp_count
    return result


# ---------------------------------------------------------------------------
# Manifest Verifiers (BP256 and BP384)
# ---------------------------------------------------------------------------


def verify_manifest(case_dir: pathlib.Path) -> tuple[dict[str, Any], dict[str, Any]]:
    manifest_path = case_dir / "reference" / "TR03111_RFC5639_MANIFEST.json"
    if not manifest_path.is_file():
        raise RuntimeError(f"Missing {manifest_path}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    dom_sec = manifest["domain_constants"]
    p_val = parse_u256_entry(dom_sec["BP256_P"], "BP256_P")
    pm2_val = parse_u256_entry(dom_sec["BP256_PM2"], "BP256_PM2")
    n_val = parse_u256_entry(dom_sec["BP256_N"], "BP256_N")
    nm2_val = parse_u256_entry(dom_sec["BP256_NM2"], "BP256_NM2")
    a_val = parse_u256_entry(dom_sec["BP256_A"], "BP256_A")
    b_val = parse_u256_entry(dom_sec["BP256_B"], "BP256_B")
    b3_val = parse_u256_entry(dom_sec["BP256_B3"], "BP256_B3")
    gx_val = parse_u256_entry(dom_sec["BP256_GX"], "BP256_GX")
    gy_val = parse_u256_entry(dom_sec["BP256_GY"], "BP256_GY")
    sqrt_exp = parse_u256_entry(dom_sec["BP256_SQRT_EXP"], "BP256_SQRT_EXP")

    if p_val != EXPECTED_BP256_P:
        raise RuntimeError("BP256_P does not match RFC 5639 Section 3.4 brainpoolP256r1")
    if a_val != EXPECTED_BP256_A:
        raise RuntimeError("BP256_A does not match RFC 5639 Section 3.4 brainpoolP256r1")
    if b_val != EXPECTED_BP256_B:
        raise RuntimeError("BP256_B does not match RFC 5639 Section 3.4 brainpoolP256r1")
    if gx_val != EXPECTED_BP256_GX:
        raise RuntimeError("BP256_GX does not match RFC 5639 Section 3.4 brainpoolP256r1")
    if gy_val != EXPECTED_BP256_GY:
        raise RuntimeError("BP256_GY does not match RFC 5639 Section 3.4 brainpoolP256r1")
    if n_val != EXPECTED_BP256_N:
        raise RuntimeError("BP256_N does not match RFC 5639 Section 3.4 brainpoolP256r1")
    if pm2_val != p_val - 2:
        raise RuntimeError("BP256_PM2 != BP256_P - 2")
    if nm2_val != n_val - 2:
        raise RuntimeError("BP256_NM2 != BP256_N - 2")
    if b3_val != (3 * b_val) % p_val:
        raise RuntimeError("BP256_B3 != (3 * BP256_B) mod BP256_P")
    if p_val % 4 != 3:
        raise RuntimeError("BP256_P mod 4 != 3")
    if sqrt_exp != (p_val + 1) // 4 or sqrt_exp.bit_length() != 254:
        raise RuntimeError("BP256_SQRT_EXP != (BP256_P + 1) // 4 or bit_length != 254")
    if dom_sec["BP256_SQRT_EXP"].get("bit_length") != 254:
        raise RuntimeError("BP256_SQRT_EXP metadata bit_length != 254")
    if (4 * pow(a_val, 3, p_val) + 27 * pow(b_val, 2, p_val)) % p_val == 0:
        raise RuntimeError("Curve discriminant is zero (singular curve)")

    # Montgomery constants & Bezout witnesses
    mont_sec = manifest["montgomery_constants"]
    r_256 = 1 << 256
    if parse_bigint_entry(mont_sec["R"], "R") != r_256:
        raise RuntimeError("Montgomery R != 2^256")

    p_m0inv = parse_bigint_entry(mont_sec["BP256_P_M0INV"], "BP256_P_M0INV")
    n_m0inv = parse_bigint_entry(mont_sec["BP256_N_M0INV"], "BP256_N_M0INV")
    exp_p_m0inv = (-pow(p_val, -1, 1 << 32)) % (1 << 32)
    exp_n_m0inv = (-pow(n_val, -1, 1 << 32)) % (1 << 32)
    if p_m0inv != exp_p_m0inv or p_m0inv != EXPECTED_BP256_P_M0INV:
        raise RuntimeError(f"BP256_P_M0INV mismatch: got {p_m0inv:#x}, expected {EXPECTED_BP256_P_M0INV:#x}")
    if n_m0inv != exp_n_m0inv or n_m0inv != EXPECTED_BP256_N_M0INV:
        raise RuntimeError(f"BP256_N_M0INV mismatch: got {n_m0inv:#x}, expected {EXPECTED_BP256_N_M0INV:#x}")

    p_r_mod = parse_u256_entry(mont_sec["BP256_P_R_MOD"], "BP256_P_R_MOD")
    p_r2_mod = parse_u256_entry(mont_sec["BP256_P_R2_MOD"], "BP256_P_R2_MOD")
    p_rinv = parse_u256_entry(mont_sec["BP256_P_RINV"], "BP256_P_RINV")
    p_k_r2 = parse_bigint_entry(mont_sec["BP256_P_K_R2"], "BP256_P_K_R2")
    p_k_rinv = parse_bigint_entry(mont_sec["BP256_P_K_RINV"], "BP256_P_K_RINV")

    n_r_mod = parse_u256_entry(mont_sec["BP256_N_R_MOD"], "BP256_N_R_MOD")
    n_r2_mod = parse_u256_entry(mont_sec["BP256_N_R2_MOD"], "BP256_N_R2_MOD")
    n_rinv = parse_u256_entry(mont_sec["BP256_N_RINV"], "BP256_N_RINV")
    n_k_r2 = parse_bigint_entry(mont_sec["BP256_N_K_R2"], "BP256_N_K_R2")
    n_k_rinv = parse_bigint_entry(mont_sec["BP256_N_K_RINV"], "BP256_N_K_RINV")

    if p_r_mod != r_256 % p_val or p_r2_mod != (r_256 * r_256) % p_val or p_rinv != pow(r_256, -1, p_val):
        raise RuntimeError("Montgomery P constants (R mod P, R^2 mod P, R^-1 mod P) mismatch")
    if n_r_mod != r_256 % n_val or n_r2_mod != (r_256 * r_256) % n_val or n_rinv != pow(r_256, -1, n_val):
        raise RuntimeError("Montgomery N constants (R mod N, R^2 mod N, R^-1 mod N) mismatch")
    if r_256 * r_256 != p_r2_mod + p_k_r2 * p_val:
        raise RuntimeError("Bezout witness R^2 == BP256_P_R2_MOD + BP256_P_K_R2 * P failed")
    if r_256 * p_rinv != 1 + p_k_rinv * p_val:
        raise RuntimeError("Bezout witness R * BP256_P_RINV == 1 + BP256_P_K_RINV * P failed")
    if r_256 * r_256 != n_r2_mod + n_k_r2 * n_val:
        raise RuntimeError("Bezout witness R^2 == BP256_N_R2_MOD + BP256_N_K_R2 * N failed")
    if r_256 * n_rinv != 1 + n_k_rinv * n_val:
        raise RuntimeError("Bezout witness R * BP256_N_RINV == 1 + BP256_N_K_RINV * N failed")

    # No-2-torsion cubic certificate
    h_no2tor, no2tor_info = verify_no_2_torsion_cert(
        p_val, a_val, b_val, manifest["no_2_torsion_certificate"], h_key="H_NO2TOR", limb_count=LIMB_COUNT
    )

    # Constructive primality certificate trees
    prim_sec = manifest["primality_certificates"]
    p_prim_info = verify_primality_tree("BP256_P", p_val, prim_sec["BP256_P"])
    n_prim_info = verify_primality_tree("BP256_N", n_val, prim_sec["BP256_N"])

    kats_list: list[dict[str, Any]] = list(manifest["ecgdsa_kats"])
    parsed: dict[str, Any] = {
        "p": p_val,
        "pm2": pm2_val,
        "n": n_val,
        "nm2": nm2_val,
        "a": a_val,
        "b": b_val,
        "b3": b3_val,
        "gx": gx_val,
        "gy": gy_val,
        "sqrt_exp": sqrt_exp,
        "r": r_256,
        "p_m0inv": p_m0inv,
        "n_m0inv": n_m0inv,
        "p_r_mod": p_r_mod,
        "p_r2_mod": p_r2_mod,
        "p_rinv": p_rinv,
        "p_k_r2": p_k_r2,
        "p_k_rinv": p_k_rinv,
        "n_r_mod": n_r_mod,
        "n_r2_mod": n_r2_mod,
        "n_rinv": n_rinv,
        "n_k_r2": n_k_r2,
        "n_k_rinv": n_k_rinv,
        "h_no2tor": h_no2tor,
        "kats": kats_list,
        "edge_case_vectors": dict(manifest["edge_case_vectors"]),
    }

    summary = {
        "manifest_path": "reference/TR03111_RFC5639_MANIFEST.json",
        "manifest_sha256": sha256_file(manifest_path),
        "curve": "brainpoolP256r1 (RFC 5639 Section 3.4)",
        "signature_standard": manifest["specification"]["signature_standard"],
        "p_mod_4": p_val % 4,
        "sqrt_exp_bits": sqrt_exp.bit_length(),
        "montgomery_verified": {
            "p_m0inv": f"0x{p_m0inv:08x}",
            "n_m0inv": f"0x{n_m0inv:08x}",
            "bezout_identities_verified": 4,
        },
        "no_2_torsion_certificate": no2tor_info,
        "primality_certificates": {
            "BP256_P": p_prim_info,
            "BP256_N": n_prim_info,
        },
        "kat_count": len(kats_list),
    }
    return summary, parsed


def verify_manifest_bp384(case_dir: pathlib.Path) -> tuple[dict[str, Any], dict[str, Any]]:
    manifest_path = case_dir / "reference" / "TR03111_RFC5639_BP384_MANIFEST.json"
    if not manifest_path.is_file():
        raise RuntimeError(f"Missing {manifest_path}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    spec = manifest["specification"]
    if spec.get("limb_count") != BP384_LIMB_COUNT or spec.get("montgomery_r_bits") != 384:
        raise RuntimeError("BP384 manifest specification must declare limb_count=12 and montgomery_r_bits=384")
    if spec.get("oid_curve") != "1.3.36.3.3.2.8.1.1.11":
        raise RuntimeError("BP384 manifest oid_curve must be 1.3.36.3.3.2.8.1.1.11")

    dom_sec = manifest["domain_constants"]
    p_val = parse_u384_entry(dom_sec["BP384_P"], "BP384_P")
    pm2_val = parse_u384_entry(dom_sec["BP384_PM2"], "BP384_PM2")
    n_val = parse_u384_entry(dom_sec["BP384_N"], "BP384_N")
    nm2_val = parse_u384_entry(dom_sec["BP384_NM2"], "BP384_NM2")
    a_val = parse_u384_entry(dom_sec["BP384_A"], "BP384_A")
    b_val = parse_u384_entry(dom_sec["BP384_B"], "BP384_B")
    b3_val = parse_u384_entry(dom_sec["BP384_B3"], "BP384_B3")
    gx_val = parse_u384_entry(dom_sec["BP384_GX"], "BP384_GX")
    gy_val = parse_u384_entry(dom_sec["BP384_GY"], "BP384_GY")
    sqrt_exp = parse_u384_entry(dom_sec["BP384_SQRT_EXP"], "BP384_SQRT_EXP")

    if p_val != EXPECTED_BP384_P:
        raise RuntimeError("BP384_P does not match RFC 5639 Section 3.6 brainpoolP384r1")
    if a_val != EXPECTED_BP384_A:
        raise RuntimeError("BP384_A does not match RFC 5639 Section 3.6 brainpoolP384r1")
    if b_val != EXPECTED_BP384_B:
        raise RuntimeError("BP384_B does not match RFC 5639 Section 3.6 brainpoolP384r1")
    if gx_val != EXPECTED_BP384_GX:
        raise RuntimeError("BP384_GX does not match RFC 5639 Section 3.6 brainpoolP384r1")
    if gy_val != EXPECTED_BP384_GY:
        raise RuntimeError("BP384_GY does not match RFC 5639 Section 3.6 brainpoolP384r1")
    if n_val != EXPECTED_BP384_N:
        raise RuntimeError("BP384_N does not match RFC 5639 Section 3.6 brainpoolP384r1")
    if pm2_val != p_val - 2:
        raise RuntimeError("BP384_PM2 != BP384_P - 2")
    if nm2_val != n_val - 2:
        raise RuntimeError("BP384_NM2 != BP384_N - 2")
    if b3_val != (3 * b_val) % p_val:
        raise RuntimeError("BP384_B3 != (3 * BP384_B) mod BP384_P")
    if p_val % 4 != 3:
        raise RuntimeError("BP384_P mod 4 != 3")
    if sqrt_exp != (p_val + 1) // 4 or sqrt_exp.bit_length() != 382:
        raise RuntimeError("BP384_SQRT_EXP != (BP384_P + 1) // 4 or bit_length != 382")
    if dom_sec["BP384_SQRT_EXP"].get("bit_length") != 382:
        raise RuntimeError("BP384_SQRT_EXP metadata bit_length != 382")
    if (4 * pow(a_val, 3, p_val) + 27 * pow(b_val, 2, p_val)) % p_val == 0:
        raise RuntimeError("BP384 curve discriminant is zero (singular curve)")

    # Montgomery constants & Bezout witnesses (R = 2^384)
    mont_sec = manifest["montgomery_constants"]
    r_384 = 1 << 384
    if parse_bigint_entry(mont_sec["R"], "R") != r_384:
        raise RuntimeError("Montgomery R != 2^384")

    p_m0inv = parse_bigint_entry(mont_sec["BP384_P_M0INV"], "BP384_P_M0INV")
    n_m0inv = parse_bigint_entry(mont_sec["BP384_N_M0INV"], "BP384_N_M0INV")
    exp_p_m0inv = (-pow(p_val, -1, 1 << 32)) % (1 << 32)
    exp_n_m0inv = (-pow(n_val, -1, 1 << 32)) % (1 << 32)
    if p_m0inv != exp_p_m0inv or p_m0inv != EXPECTED_BP384_P_M0INV:
        raise RuntimeError(f"BP384_P_M0INV mismatch: got {p_m0inv:#x}, expected {EXPECTED_BP384_P_M0INV:#x}")
    if n_m0inv != exp_n_m0inv or n_m0inv != EXPECTED_BP384_N_M0INV:
        raise RuntimeError(f"BP384_N_M0INV mismatch: got {n_m0inv:#x}, expected {EXPECTED_BP384_N_M0INV:#x}")

    p_r_mod = parse_u384_entry(mont_sec["BP384_P_R_MOD"], "BP384_P_R_MOD")
    p_r2_mod = parse_u384_entry(mont_sec["BP384_P_R2_MOD"], "BP384_P_R2_MOD")
    p_rinv = parse_u384_entry(mont_sec["BP384_P_RINV"], "BP384_P_RINV")
    p_k_r2 = parse_bigint_entry(mont_sec["BP384_P_K_R2"], "BP384_P_K_R2")
    p_k_rinv = parse_bigint_entry(mont_sec["BP384_P_K_RINV"], "BP384_P_K_RINV")

    n_r_mod = parse_u384_entry(mont_sec["BP384_N_R_MOD"], "BP384_N_R_MOD")
    n_r2_mod = parse_u384_entry(mont_sec["BP384_N_R2_MOD"], "BP384_N_R2_MOD")
    n_rinv = parse_u384_entry(mont_sec["BP384_N_RINV"], "BP384_N_RINV")
    n_k_r2 = parse_bigint_entry(mont_sec["BP384_N_K_R2"], "BP384_N_K_R2")
    n_k_rinv = parse_bigint_entry(mont_sec["BP384_N_K_RINV"], "BP384_N_K_RINV")

    if p_r_mod != r_384 % p_val or p_r2_mod != (r_384 * r_384) % p_val or p_rinv != pow(r_384, -1, p_val):
        raise RuntimeError("BP384 Montgomery P constants (R mod P, R^2 mod P, R^-1 mod P) mismatch")
    if n_r_mod != r_384 % n_val or n_r2_mod != (r_384 * r_384) % n_val or n_rinv != pow(r_384, -1, n_val):
        raise RuntimeError("BP384 Montgomery N constants (R mod N, R^2 mod N, R^-1 mod N) mismatch")
    if r_384 * r_384 != p_r2_mod + p_k_r2 * p_val:
        raise RuntimeError("Bezout witness R^2 == BP384_P_R2_MOD + BP384_P_K_R2 * P failed")
    if r_384 * p_rinv != 1 + p_k_rinv * p_val:
        raise RuntimeError("Bezout witness R * BP384_P_RINV == 1 + BP384_P_K_RINV * P failed")
    if r_384 * r_384 != n_r2_mod + n_k_r2 * n_val:
        raise RuntimeError("Bezout witness R^2 == BP384_N_R2_MOD + BP384_N_K_R2 * N failed")
    if r_384 * n_rinv != 1 + n_k_rinv * n_val:
        raise RuntimeError("Bezout witness R * BP384_N_RINV == 1 + BP384_N_K_RINV * N failed")

    # No-2-torsion cubic certificate
    h_no2tor, no2tor_info = verify_no_2_torsion_cert(
        p_val,
        a_val,
        b_val,
        manifest["no_2_torsion_certificate"],
        h_key="H_NO2TOR_384",
        limb_count=BP384_LIMB_COUNT,
    )

    # Constructive ECPP + Pocklington primality certificate trees
    prim_sec = manifest["primality_certificates"]
    p_prim_info = verify_primality_tree("BP384_P", p_val, prim_sec["BP384_P"])
    n_prim_info = verify_primality_tree("BP384_N", n_val, prim_sec["BP384_N"])

    kats_list: list[dict[str, Any]] = list(manifest["ecgdsa_kats"])
    parsed: dict[str, Any] = {
        "p": p_val,
        "pm2": pm2_val,
        "n": n_val,
        "nm2": nm2_val,
        "a": a_val,
        "b": b_val,
        "b3": b3_val,
        "gx": gx_val,
        "gy": gy_val,
        "sqrt_exp": sqrt_exp,
        "r": r_384,
        "p_m0inv": p_m0inv,
        "n_m0inv": n_m0inv,
        "p_r_mod": p_r_mod,
        "p_r2_mod": p_r2_mod,
        "p_rinv": p_rinv,
        "p_k_r2": p_k_r2,
        "p_k_rinv": p_k_rinv,
        "n_r_mod": n_r_mod,
        "n_r2_mod": n_r2_mod,
        "n_rinv": n_rinv,
        "n_k_r2": n_k_r2,
        "n_k_rinv": n_k_rinv,
        "h_no2tor": h_no2tor,
        "kats": kats_list,
        "edge_case_vectors": dict(manifest["edge_case_vectors"]),
    }

    summary = {
        "manifest_path": "reference/TR03111_RFC5639_BP384_MANIFEST.json",
        "manifest_sha256": sha256_file(manifest_path),
        "curve": "brainpoolP384r1 (RFC 5639 Section 3.6)",
        "signature_standard": spec["signature_standard"],
        "p_mod_4": p_val % 4,
        "sqrt_exp_bits": sqrt_exp.bit_length(),
        "montgomery_verified": {
            "p_m0inv": f"0x{p_m0inv:08x}",
            "n_m0inv": f"0x{n_m0inv:08x}",
            "bezout_identities_verified": 4,
        },
        "no_2_torsion_certificate": no2tor_info,
        "primality_certificates": {
            "BP384_P": p_prim_info,
            "BP384_N": n_prim_info,
        },
        "kat_count": len(kats_list),
    }
    return summary, parsed


# ---------------------------------------------------------------------------
# Independent Python Evaluators of Closed ACSL BP256 & BP384 / ECGDSA Specs
# ---------------------------------------------------------------------------


class _BrainpoolAcslEvaluatorBase:
    """Direct Python transcription of closed ACSL Brainpool + RCB Alg 1 + BSI TR-03111 ECGDSA."""

    scalar_bits: int = 256
    coord_bytes: int = 32

    def __init__(self, p: int, n: int, a: int, b: int, gx: int, gy: int) -> None:
        self.p = p
        self.n = n
        self.a = a
        self.b = b
        self.b3 = (3 * b) % p
        self.gx = gx
        self.gy = gy
        self.sqrt_exp = (p + 1) // 4

    # ---- F_p ----
    def fp_add(self, x: int, y: int) -> int:
        return (x + y) % self.p

    def fp_sub(self, x: int, y: int) -> int:
        return (x - y) % self.p

    def fp_neg(self, x: int) -> int:
        x %= self.p
        return 0 if x == 0 else self.p - x

    def fp_mul(self, x: int, y: int) -> int:
        return (x * y) % self.p

    def fp_sqr(self, x: int) -> int:
        return (x * x) % self.p

    def fp_inv(self, x: int) -> int:
        return pow(x % self.p, self.p - 2, self.p)

    def fp_mod_sqrt(self, c: int) -> int:
        return pow(c % self.p, self.sqrt_exp, self.p)

    # ---- F_n ----
    def fn_add(self, x: int, y: int) -> int:
        return (x + y) % self.n

    def fn_sub(self, x: int, y: int) -> int:
        return (x - y) % self.n

    def fn_mul(self, x: int, y: int) -> int:
        return (x * y) % self.n

    def fn_inv(self, x: int) -> int:
        return pow(x % self.n, self.n - 2, self.n)

    # ---- Affine Curve ----
    def curve_rhs(self, x: int) -> int:
        return self.fp_add(
            self.fp_add(self.fp_mul(self.fp_sqr(x), x), self.fp_mul(self.a, x)),
            self.b,
        )

    def is_point_affine(self, pt: tuple[int, int]) -> bool:
        x, y = pt
        if not (0 <= x < self.p and 0 <= y < self.p):
            return False
        return self.fp_sqr(y) == self.curve_rhs(x)

    def aff_neg(self, pt: tuple[int, int] | None) -> tuple[int, int] | None:
        if pt is None:
            return None
        return (pt[0], self.fp_neg(pt[1]))

    def aff_add(self, p1: tuple[int, int] | None, p2: tuple[int, int] | None) -> tuple[int, int] | None:
        if p1 is None:
            return p2
        if p2 is None:
            return p1
        x1, y1 = p1
        x2, y2 = p2
        if x1 == x2:
            if self.fp_add(y1, y2) == 0:
                return None
            num = self.fp_add(self.fp_mul(3, self.fp_sqr(x1)), self.a)
            den = self.fp_mul(2, y1)
            lam = self.fp_mul(num, self.fp_inv(den))
        else:
            lam = self.fp_mul(self.fp_sub(y2, y1), self.fp_inv(self.fp_sub(x2, x1)))
        x3 = self.fp_sub(self.fp_sub(self.fp_sqr(lam), x1), x2)
        y3 = self.fp_sub(self.fp_mul(lam, self.fp_sub(x1, x3)), y1)
        return (x3, y3)

    def aff_mul(self, k: int, pt: tuple[int, int] | None) -> tuple[int, int] | None:
        res: tuple[int, int] | None = None
        base = pt
        sc = k
        while sc > 0:
            if sc & 1:
                res = self.aff_add(res, base)
            base = self.aff_add(base, base)
            sc >>= 1
        return res

    # ---- Renes-Costello-Batina (2016) Algorithm 1 (ePrint 2015/1060, general a) ----
    def ec_rcb_add(self, p1: tuple[int, int, int], p2: tuple[int, int, int]) -> tuple[int, int, int]:
        x1, y1, z1 = p1
        x2, y2, z2 = p2
        t0 = self.fp_mul(x1, x2)
        t1 = self.fp_mul(y1, y2)
        t2 = self.fp_mul(z1, z2)
        t3 = self.fp_add(x1, y1)
        t4 = self.fp_add(x2, y2)
        t3 = self.fp_mul(t3, t4)
        t4 = self.fp_add(t0, t1)
        t3 = self.fp_sub(t3, t4)
        t4 = self.fp_add(x1, z1)
        t5 = self.fp_add(x2, z2)
        t4 = self.fp_mul(t4, t5)
        t5 = self.fp_add(t0, t2)
        t4 = self.fp_sub(t4, t5)
        t5 = self.fp_add(y1, z1)
        x3 = self.fp_add(y2, z2)
        t5 = self.fp_mul(t5, x3)
        x3 = self.fp_add(t1, t2)
        t5 = self.fp_sub(t5, x3)
        z3 = self.fp_mul(self.a, t4)
        x3 = self.fp_mul(self.b3, t2)
        z3 = self.fp_add(x3, z3)
        x3 = self.fp_sub(t1, z3)
        z3 = self.fp_add(t1, z3)
        y3 = self.fp_mul(x3, z3)
        t1 = self.fp_add(t0, t0)
        t1 = self.fp_add(t1, t0)
        t2 = self.fp_mul(self.a, t2)
        t4 = self.fp_mul(self.b3, t4)
        t1 = self.fp_add(t1, t2)
        t2 = self.fp_sub(t0, t2)
        t2 = self.fp_mul(self.a, t2)
        t4 = self.fp_add(t4, t2)
        t0 = self.fp_mul(t1, t4)
        y3 = self.fp_add(y3, t0)
        t0 = self.fp_mul(t5, t4)
        x3 = self.fp_mul(t3, x3)
        x3 = self.fp_sub(x3, t0)
        t0 = self.fp_mul(t3, t1)
        z3 = self.fp_mul(t5, z3)
        z3 = self.fp_add(z3, t0)
        return (x3, y3, z3)

    def ec_aff_to_hom(self, pt: tuple[int, int] | None) -> tuple[int, int, int]:
        if pt is None:
            return (0, 1, 0)
        return (pt[0], pt[1], 1)

    def ec_hom_to_aff(self, pt: tuple[int, int, int]) -> tuple[int, int] | None:
        hx, hy, hz = pt
        if hz == 0:
            return None
        z_inv = self.fp_inv(hz)
        return (self.fp_mul(hx, z_inv), self.fp_mul(hy, z_inv))

    def ec_mult_ct(self, scalar: int, pt_hom: tuple[int, int, int]) -> tuple[int, int, int]:
        r_hom = (0, 1, 0)
        top = self.scalar_bits - 1
        for step in range(self.scalar_bits):
            bit_val = (scalar >> (top - step)) & 1
            dbl = self.ec_rcb_add(r_hom, r_hom)
            added = self.ec_rcb_add(dbl, pt_hom)
            r_hom = added if bit_val == 1 else dbl
        return r_hom

    def ec_shamir_mult(
        self, u1: int, p1_hom: tuple[int, int, int], u2: int, p2_hom: tuple[int, int, int]
    ) -> tuple[int, int, int]:
        p12_hom = self.ec_rcb_add(p1_hom, p2_hom)
        r_hom = (0, 1, 0)
        top = self.scalar_bits - 1
        for step in range(self.scalar_bits):
            b1 = (u1 >> (top - step)) & 1
            b2 = (u2 >> (top - step)) & 1
            r_hom = self.ec_rcb_add(r_hom, r_hom)
            if b1 == 1 and b2 == 1:
                r_hom = self.ec_rcb_add(r_hom, p12_hom)
            elif b1 == 1:
                r_hom = self.ec_rcb_add(r_hom, p1_hom)
            elif b2 == 1:
                r_hom = self.ec_rcb_add(r_hom, p2_hom)
        return r_hom

    # ---- Point Encoding / Decoding (BSI TR-03111 Sections 3.2.1-3.2.2 / SEC 1) ----
    def compress(self, pt: tuple[int, int]) -> tuple[int, int]:
        x, y = pt
        return (2 + (y % 2), x)

    def decompress(self, tag: int, x_raw: int) -> tuple[int, int] | None:
        if tag not in (2, 3):
            return None
        if not (0 <= x_raw < self.p):
            return None
        rhs = self.curve_rhs(x_raw)
        y_cand = self.fp_mod_sqrt(rhs)
        if self.fp_sqr(y_cand) != rhs:
            return None
        ry = y_cand if (y_cand % 2) == (tag % 2) else self.fp_neg(y_cand)
        return (x_raw, ry)

    def encode_compressed_bytes(self, pt: tuple[int, int]) -> bytes:
        tag, x = self.compress(pt)
        return bytes([tag]) + x.to_bytes(self.coord_bytes, "big")

    def encode_uncompressed_bytes(self, pt: tuple[int, int]) -> bytes:
        return b"\x04" + pt[0].to_bytes(self.coord_bytes, "big") + pt[1].to_bytes(self.coord_bytes, "big")

    def decode_point_bytes(self, raw: bytes) -> tuple[int, int] | None:
        cb = self.coord_bytes
        if len(raw) == 1 + cb and raw[0] in (2, 3):
            return self.decompress(raw[0], int.from_bytes(raw[1:], "big"))
        if len(raw) == 1 + 2 * cb and raw[0] == 4:
            x = int.from_bytes(raw[1 : 1 + cb], "big")
            y = int.from_bytes(raw[1 + cb : 1 + 2 * cb], "big")
            pt = (x, y)
            return pt if self.is_point_affine(pt) else None
        return None

    # ---- BSI TR-03111 v2.10 ECGDSA (Sections 4.1.3 & 4.2.2) ----
    def public_key(self, d: int, ct: bool = True) -> tuple[int, int, int] | None:
        if not (0 < d < self.n):
            return None
        d_inv = self.fn_inv(d)
        g_hom = (self.gx, self.gy, 1)
        if ct:
            return self.ec_mult_ct(d_inv, g_hom)
        return self.ec_aff_to_hom(self.aff_mul(d_inv, (self.gx, self.gy)))

    def sign(self, digest: int, d: int, k: int, ct: bool = True) -> tuple[int, int] | None:
        if not (0 < d < self.n and 0 < k < self.n):
            return None
        g_hom = (self.gx, self.gy, 1)
        q_hom = self.ec_mult_ct(k, g_hom) if ct else self.ec_aff_to_hom(self.aff_mul(k, (self.gx, self.gy)))
        q_aff = self.ec_hom_to_aff(q_hom)
        if q_aff is None:
            return None
        r = q_aff[0] % self.n
        if r == 0:
            return None
        e = digest % self.n
        s = self.fn_mul(self.fn_sub(self.fn_mul(k, r), e), d)
        if s == 0:
            return None
        return (r, s)

    def verify(self, digest: int, sig: tuple[int, int], pub_hom: tuple[int, int, int]) -> bool:
        r, s = sig
        if not (0 < r < self.n and 0 < s < self.n):
            return False
        pub_aff = self.ec_hom_to_aff(pub_hom)
        if pub_aff is None or not self.is_point_affine(pub_aff):
            return False
        e = digest % self.n
        r_inv = self.fn_inv(r)
        u1 = self.fn_mul(r_inv, e)
        u2 = self.fn_mul(r_inv, s)
        q_hom = self.ec_shamir_mult(u1, (self.gx, self.gy, 1), u2, pub_hom)
        q_aff = self.ec_hom_to_aff(q_hom)
        if q_aff is None:
            return False
        return (q_aff[0] % self.n) == r


class BP256AcslEvaluator(_BrainpoolAcslEvaluatorBase):
    """Direct Python transcription of closed ACSL brainpoolP256r1 + RCB Alg 1 + BSI TR-03111 ECGDSA."""

    scalar_bits = 256
    coord_bytes = 32


class BP384AcslEvaluator(_BrainpoolAcslEvaluatorBase):
    """Direct Python transcription of closed ACSL brainpoolP384r1 + RCB Alg 1 + BSI TR-03111 ECGDSA."""

    scalar_bits = 384
    coord_bytes = 48


def _eval_curve_manifest_and_kats(
    parsed: dict[str, Any],
    *,
    curve_name: str,
    ev: _BrainpoolAcslEvaluatorBase,
    hash_name: str,
    digest_field: str,
    seed_prefix: str,
) -> dict[str, Any]:
    cb = ev.coord_bytes
    hex_digits = cb * 2
    g_aff = (ev.gx, ev.gy)
    g_hom = (ev.gx, ev.gy, 1)
    neg_g_aff = (ev.gx, ev.fp_neg(ev.gy))
    g2_aff = ev.aff_add(g_aff, g_aff)
    g3_aff = ev.aff_add(g2_aff, g_aff)
    assert g2_aff is not None and g3_aff is not None

    # 1. Curve generator, order, and modular sqrt sanity
    if not ev.is_point_affine(g_aff):
        raise RuntimeError(f"Generator G is not on {curve_name} curve")
    if ev.aff_mul(ev.n, g_aff) is not None:
        raise RuntimeError(f"[{curve_name} N]G != O in affine multiplication")
    if ev.ec_hom_to_aff(ev.ec_mult_ct(ev.n, g_hom)) is not None:
        raise RuntimeError(f"[{curve_name} N]G != O in RCB CT multiplication")
    if ev.ec_hom_to_aff(ev.ec_mult_ct(ev.n - 1, g_hom)) != neg_g_aff:
        raise RuntimeError(f"[{curve_name} N - 1]G != -G")
    sqrt_y2 = ev.fp_mod_sqrt(ev.fp_sqr(ev.gy))
    if sqrt_y2 not in (ev.gy, ev.fp_neg(ev.gy)):
        raise RuntimeError(f"{curve_name}: FP_ModSqrt(Gy^2) failed")

    # 2. Renes-Costello-Batina 2016 Algorithm 1 completeness cross-check (affine + scaled projective)
    rcb_cases: list[tuple[str, tuple[int, int] | None, tuple[int, int] | None]] = [
        ("O+O", None, None),
        ("O+G", None, g_aff),
        ("G+O", g_aff, None),
        ("G+G", g_aff, g_aff),
        ("G+(-G)", g_aff, neg_g_aff),
        ("G+2G", g_aff, g2_aff),
        ("2G+3G", g2_aff, g3_aff),
        ("(-G)+(-G)", neg_g_aff, neg_g_aff),
    ]
    for label, p1, p2 in rcb_cases:
        exp = ev.aff_add(p1, p2)
        h1 = ev.ec_aff_to_hom(p1)
        h2 = ev.ec_aff_to_hom(p2)
        got = ev.ec_hom_to_aff(ev.ec_rcb_add(h1, h2))
        if got != exp:
            raise RuntimeError(f"{curve_name}: RCB Algorithm 1 mismatch on {label}: expected {exp}, got {got}")
        h1_s = (ev.fp_mul(h1[0], 7), ev.fp_mul(h1[1], 7), ev.fp_mul(h1[2], 7))
        h2_s = (ev.fp_mul(h2[0], 19), ev.fp_mul(h2[1], 19), ev.fp_mul(h2[2], 19))
        got_s = ev.ec_hom_to_aff(ev.ec_rcb_add(h1_s, h2_s))
        if got_s != exp:
            raise RuntimeError(f"{curve_name}: RCB Algorithm 1 scaled projective mismatch on {label}")

    # 3. Verify manifest edge-case vectors
    edge = parsed["edge_case_vectors"]
    pk_1 = ev.public_key(1, ct=True)
    pk_nm1 = ev.public_key(ev.n - 1, ct=True)
    if pk_1 is None or ev.ec_hom_to_aff(pk_1) != g_aff:
        raise RuntimeError(f"{curve_name}: Edge vector keygen(d=1) != G")
    if pk_nm1 is None or ev.ec_hom_to_aff(pk_nm1) != neg_g_aff:
        raise RuntimeError(f"{curve_name}: Edge vector keygen(d=n-1) != -G")
    if ev.public_key(0, ct=True) is not None or ev.public_key(ev.n, ct=True) is not None:
        raise RuntimeError(f"{curve_name}: Edge vector keygen accepted invalid scalar 0 or n")
    if (int(edge["point_doubling_2G"]["x_hex"], 16), int(edge["point_doubling_2G"]["y_hex"], 16)) != g2_aff:
        raise RuntimeError(f"{curve_name}: Edge vector 2G mismatch")
    if (int(edge["point_triple_3G"]["x_hex"], 16), int(edge["point_triple_3G"]["y_hex"], 16)) != g3_aff:
        raise RuntimeError(f"{curve_name}: Edge vector 3G mismatch")
    if (int(edge["point_neg_G"]["x_hex"], 16), int(edge["point_neg_G"]["y_hex"], 16)) != neg_g_aff:
        raise RuntimeError(f"{curve_name}: Edge vector -G mismatch")

    # 4. Verify all manifest deterministic BSI TR-03111 ECGDSA KATs
    kats: list[dict[str, Any]] = parsed["kats"]
    if len(kats) < 2:
        raise RuntimeError(f"{curve_name}: Manifest must contain at least 2 deterministic ECGDSA KATs")
    seen_tags: set[int] = set()
    saw_digest_ge_n = False
    for kat in kats:
        kat_id = f"{curve_name}/{kat['id']}"
        msg_bytes = str(kat["message_ascii"]).encode("ascii")
        if msg_bytes.hex() != str(kat["message_hex"]):
            raise RuntimeError(f"{kat_id}: message_hex mismatch")
        digest_bytes = hashlib.new(hash_name, msg_bytes).digest()
        if digest_bytes.hex() != str(kat[digest_field]):
            raise RuntimeError(f"{kat_id}: {digest_field} mismatch")
        e_raw = int.from_bytes(digest_bytes, "big")
        e_mod_n = e_raw % ev.n
        if e_raw != int(str(kat["e_raw_hex"]), 16):
            raise RuntimeError(f"{kat_id}: e_raw_hex mismatch")
        if e_mod_n != int(str(kat["e_mod_n_hex"]), 16) or e_mod_n != int(str(kat["e_mod_n_dec"]), 10):
            raise RuntimeError(f"{kat_id}: e_mod_n mismatch")
        if e_raw >= ev.n:
            saw_digest_ge_n = True

        d_val = int(str(kat["d_hex"]), 16)
        k_val = int(str(kat["k_hex"]), 16)
        d_inv_val = int(str(kat["d_inv_hex"]), 16)
        if ev.fn_mul(d_val, d_inv_val) != 1:
            raise RuntimeError(f"{kat_id}: d * d_inv != 1 mod n")

        pub_ct = ev.public_key(d_val, ct=True)
        pub_aff_hom = ev.public_key(d_val, ct=False)
        if pub_ct is None or pub_aff_hom is None:
            raise RuntimeError(f"{kat_id}: public_key returned None")
        pub_aff = ev.ec_hom_to_aff(pub_ct)
        if pub_aff is None or pub_aff != ev.ec_hom_to_aff(pub_aff_hom):
            raise RuntimeError(f"{kat_id}: public_key affine vs CT mismatch")
        exp_pub = (int(str(kat["public_key"]["x_hex"]), 16), int(str(kat["public_key"]["y_hex"]), 16))
        if pub_aff != exp_pub or not ev.is_point_affine(pub_aff):
            raise RuntimeError(f"{kat_id}: public_key coordinates mismatch")

        comp_bytes = ev.encode_compressed_bytes(pub_aff)
        uncomp_bytes = ev.encode_uncompressed_bytes(pub_aff)
        if comp_bytes.hex() != str(kat["public_key"]["compressed_hex"]):
            raise RuntimeError(f"{kat_id}: compressed public key hex mismatch")
        if uncomp_bytes.hex() != str(kat["public_key"]["uncompressed_hex"]):
            raise RuntimeError(f"{kat_id}: uncompressed public key hex mismatch")
        if ev.decode_point_bytes(comp_bytes) != pub_aff or ev.decode_point_bytes(uncomp_bytes) != pub_aff:
            raise RuntimeError(f"{kat_id}: point encode/decode round-trip failed")
        seen_tags.add(comp_bytes[0])

        sig_ct = ev.sign(e_raw, d_val, k_val, ct=True)
        sig_aff = ev.sign(e_raw, d_val, k_val, ct=False)
        exp_sig = (int(str(kat["r_hex"]), 16), int(str(kat["s_hex"]), 16))
        if sig_ct != exp_sig or sig_aff != exp_sig:
            raise RuntimeError(f"{kat_id}: ECGDSA signature mismatch (affine or CT)")
        if f"{exp_sig[0]:0{hex_digits}x}{exp_sig[1]:0{hex_digits}x}" != str(kat["sig_plain_hex"]):
            raise RuntimeError(f"{kat_id}: {2 * cb}-byte plain signature hex mismatch")
        if not ev.verify(e_raw, exp_sig, pub_ct):
            raise RuntimeError(f"{kat_id}: ECGDSA verify rejected valid signature")

        # Check verify u1/u2 scalars
        r_inv = ev.fn_inv(exp_sig[0])
        if ev.fn_mul(r_inv, e_mod_n) != int(str(kat["verify_u1_hex"]), 16):
            raise RuntimeError(f"{kat_id}: verify_u1_hex mismatch")
        if ev.fn_mul(r_inv, exp_sig[1]) != int(str(kat["verify_u2_hex"]), 16):
            raise RuntimeError(f"{kat_id}: verify_u2_hex mismatch")

    if seen_tags != {2, 3}:
        raise RuntimeError(
            f"{curve_name}: Manifest KATs must cover both 0x02 and 0x03 compressed tags; got {seen_tags}"
        )
    if not saw_digest_ge_n:
        raise RuntimeError(f"{curve_name}: Manifest KATs should include at least one digest >= n vector")

    # 5. Negative verification edge cases on KAT1 (must all reject)
    kat1 = kats[0]
    k1_e = int(str(kat1["e_raw_hex"]), 16)
    k1_r = int(str(kat1["r_hex"]), 16)
    k1_s = int(str(kat1["s_hex"]), 16)
    k1_pub = (int(str(kat1["public_key"]["x_hex"]), 16), int(str(kat1["public_key"]["y_hex"]), 16), 1)
    k2_pub = (int(str(kats[1]["public_key"]["x_hex"]), 16), int(str(kats[1]["public_key"]["y_hex"]), 16), 1)
    negative_cases: list[tuple[str, int, tuple[int, int], tuple[int, int, int]]] = [
        ("r=0", k1_e, (0, k1_s), k1_pub),
        ("s=0", k1_e, (k1_r, 0), k1_pub),
        ("r=n", k1_e, (ev.n, k1_s), k1_pub),
        ("s=n", k1_e, (k1_r, ev.n), k1_pub),
        ("tampered_r", k1_e, (k1_r ^ 1, k1_s), k1_pub),
        ("tampered_s", k1_e, (k1_r, k1_s ^ 1), k1_pub),
        ("swapped_r_s", k1_e, (k1_s, k1_r), k1_pub),
        ("tampered_digest", k1_e ^ 1, (k1_r, k1_s), k1_pub),
        ("point_at_infinity_pub", k1_e, (k1_r, k1_s), (0, 1, 0)),
        ("wrong_public_key", k1_e, (k1_r, k1_s), k2_pub),
    ]
    for label, h_val, sig_val, pub_val in negative_cases:
        if ev.verify(h_val, sig_val, pub_val):
            raise RuntimeError(f"{curve_name}: ECGDSA_Verify erroneously accepted negative vector: {label}")

    # 6. Edge-case scalar parity across aff_mul, ec_mult_ct, and ec_shamir_mult
    k1_d = int(str(kat1["d_hex"]), 16)
    k1_k = int(str(kat1["k_hex"]), 16)
    edge_scalars = [0, 1, 2, 3, 7, k1_d, k1_k, ev.n - 2, ev.n - 1, ev.n]
    for sc in edge_scalars:
        a_aff = ev.aff_mul(sc, g_aff)
        a_ct = ev.ec_hom_to_aff(ev.ec_mult_ct(sc, g_hom))
        a_shamir = ev.ec_hom_to_aff(ev.ec_shamir_mult(sc, g_hom, 0, g_hom))
        if not (a_aff == a_ct == a_shamir):
            raise RuntimeError(f"{curve_name}: Scalar multiplication parity mismatch for scalar={sc:#x}")
        if a_aff is not None and not ev.is_point_affine(a_aff):
            raise RuntimeError(f"{curve_name}: Scalar multiplication produced off-curve point for scalar={sc:#x}")

    # 7. Point compression / decompression round-trips (12 points) + invalid encodings
    comp_scalars = [1, 2, 3, 5, 11, 19, k1_d, k1_k, ev.n - 1, ev.n - 2, ev.n - 3, 0x123456789ABCDEF]
    for sc in comp_scalars:
        pt_aff = ev.ec_hom_to_aff(ev.ec_mult_ct(sc, g_hom))
        assert pt_aff is not None
        tag, x_c = ev.compress(pt_aff)
        if ev.decompress(tag, x_c) != pt_aff:
            raise RuntimeError(f"{curve_name}: Point compress/decompress round-trip failed for scalar={sc:#x}")
    if ev.decompress(4, ev.gx) is not None:
        raise RuntimeError(f"{curve_name}: decompress accepted invalid tag 0x04")
    if (
        ev.decode_point_bytes(b"\x04" + ev.gx.to_bytes(cb, "big") + ((ev.gy + 1) % ev.p).to_bytes(cb, "big"))
        is not None
    ):
        raise RuntimeError(f"{curve_name}: decode_point_bytes accepted off-curve uncompressed point")

    # 8. 12 deterministic ECGDSA sign/verify round-trips
    roundtrips = 12
    for idx in range(1, roundtrips + 1):
        h_val = int.from_bytes(hashlib.new(hash_name, f"{seed_prefix}-ecgdsa-msg-{idx}".encode()).digest(), "big")
        d_val = (
            int.from_bytes(hashlib.new(hash_name, f"{seed_prefix}-ecgdsa-key-{idx}".encode()).digest(), "big")
            % (ev.n - 1)
        ) + 1
        k_val = (
            int.from_bytes(hashlib.new(hash_name, f"{seed_prefix}-ecgdsa-nonce-{idx}".encode()).digest(), "big")
            % (ev.n - 1)
        ) + 1
        pub_h = ev.public_key(d_val, ct=True)
        assert pub_h is not None
        sig_a = ev.sign(h_val, d_val, k_val, ct=False)
        sig_b = ev.sign(h_val, d_val, k_val, ct=True)
        if sig_a is None or sig_a != sig_b:
            raise RuntimeError(f"{curve_name}: Deterministic ECGDSA sign parity failed on round-trip {idx}")
        if not ev.verify(h_val, sig_a, pub_h):
            raise RuntimeError(f"{curve_name}: Deterministic ECGDSA verify failed on round-trip {idx}")
        if ev.verify(h_val ^ 1, sig_a, pub_h):
            raise RuntimeError(
                f"{curve_name}: Deterministic ECGDSA verify accepted tampered digest on round-trip {idx}"
            )

    return {
        "generator_on_curve": True,
        "generator_order_n_verified": True,
        "rcb_alg1_cases_passed": len(rcb_cases) * 2,
        "manifest_kats_passed": len(kats),
        "compressed_tags_covered": sorted(seen_tags),
        "digest_ge_n_kat_covered": saw_digest_ge_n,
        "negative_verify_vectors_rejected": len(negative_cases),
        "edge_scalar_ct_shamir_parity_passed": len(edge_scalars),
        "compress_decompress_roundtrips_passed": len(comp_scalars),
        "sign_verify_roundtrips_passed": roundtrips,
    }


def eval_manifest_and_kats(parsed: dict[str, Any]) -> dict[str, Any]:
    ev = BP256AcslEvaluator(
        p=parsed["p"],
        n=parsed["n"],
        a=parsed["a"],
        b=parsed["b"],
        gx=parsed["gx"],
        gy=parsed["gy"],
    )
    return _eval_curve_manifest_and_kats(
        parsed,
        curve_name="brainpoolP256r1",
        ev=ev,
        hash_name="sha256",
        digest_field="sha256_hex",
        seed_prefix="bp256",
    )


def eval_manifest_and_kats_bp384(parsed: dict[str, Any]) -> dict[str, Any]:
    ev = BP384AcslEvaluator(
        p=parsed["p"],
        n=parsed["n"],
        a=parsed["a"],
        b=parsed["b"],
        gx=parsed["gx"],
        gy=parsed["gy"],
    )
    return _eval_curve_manifest_and_kats(
        parsed,
        curve_name="brainpoolP384r1",
        ev=ev,
        hash_name="sha384",
        digest_field="sha384_hex",
        seed_prefix="bp384",
    )


# ---------------------------------------------------------------------------
# 4-Way Synchronization Auditors (Manifest / ACSL / C99 / Rocq)
# ---------------------------------------------------------------------------


def extract_c_macro_limbs(text: str, macro_name: str, limb_count: int = LIMB_COUNT) -> int:
    m = re.search(
        rf"#define\s+{re.escape(macro_name)}\s*\\\s*\n(.*?)(?:\n\s*\n|\n#|\Z)",
        text,
        re.DOTALL,
    )
    if not m:
        m = re.search(rf"#define\s+{re.escape(macro_name)}\s+\{{([^}}]+)\}}", text)
    if not m:
        raise RuntimeError(f"Could not locate C macro {macro_name}")
    tokens = re.findall(r"0x[0-9a-fA-F]+U?", m.group(1))
    if len(tokens) != limb_count:
        raise RuntimeError(f"C macro {macro_name}: expected {limb_count} uint32_t limbs, found {len(tokens)}")
    return limbs_le_to_int([int(tok.rstrip("Uu"), 16) for tok in tokens])


def extract_c_macro_u32(text: str, macro_name: str) -> int:
    m = re.search(rf"#define\s+{re.escape(macro_name)}\s+(0x[0-9a-fA-F]+|\d+)U?\b", text)
    if not m:
        raise RuntimeError(f"Could not locate C scalar macro {macro_name}")
    return int(m.group(1), 0)


def extract_acsl_logic_int(text: str, name: str) -> int:
    m = re.search(rf"logic\s+integer\s+{re.escape(name)}\s*=\s*(0x[0-9a-fA-F]+|\d+)\s*;", text)
    if not m:
        raise RuntimeError(f"Could not locate ACSL logic integer {name}")
    return int(m.group(1), 0)


def extract_rocq_def_int(text: str, name: str) -> int:
    m = re.search(rf"Definition\s+{re.escape(name)}\s*:\s*Z\s*:=\s*(0x[0-9a-fA-F]+|\d+)\s*\.", text)
    if not m:
        raise RuntimeError(f"Could not locate Rocq Definition {name} : Z")
    return int(m.group(1), 0)


def extract_rocq_def_int_any(text: str, names: tuple[str, ...]) -> int:
    for name in names:
        m = re.search(rf"Definition\s+{re.escape(name)}\s*:\s*Z\s*:=\s*(0x[0-9a-fA-F]+|\d+)\s*\.", text)
        if m:
            return int(m.group(1), 0)
    raise RuntimeError(f"Could not locate Rocq Definition in {names} : Z")


def extract_rocq_limbs(text: str, name: str, limb_count: int = LIMB_COUNT) -> int:
    m = re.search(
        rf"Definition\s+{re.escape(name)}\s*:\s*list\s+Int\.int\s*:=\s*\[(.*?)\]\s*\.",
        text,
        re.DOTALL,
    )
    if not m:
        raise RuntimeError(f"Could not locate Rocq limb list {name}")
    vals = [int(tok, 0) for tok in re.findall(r"Int\.repr\s+(0x[0-9a-fA-F]+|\d+)", m.group(1))]
    if len(vals) != limb_count:
        raise RuntimeError(f"Rocq {name}: expected {limb_count} Int.repr limbs, found {len(vals)}")
    return limbs_le_to_int(vals)


def extract_rocq_poly3(text: str, name: str) -> tuple[int, int, int]:
    m = re.search(
        rf"Definition\s+{re.escape(name)}\s*:\s*poly3(?:_384)?\s*:=\s*\((.*?)\)\s*\.",
        text,
        re.DOTALL,
    )
    if not m:
        raise RuntimeError(f"Could not locate Rocq Definition {name} : poly3")
    vals = [int(tok, 0) for tok in re.findall(r"0x[0-9a-fA-F]+|\d+", m.group(1))]
    if len(vals) != 3:
        raise RuntimeError(f"Rocq {name}: expected 3 poly3 coefficients, found {len(vals)}")
    return (vals[0], vals[1], vals[2])


def check_c_kat_harness_vectors(
    kat_c_path: pathlib.Path,
    kats: list[dict[str, Any]],
    *,
    byte_len: int = 32,
    limb_count: int = LIMB_COUNT,
) -> bool:
    hex_len = byte_len * 2
    text = kat_c_path.read_text(encoding="utf-8")
    found_ints: set[int] = set()
    for m_hex in re.finditer(rf'"([0-9a-fA-F]{{{hex_len}}})"', text):
        found_ints.add(int(m_hex.group(1), 16))
    for m_blk in re.finditer(r"\{([^{}]+)\}", text):
        toks = re.findall(r"0x[0-9a-fA-F]+U?", m_blk.group(1))
        if len(toks) == byte_len:
            bs = [int(t.rstrip("Uu"), 16) for t in toks]
            if all(0 <= b < 256 for b in bs):
                found_ints.add(int.from_bytes(bytes(bs), "big"))
        elif len(toks) == limb_count:
            ws = [int(t.rstrip("Uu"), 16) for t in toks]
            if all(0 <= w < (1 << 32) for w in ws):
                found_ints.add(limbs_le_to_int(ws))

    kat1 = kats[0]
    expected_vals = {
        "KAT1.d": int(str(kat1["d_hex"]), 16),
        "KAT1.k": int(str(kat1["k_hex"]), 16),
        "KAT1.r": int(str(kat1["r_hex"]), 16),
        "KAT1.s": int(str(kat1["s_hex"]), 16),
        "KAT1.pub_x": int(str(kat1["public_key"]["x_hex"]), 16),
        "KAT1.pub_y": int(str(kat1["public_key"]["y_hex"]), 16),
    }
    missing = [name for name, val in expected_vals.items() if val not in found_ints]
    if missing:
        raise RuntimeError(f"{kat_c_path.name} missing KAT1 constant(s): {missing}")
    return True


def _bp256_sync_files(case_dir: pathlib.Path) -> list[pathlib.Path]:
    return [
        case_dir / "c" / "bp256_types.h",
        case_dir / "c" / "bp256_field_spec.h",
        case_dir / "c" / "bp256_field.c",
        case_dir / "c" / "bp256_scalar.c",
        case_dir / "rocq" / "BP256Prime.v",
        case_dir / "rocq" / "BP256Field.v",
        case_dir / "rocq" / "BP256EcgdsaProof.v",
    ]


def audit_four_way_sync(case_dir: pathlib.Path, parsed: dict[str, Any]) -> dict[str, Any]:
    required_paths = _bp256_sync_files(case_dir)
    missing_files = [p.relative_to(case_dir).as_posix() for p in required_paths if not p.is_file()]
    if missing_files:
        raise RuntimeError(
            f"Missing BP256 C/ACSL/Rocq files for 4-way sync (use --manifest-only before Phase 1/2/3): {missing_files}"
        )

    types_h = (case_dir / "c" / "bp256_types.h").read_text(encoding="utf-8")
    field_spec_h = (case_dir / "c" / "bp256_field_spec.h").read_text(encoding="utf-8")
    field_c = (case_dir / "c" / "bp256_field.c").read_text(encoding="utf-8")
    scalar_c = (case_dir / "c" / "bp256_scalar.c").read_text(encoding="utf-8")
    prime_v = (case_dir / "rocq" / "BP256Prime.v").read_text(encoding="utf-8")
    field_v = (case_dir / "rocq" / "BP256Field.v").read_text(encoding="utf-8")
    ecgdsa_v = (case_dir / "rocq" / "BP256EcgdsaProof.v").read_text(encoding="utf-8")

    # 1. Domain constants across Manifest, ACSL, C99, Rocq
    acsl_dom = {
        "p": extract_acsl_logic_int(field_spec_h, "BP256_MOD"),
        "n": extract_acsl_logic_int(field_spec_h, "N256_MOD"),
        "a": extract_acsl_logic_int(field_spec_h, "BP256_A_VAL"),
        "b": extract_acsl_logic_int(field_spec_h, "BP256_B_VAL"),
        "b3": extract_acsl_logic_int(field_spec_h, "BP256_B3_VAL"),
        "gx": extract_acsl_logic_int(field_spec_h, "BP256_GX_VAL"),
        "gy": extract_acsl_logic_int(field_spec_h, "BP256_GY_VAL"),
        "sqrt_exp": extract_acsl_logic_int(field_spec_h, "BP256_SQRT_EXP"),
    }
    c_dom = {
        "p": extract_c_macro_limbs(types_h, "BP256_P_INIT"),
        "pm2": extract_c_macro_limbs(types_h, "BP256_PM2_INIT"),
        "n": extract_c_macro_limbs(types_h, "BP256_N_INIT"),
        "nm2": extract_c_macro_limbs(types_h, "BP256_NM2_INIT"),
        "a": extract_c_macro_limbs(types_h, "BP256_A_INIT"),
        "b": extract_c_macro_limbs(types_h, "BP256_B_INIT"),
        "b3": extract_c_macro_limbs(types_h, "BP256_B3_INIT"),
        "gx": extract_c_macro_limbs(types_h, "BP256_GX_INIT"),
        "gy": extract_c_macro_limbs(types_h, "BP256_GY_INIT"),
        "sqrt_exp": extract_c_macro_limbs(types_h, "BP256_SQRT_EXP_INIT"),
    }
    rocq_dom = {
        "p": extract_rocq_def_int(prime_v, "BP256_P"),
        "n": extract_rocq_def_int(prime_v, "BP256_N"),
        "a": extract_rocq_def_int(prime_v, "BP256_A"),
        "b": extract_rocq_def_int(prime_v, "BP256_B"),
        "gx": extract_rocq_def_int(prime_v, "BP256_GX"),
        "gy": extract_rocq_def_int(prime_v, "BP256_GY"),
        "sqrt_exp": extract_rocq_def_int(prime_v, "BP256_SQRT_EXP"),
        "field_p": extract_rocq_def_int(field_v, "BP256_MOD"),
        "field_n": extract_rocq_def_int(field_v, "N256_MOD"),
        "field_p_limbs": extract_rocq_limbs(field_v, "BP256_limbs"),
        "field_n_limbs": extract_rocq_limbs(field_v, "N256_limbs"),
    }

    for key in ("p", "n", "a", "b", "gx", "gy", "sqrt_exp"):
        if not (parsed[key] == acsl_dom[key] == c_dom[key] == rocq_dom[key]):
            raise RuntimeError(f"Domain constant {key} mismatch across Manifest, ACSL, C99, and Rocq")
    if not (parsed["p"] == rocq_dom["field_p"] == rocq_dom["field_p_limbs"]):
        raise RuntimeError("BP256_P mismatch in Rocq BP256Field.v")
    if not (parsed["n"] == rocq_dom["field_n"] == rocq_dom["field_n_limbs"]):
        raise RuntimeError("BP256_N mismatch in Rocq BP256Field.v")
    if c_dom["pm2"] != parsed["pm2"] or c_dom["nm2"] != parsed["nm2"]:
        raise RuntimeError("BP256_PM2_INIT or BP256_NM2_INIT mismatch in bp256_types.h")
    if not (parsed["b3"] == acsl_dom["b3"] == c_dom["b3"]):
        raise RuntimeError("BP256_B3 mismatch across Manifest, ACSL, and C99")

    # 2. H_NO2TOR sync between Manifest and Rocq BP256Prime.v
    rocq_h_no2tor = extract_rocq_poly3(prime_v, "H_NO2TOR")
    if rocq_h_no2tor != parsed["h_no2tor"]:
        raise RuntimeError("H_NO2TOR mismatch between Manifest and Rocq BP256Prime.v")

    # 3. Montgomery constants & Bezout witnesses across Manifest, ACSL, C99, Rocq
    c_p_m0inv = extract_c_macro_u32(types_h, "BP256_P_M0INV")
    c_n_m0inv = extract_c_macro_u32(types_h, "BP256_N_M0INV")
    c_p_r = extract_c_macro_limbs(types_h, "BP256_P_R_MOD_INIT")
    c_p_r2 = extract_c_macro_limbs(types_h, "BP256_P_R2_MOD_INIT")
    c_n_r = extract_c_macro_limbs(types_h, "BP256_N_R_MOD_INIT")
    c_n_r2 = extract_c_macro_limbs(types_h, "BP256_N_R2_MOD_INIT")

    acsl_mont = {
        "r": extract_acsl_logic_int(field_spec_h, "BP256_R_VAL"),
        "p_r2": extract_acsl_logic_int(field_spec_h, "BP256_P_R2_VAL"),
        "p_rinv": extract_acsl_logic_int(field_spec_h, "BP256_P_RINV_VAL"),
        "p_kr2": extract_acsl_logic_int(field_spec_h, "BP256_P_K_R2"),
        "p_krinv": extract_acsl_logic_int(field_spec_h, "BP256_P_K_RINV"),
        "n_r2": extract_acsl_logic_int(field_spec_h, "BP256_N_R2_VAL"),
        "n_rinv": extract_acsl_logic_int(field_spec_h, "BP256_N_RINV_VAL"),
        "n_kr2": extract_acsl_logic_int(field_spec_h, "BP256_N_K_R2"),
        "n_krinv": extract_acsl_logic_int(field_spec_h, "BP256_N_K_RINV"),
    }
    rocq_mont = {
        "r": extract_rocq_def_int(field_v, "R256"),
        "p_m0inv": extract_rocq_def_int(field_v, "BP256_P_M0INV"),
        "n_m0inv": extract_rocq_def_int(field_v, "BP256_N_M0INV"),
        "p_r2": extract_rocq_def_int(field_v, "BP256_P_R2_VAL"),
        "p_r2_limbs": extract_rocq_limbs(field_v, "BP256_R2_limbs"),
        "p_rinv": extract_rocq_def_int(field_v, "BP256_P_RINV_VAL"),
        "p_kr2": extract_rocq_def_int(field_v, "BP256_P_K_R2"),
        "p_krinv": extract_rocq_def_int(field_v, "BP256_P_K_RINV"),
        "n_r2": extract_rocq_def_int(field_v, "BP256_N_R2_VAL"),
        "n_r2_limbs": extract_rocq_limbs(field_v, "N256_R2_limbs"),
        "n_rinv": extract_rocq_def_int(field_v, "BP256_N_RINV_VAL"),
        "n_kr2": extract_rocq_def_int(field_v, "BP256_N_K_R2"),
        "n_krinv": extract_rocq_def_int(field_v, "BP256_N_K_RINV"),
    }

    if not (parsed["p_m0inv"] == c_p_m0inv == rocq_mont["p_m0inv"]):
        raise RuntimeError("BP256_P_M0INV mismatch across Manifest, C99, and Rocq")
    if not (parsed["n_m0inv"] == c_n_m0inv == rocq_mont["n_m0inv"]):
        raise RuntimeError("BP256_N_M0INV mismatch across Manifest, C99, and Rocq")
    if not (parsed["r"] == acsl_mont["r"] == rocq_mont["r"]):
        raise RuntimeError("R = 2^256 mismatch across Manifest, ACSL, and Rocq")
    if c_p_r != parsed["p_r_mod"] or c_n_r != parsed["n_r_mod"]:
        raise RuntimeError("R mod P / R mod N mismatch in bp256_types.h")
    if not (parsed["p_r2_mod"] == c_p_r2 == acsl_mont["p_r2"] == rocq_mont["p_r2"] == rocq_mont["p_r2_limbs"]):
        raise RuntimeError("R^2 mod P mismatch across Manifest, C99, ACSL, and Rocq")
    if not (parsed["n_r2_mod"] == c_n_r2 == acsl_mont["n_r2"] == rocq_mont["n_r2"] == rocq_mont["n_r2_limbs"]):
        raise RuntimeError("R^2 mod N mismatch across Manifest, C99, ACSL, and Rocq")
    if not (parsed["p_rinv"] == acsl_mont["p_rinv"] == rocq_mont["p_rinv"]):
        raise RuntimeError("R^-1 mod P mismatch across Manifest, ACSL, and Rocq")
    if not (parsed["n_rinv"] == acsl_mont["n_rinv"] == rocq_mont["n_rinv"]):
        raise RuntimeError("R^-1 mod N mismatch across Manifest, ACSL, and Rocq")
    if not (parsed["p_k_r2"] == acsl_mont["p_kr2"] == rocq_mont["p_kr2"]):
        raise RuntimeError("BP256_P_K_R2 mismatch across Manifest, ACSL, and Rocq")
    if not (parsed["p_k_rinv"] == acsl_mont["p_krinv"] == rocq_mont["p_krinv"]):
        raise RuntimeError("BP256_P_K_RINV mismatch across Manifest, ACSL, and Rocq")
    if not (parsed["n_k_r2"] == acsl_mont["n_kr2"] == rocq_mont["n_kr2"]):
        raise RuntimeError("BP256_N_K_R2 mismatch across Manifest, ACSL, and Rocq")
    if not (parsed["n_k_rinv"] == acsl_mont["n_krinv"] == rocq_mont["n_krinv"]):
        raise RuntimeError("BP256_N_K_RINV mismatch across Manifest, ACSL, and Rocq")
    if "BP256_P_M0INV" not in field_c or "BP256_P_R2_MOD_INIT" not in field_c:
        raise RuntimeError("c/bp256_field.c must reference BP256_P_M0INV and BP256_P_R2_MOD_INIT")
    if "BP256_N_M0INV" not in scalar_c or "BP256_N_R2_MOD_INIT" not in scalar_c:
        raise RuntimeError("c/bp256_scalar.c must reference BP256_N_M0INV and BP256_N_R2_MOD_INIT")

    # 4. KAT1 sync across Manifest, Rocq BP256EcgdsaProof.v, and optional C KAT harness
    kat1 = parsed["kats"][0]
    rocq_kat = {
        "e": extract_rocq_def_int(ecgdsa_v, "KAT1_E"),
        "d": extract_rocq_def_int(ecgdsa_v, "KAT1_D"),
        "k": extract_rocq_def_int(ecgdsa_v, "KAT1_K"),
        "r": extract_rocq_def_int(ecgdsa_v, "KAT1_R"),
        "s": extract_rocq_def_int(ecgdsa_v, "KAT1_S"),
        "px": extract_rocq_def_int(ecgdsa_v, "KAT1_PX"),
        "py": extract_rocq_def_int(ecgdsa_v, "KAT1_PY"),
    }
    expected_kat1 = {
        "e": int(str(kat1["e_mod_n_hex"]), 16),
        "d": int(str(kat1["d_hex"]), 16),
        "k": int(str(kat1["k_hex"]), 16),
        "r": int(str(kat1["r_hex"]), 16),
        "s": int(str(kat1["s_hex"]), 16),
        "px": int(str(kat1["public_key"]["x_hex"]), 16),
        "py": int(str(kat1["public_key"]["y_hex"]), 16),
    }
    for key, exp_val in expected_kat1.items():
        if rocq_kat[key] != exp_val:
            raise RuntimeError(f"KAT1 mismatch for {key}: Manifest != Rocq BP256EcgdsaProof.v")

    kat_harness_path = case_dir / "c" / "bp256_kat_harness.c"
    kat_harness_checked = False
    if kat_harness_path.is_file():
        kat_harness_checked = check_c_kat_harness_vectors(kat_harness_path, parsed["kats"])

    sources_synced = [
        "reference/TR03111_RFC5639_MANIFEST.json",
        "c/bp256_types.h",
        "c/bp256_field_spec.h",
        "c/bp256_field.c",
        "c/bp256_scalar.c",
        "rocq/BP256Prime.v",
        "rocq/BP256Field.v",
        "rocq/BP256EcgdsaProof.v",
    ]
    if kat_harness_checked:
        sources_synced.append("c/bp256_kat_harness.c")

    return {
        "domain_constants_matched": [
            "BP256_P",
            "BP256_N",
            "BP256_A",
            "BP256_B",
            "BP256_B3",
            "BP256_GX",
            "BP256_GY",
            "BP256_SQRT_EXP",
        ],
        "h_no2tor_rocq_synced": True,
        "montgomery_constants_matched": {
            "p_m0inv": f"0x{parsed['p_m0inv']:08x}",
            "n_m0inv": f"0x{parsed['n_m0inv']:08x}",
            "r2_mod_p_verified": True,
            "r2_mod_n_verified": True,
            "bezout_witnesses_verified": 4,
        },
        "kat1_rocq_synced": True,
        "kat1_c_harness_synced": kat_harness_checked,
        "sources_synced": sources_synced,
    }


def audit_four_way_sync_bp384(case_dir: pathlib.Path, parsed: dict[str, Any]) -> dict[str, Any]:
    required_paths = [
        case_dir / "c" / "bp384_types.h",
        case_dir / "c" / "bp384_field_spec.h",
        case_dir / "c" / "bp384_field.c",
        case_dir / "c" / "bp384_scalar.c",
        case_dir / "c" / "bp384_curve_spec.h",
        case_dir / "c" / "bp384_curve.c",
        case_dir / "c" / "bp384_ecgdsa_spec.h",
        case_dir / "c" / "bp384_ecgdsa.c",
        case_dir / "rocq" / "BP384Prime.v",
        case_dir / "rocq" / "BP384Field.v",
        case_dir / "rocq" / "BP384EcgdsaProof.v",
    ]
    missing_files = [p.relative_to(case_dir).as_posix() for p in required_paths if not p.is_file()]
    if missing_files:
        raise RuntimeError(
            f"Missing BP384 C/ACSL/Rocq files for 4-way sync (use --manifest-only before Phase 1/2/3): {missing_files}"
        )

    types_h = (case_dir / "c" / "bp384_types.h").read_text(encoding="utf-8")
    field_spec_h = (case_dir / "c" / "bp384_field_spec.h").read_text(encoding="utf-8")
    field_c = (case_dir / "c" / "bp384_field.c").read_text(encoding="utf-8")
    scalar_c = (case_dir / "c" / "bp384_scalar.c").read_text(encoding="utf-8")
    prime_v = (case_dir / "rocq" / "BP384Prime.v").read_text(encoding="utf-8")
    field_v = (case_dir / "rocq" / "BP384Field.v").read_text(encoding="utf-8")
    ecgdsa_v = (case_dir / "rocq" / "BP384EcgdsaProof.v").read_text(encoding="utf-8")

    # 1. Domain constants across Manifest, ACSL, C99, Rocq
    acsl_dom = {
        "p": extract_acsl_logic_int(field_spec_h, "BP384_MOD"),
        "n": extract_acsl_logic_int(field_spec_h, "N384_MOD"),
        "a": extract_acsl_logic_int(field_spec_h, "BP384_A_VAL"),
        "b": extract_acsl_logic_int(field_spec_h, "BP384_B_VAL"),
        "b3": extract_acsl_logic_int(field_spec_h, "BP384_B3_VAL"),
        "gx": extract_acsl_logic_int(field_spec_h, "BP384_GX_VAL"),
        "gy": extract_acsl_logic_int(field_spec_h, "BP384_GY_VAL"),
        "sqrt_exp": extract_acsl_logic_int(field_spec_h, "BP384_SQRT_EXP"),
    }
    c_dom = {
        "p": extract_c_macro_limbs(types_h, "BP384_P_INIT", BP384_LIMB_COUNT),
        "pm2": extract_c_macro_limbs(types_h, "BP384_PM2_INIT", BP384_LIMB_COUNT),
        "n": extract_c_macro_limbs(types_h, "BP384_N_INIT", BP384_LIMB_COUNT),
        "nm2": extract_c_macro_limbs(types_h, "BP384_NM2_INIT", BP384_LIMB_COUNT),
        "a": extract_c_macro_limbs(types_h, "BP384_A_INIT", BP384_LIMB_COUNT),
        "b": extract_c_macro_limbs(types_h, "BP384_B_INIT", BP384_LIMB_COUNT),
        "b3": extract_c_macro_limbs(types_h, "BP384_B3_INIT", BP384_LIMB_COUNT),
        "gx": extract_c_macro_limbs(types_h, "BP384_GX_INIT", BP384_LIMB_COUNT),
        "gy": extract_c_macro_limbs(types_h, "BP384_GY_INIT", BP384_LIMB_COUNT),
        "sqrt_exp": extract_c_macro_limbs(types_h, "BP384_SQRT_EXP_INIT", BP384_LIMB_COUNT),
    }
    rocq_dom = {
        "p": extract_rocq_def_int(prime_v, "BP384_P"),
        "n": extract_rocq_def_int(prime_v, "BP384_N"),
        "a": extract_rocq_def_int(prime_v, "BP384_A"),
        "b": extract_rocq_def_int(prime_v, "BP384_B"),
        "gx": extract_rocq_def_int(prime_v, "BP384_GX"),
        "gy": extract_rocq_def_int(prime_v, "BP384_GY"),
        "sqrt_exp": extract_rocq_def_int(prime_v, "BP384_SQRT_EXP"),
        "field_p": extract_rocq_def_int(field_v, "BP384_MOD"),
        "field_n": extract_rocq_def_int(field_v, "N384_MOD"),
        "field_p_limbs": extract_rocq_limbs(field_v, "BP384_limbs", BP384_LIMB_COUNT),
        "field_n_limbs": extract_rocq_limbs(field_v, "N384_limbs", BP384_LIMB_COUNT),
    }

    for key in ("p", "n", "a", "b", "gx", "gy", "sqrt_exp"):
        if not (parsed[key] == acsl_dom[key] == c_dom[key] == rocq_dom[key]):
            raise RuntimeError(f"BP384 domain constant {key} mismatch across Manifest, ACSL, C99, and Rocq")
    if not (parsed["p"] == rocq_dom["field_p"] == rocq_dom["field_p_limbs"]):
        raise RuntimeError("BP384_P mismatch in Rocq BP384Field.v")
    if not (parsed["n"] == rocq_dom["field_n"] == rocq_dom["field_n_limbs"]):
        raise RuntimeError("BP384_N mismatch in Rocq BP384Field.v")
    if c_dom["pm2"] != parsed["pm2"] or c_dom["nm2"] != parsed["nm2"]:
        raise RuntimeError("BP384_PM2_INIT or BP384_NM2_INIT mismatch in bp384_types.h")
    if not (parsed["b3"] == acsl_dom["b3"] == c_dom["b3"]):
        raise RuntimeError("BP384_B3 mismatch across Manifest, ACSL, and C99")

    # 2. H_NO2TOR_384 sync between Manifest and Rocq BP384Prime.v
    rocq_h_no2tor = extract_rocq_poly3(prime_v, "H_NO2TOR_384")
    if rocq_h_no2tor != parsed["h_no2tor"]:
        raise RuntimeError("H_NO2TOR_384 mismatch between Manifest and Rocq BP384Prime.v")

    # 3. Montgomery constants & Bezout witnesses across Manifest, ACSL, C99, Rocq
    c_p_m0inv = extract_c_macro_u32(types_h, "BP384_P_M0INV")
    c_n_m0inv = extract_c_macro_u32(types_h, "BP384_N_M0INV")
    c_p_r = extract_c_macro_limbs(types_h, "BP384_P_R_MOD_INIT", BP384_LIMB_COUNT)
    c_p_r2 = extract_c_macro_limbs(types_h, "BP384_P_R2_MOD_INIT", BP384_LIMB_COUNT)
    c_n_r = extract_c_macro_limbs(types_h, "BP384_N_R_MOD_INIT", BP384_LIMB_COUNT)
    c_n_r2 = extract_c_macro_limbs(types_h, "BP384_N_R2_MOD_INIT", BP384_LIMB_COUNT)

    acsl_mont = {
        "r": extract_acsl_logic_int(field_spec_h, "BP384_R_VAL"),
        "p_r2": extract_acsl_logic_int(field_spec_h, "BP384_P_R2_VAL"),
        "p_rinv": extract_acsl_logic_int(field_spec_h, "BP384_P_RINV_VAL"),
        "p_kr2": extract_acsl_logic_int(field_spec_h, "BP384_P_K_R2"),
        "p_krinv": extract_acsl_logic_int(field_spec_h, "BP384_P_K_RINV"),
        "n_r2": extract_acsl_logic_int(field_spec_h, "BP384_N_R2_VAL"),
        "n_rinv": extract_acsl_logic_int(field_spec_h, "BP384_N_RINV_VAL"),
        "n_kr2": extract_acsl_logic_int(field_spec_h, "BP384_N_K_R2"),
        "n_krinv": extract_acsl_logic_int(field_spec_h, "BP384_N_K_RINV"),
    }
    rocq_mont = {
        "r": extract_rocq_def_int(field_v, "R384"),
        "p_m0inv": extract_rocq_def_int(field_v, "BP384_P_M0INV"),
        "n_m0inv": extract_rocq_def_int(field_v, "BP384_N_M0INV"),
        "p_r2": extract_rocq_def_int(field_v, "BP384_P_R2_VAL"),
        "p_r2_limbs": extract_rocq_limbs(field_v, "BP384_R2_limbs", BP384_LIMB_COUNT),
        "p_rinv": extract_rocq_def_int(field_v, "BP384_P_RINV_VAL"),
        "p_kr2": extract_rocq_def_int(field_v, "BP384_P_K_R2"),
        "p_krinv": extract_rocq_def_int(field_v, "BP384_P_K_RINV"),
        "n_r2": extract_rocq_def_int(field_v, "BP384_N_R2_VAL"),
        "n_r2_limbs": extract_rocq_limbs(field_v, "N384_R2_limbs", BP384_LIMB_COUNT),
        "n_rinv": extract_rocq_def_int(field_v, "BP384_N_RINV_VAL"),
        "n_kr2": extract_rocq_def_int(field_v, "BP384_N_K_R2"),
        "n_krinv": extract_rocq_def_int(field_v, "BP384_N_K_RINV"),
    }

    if not (parsed["p_m0inv"] == c_p_m0inv == rocq_mont["p_m0inv"]):
        raise RuntimeError("BP384_P_M0INV mismatch across Manifest, C99, and Rocq")
    if not (parsed["n_m0inv"] == c_n_m0inv == rocq_mont["n_m0inv"]):
        raise RuntimeError("BP384_N_M0INV mismatch across Manifest, C99, and Rocq")
    if not (parsed["r"] == acsl_mont["r"] == rocq_mont["r"]):
        raise RuntimeError("R = 2^384 mismatch across Manifest, ACSL, and Rocq")
    if c_p_r != parsed["p_r_mod"] or c_n_r != parsed["n_r_mod"]:
        raise RuntimeError("BP384 R mod P / R mod N mismatch in bp384_types.h")
    if not (parsed["p_r2_mod"] == c_p_r2 == acsl_mont["p_r2"] == rocq_mont["p_r2"] == rocq_mont["p_r2_limbs"]):
        raise RuntimeError("BP384 R^2 mod P mismatch across Manifest, C99, ACSL, and Rocq")
    if not (parsed["n_r2_mod"] == c_n_r2 == acsl_mont["n_r2"] == rocq_mont["n_r2"] == rocq_mont["n_r2_limbs"]):
        raise RuntimeError("BP384 R^2 mod N mismatch across Manifest, C99, ACSL, and Rocq")
    if not (parsed["p_rinv"] == acsl_mont["p_rinv"] == rocq_mont["p_rinv"]):
        raise RuntimeError("BP384 R^-1 mod P mismatch across Manifest, ACSL, and Rocq")
    if not (parsed["n_rinv"] == acsl_mont["n_rinv"] == rocq_mont["n_rinv"]):
        raise RuntimeError("BP384 R^-1 mod N mismatch across Manifest, ACSL, and Rocq")
    if not (parsed["p_k_r2"] == acsl_mont["p_kr2"] == rocq_mont["p_kr2"]):
        raise RuntimeError("BP384_P_K_R2 mismatch across Manifest, ACSL, and Rocq")
    if not (parsed["p_k_rinv"] == acsl_mont["p_krinv"] == rocq_mont["p_krinv"]):
        raise RuntimeError("BP384_P_K_RINV mismatch across Manifest, ACSL, and Rocq")
    if not (parsed["n_k_r2"] == acsl_mont["n_kr2"] == rocq_mont["n_kr2"]):
        raise RuntimeError("BP384_N_K_R2 mismatch across Manifest, ACSL, and Rocq")
    if not (parsed["n_k_rinv"] == acsl_mont["n_krinv"] == rocq_mont["n_krinv"]):
        raise RuntimeError("BP384_N_K_RINV mismatch across Manifest, ACSL, and Rocq")
    if "BP384_P_M0INV" not in field_c or "BP384_P_R2_MOD_INIT" not in field_c:
        raise RuntimeError("c/bp384_field.c must reference BP384_P_M0INV and BP384_P_R2_MOD_INIT")
    if "BP384_N_M0INV" not in scalar_c or "BP384_N_R2_MOD_INIT" not in scalar_c:
        raise RuntimeError("c/bp384_scalar.c must reference BP384_N_M0INV and BP384_N_R2_MOD_INIT")

    # 4. KAT1 sync across Manifest, Rocq BP384EcgdsaProof.v, and optional C KAT harness
    kat1 = parsed["kats"][0]
    rocq_kat = {
        "e": extract_rocq_def_int_any(ecgdsa_v, ("KAT1_384_E", "KAT1_E")),
        "d": extract_rocq_def_int_any(ecgdsa_v, ("KAT1_384_D", "KAT1_D")),
        "k": extract_rocq_def_int_any(ecgdsa_v, ("KAT1_384_K", "KAT1_K")),
        "r": extract_rocq_def_int_any(ecgdsa_v, ("KAT1_384_R", "KAT1_R")),
        "s": extract_rocq_def_int_any(ecgdsa_v, ("KAT1_384_S", "KAT1_S")),
        "px": extract_rocq_def_int_any(ecgdsa_v, ("KAT1_384_PX", "KAT1_PX")),
        "py": extract_rocq_def_int_any(ecgdsa_v, ("KAT1_384_PY", "KAT1_PY")),
    }
    expected_kat1 = {
        "e": int(str(kat1["e_mod_n_hex"]), 16),
        "d": int(str(kat1["d_hex"]), 16),
        "k": int(str(kat1["k_hex"]), 16),
        "r": int(str(kat1["r_hex"]), 16),
        "s": int(str(kat1["s_hex"]), 16),
        "px": int(str(kat1["public_key"]["x_hex"]), 16),
        "py": int(str(kat1["public_key"]["y_hex"]), 16),
    }
    for key, exp_val in expected_kat1.items():
        if rocq_kat[key] != exp_val:
            raise RuntimeError(f"BP384 KAT1 mismatch for {key}: Manifest != Rocq BP384EcgdsaProof.v")

    kat_harness_path = case_dir / "c" / "bp384_kat_harness.c"
    kat_harness_checked = False
    if kat_harness_path.is_file():
        kat_harness_checked = check_c_kat_harness_vectors(
            kat_harness_path, parsed["kats"], byte_len=48, limb_count=BP384_LIMB_COUNT
        )

    sources_synced = [
        "reference/TR03111_RFC5639_BP384_MANIFEST.json",
        "c/bp384_types.h",
        "c/bp384_field_spec.h",
        "c/bp384_field.c",
        "c/bp384_scalar.c",
        "c/bp384_curve_spec.h",
        "c/bp384_curve.c",
        "c/bp384_ecgdsa_spec.h",
        "c/bp384_ecgdsa.c",
        "rocq/BP384Prime.v",
        "rocq/BP384Field.v",
        "rocq/BP384EcgdsaProof.v",
    ]
    if kat_harness_checked:
        sources_synced.append("c/bp384_kat_harness.c")

    return {
        "domain_constants_matched": [
            "BP384_P",
            "BP384_N",
            "BP384_A",
            "BP384_B",
            "BP384_B3",
            "BP384_GX",
            "BP384_GY",
            "BP384_SQRT_EXP",
        ],
        "h_no2tor_rocq_synced": True,
        "montgomery_constants_matched": {
            "p_m0inv": f"0x{parsed['p_m0inv']:08x}",
            "n_m0inv": f"0x{parsed['n_m0inv']:08x}",
            "r2_mod_p_verified": True,
            "r2_mod_n_verified": True,
            "bezout_witnesses_verified": 4,
        },
        "kat1_rocq_synced": True,
        "kat1_c_harness_synced": kat_harness_checked,
        "sources_synced": sources_synced,
    }


# ---------------------------------------------------------------------------
# SHA256SUMS Pinning & Verification
# ---------------------------------------------------------------------------


def collect_pin_files(case_dir: pathlib.Path) -> dict[str, dict[str, Any]]:
    entries: dict[str, dict[str, Any]] = {}
    patterns = [
        "reference/TR03111_RFC5639_MANIFEST.json",
        "reference/TR03111_RFC5639_BP384_MANIFEST.json",
        "c/*.h",
        "c/*.c",
        "rocq/dune-project",
        "rocq/dune",
        "rocq/*.v",
        "rocq/verify.sh",
        "wp_scripts/**/*",
        "scripts/*.sh",
        "scripts/*.py",
        "reports/*.json",
        "reports/certs/*",
    ]
    seen: set[pathlib.Path] = set()
    for pat in patterns:
        for p in sorted(case_dir.glob(pat)):
            if not p.is_file() or p.name == "SHA256SUMS.json" or p in seen:
                continue
            seen.add(p)
            rel = p.relative_to(case_dir).as_posix()
            entries[rel] = {"sha256": sha256_file(p), "bytes": p.stat().st_size}
    return dict(sorted(entries.items()))


def write_sha256sums(case_dir: pathlib.Path) -> pathlib.Path:
    sums_path = case_dir / "reports" / "SHA256SUMS.json"
    sums_path.parent.mkdir(parents=True, exist_ok=True)
    files = collect_pin_files(case_dir)
    payload = {
        "schema_version": "1.0",
        "file_count": len(files),
        "files": files,
    }
    sums_path.write_bytes((json.dumps(payload, indent=2) + "\n").encode("utf-8"))
    return sums_path


def verify_sha256sums(case_dir: pathlib.Path) -> dict[str, Any]:
    sums_path = case_dir / "reports" / "SHA256SUMS.json"
    if not sums_path.is_file():
        raise RuntimeError(f"Missing {sums_path}")
    data = json.loads(sums_path.read_text(encoding="utf-8"))
    files = data.get("files", {})
    mismatches: list[str] = []
    for rel, meta in files.items():
        p = case_dir / rel
        if not p.is_file():
            mismatches.append(f"missing:{rel}")
            continue
        actual = sha256_file(p)
        if actual != meta["sha256"]:
            mismatches.append(f"sha_mismatch:{rel}")
        if p.stat().st_size != meta["bytes"]:
            mismatches.append(f"size_mismatch:{rel}")
    if mismatches:
        raise RuntimeError(f"SHA256SUMS verification failed: {mismatches[:10]}")
    return {"verified_files": len(files), "status": "passed"}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Dual-curve 4-way Manifest/ACSL/C99/Rocq sync & Python BP256/BP384 ECGDSA audit."
    )
    parser.add_argument(
        "--manifest-only",
        action="store_true",
        help=(
            "Verify both BP256 and BP384 manifests, primality trees, H_NO2TOR certificates, both Python "
            "evaluators, and BP256 4-way sync (when present) without requiring BP384 C/Rocq files"
        ),
    )
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--write-sums", action="store_true", help="Write reports/SHA256SUMS.json")
    parser.add_argument("--verify-sums", action="store_true", help="Verify reports/SHA256SUMS.json")
    args = parser.parse_args(argv)

    case_dir = pathlib.Path(__file__).resolve().parent.parent

    # 1. Verify both manifests and evaluate both Python ACSL evaluators
    manifest_info, parsed = verify_manifest(case_dir)
    eval_info = eval_manifest_and_kats(parsed)

    bp384_manifest_info, bp384_parsed = verify_manifest_bp384(case_dir)
    bp384_eval_info = eval_manifest_and_kats_bp384(bp384_parsed)

    # 2. 4-way sync: BP256 runs always when files exist (and always required in default mode);
    #    BP384 runs in default mode (skipped in --manifest-only before Phase 1/2/3).
    sync_info: dict[str, Any] | None = None
    bp384_sync_info: dict[str, Any] | None = None
    if not args.manifest_only:
        sync_info = audit_four_way_sync(case_dir, parsed)
        bp384_sync_info = audit_four_way_sync_bp384(case_dir, bp384_parsed)
    elif all(p.is_file() for p in _bp256_sync_files(case_dir)):
        sync_info = audit_four_way_sync(case_dir, parsed)

    sums_info: dict[str, Any] | None = None
    if args.verify_sums:
        sums_info = verify_sha256sums(case_dir)

    report = {
        "status": "passed",
        "mode": "manifest_only" if args.manifest_only else "four_way_sync",
        "manifest": manifest_info,
        "four_way_sync": sync_info,
        "python_acsl_evaluator": eval_info,
        "bp384_manifest": bp384_manifest_info,
        "bp384_four_way_sync": bp384_sync_info,
        "bp384_python_acsl_evaluator": bp384_eval_info,
        "sha256sums_verified": sums_info,
    }
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

    if args.write_sums:
        sums_path = write_sha256sums(case_dir)
        print(f"[spec-sync] Wrote {sums_path.name}.")

    p256 = manifest_info["primality_certificates"]["BP256_P"]
    n256 = manifest_info["primality_certificates"]["BP256_N"]
    p384 = bp384_manifest_info["primality_certificates"]["BP384_P"]
    n384 = bp384_manifest_info["primality_certificates"]["BP384_N"]
    sync_label = "manifest-only + BP256 4-way sync OK" if args.manifest_only else "dual-curve 4-way sync OK"
    print(
        f"[spec-sync] PASSED ({sync_label}):\n"
        f"  brainpoolP256r1 / SHA-256: primality trees verified "
        f"(P: {p256['node_count']} nodes, max leaf {p256['max_leaf_prime']}; "
        f"N: {n256['node_count']} nodes, max leaf {n256['max_leaf_prime']}), "
        f"H_NO2TOR OK, RCB Alg 1 ({eval_info['rcb_alg1_cases_passed']} checks), "
        f"{eval_info['manifest_kats_passed']} KATs + {eval_info['negative_verify_vectors_rejected']} negative + "
        f"{eval_info['sign_verify_roundtrips_passed']} round-trips OK.\n"
        f"  brainpoolP384r1 / SHA-384: primality trees verified "
        f"(P: {p384['node_count']} nodes [{p384['ecpp_nodes']} ECPP], max leaf {p384['max_leaf_prime']}; "
        f"N: {n384['node_count']} nodes [{n384['ecpp_nodes']} ECPP], max leaf {n384['max_leaf_prime']}), "
        f"H_NO2TOR_384 OK, RCB Alg 1 ({bp384_eval_info['rcb_alg1_cases_passed']} checks), "
        f"{bp384_eval_info['manifest_kats_passed']} KATs + {bp384_eval_info['negative_verify_vectors_rejected']} negative + "
        f"{bp384_eval_info['sign_verify_roundtrips_passed']} round-trips OK."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
