#!/usr/bin/env python3
"""Independent specification-sync auditor and zero-dependency pure-Python
ITU-T X.690 DER + RFC 5280 X.509v3 / X.509v2 CRL + NIST P-384 ECDSA / SHA-384
evaluator for Case Study #12: ANSSI x509-parser Certification.

Audits:
  1. Upstream provenance manifest (reference/ANSSI_X509_MANIFEST.json):
     - Exact ANSSI-FR/x509-parser commit pin (6f3bae3c52989180df6af46da1acb0329315b82a)
     - Byte-for-byte SHA-256/size/line verification of reference/LICENSE and
       existence/LF-only/baseline provenance audit of all 11 staged upstream
       c/x509-*.{c,h} files (19,953 baseline LOC) with Frama-C 35.0 hardening
       diffs tracked against reference/UPSTREAM_HARDENING_DIFF.md.
     - SHA-256 and byte-size pins for all read-only sibling files in
       p384-case-study/ and sha3-kdf-case-study/ (c/*.[ch] and reference/*MANIFEST*.json).
  2. Independent pure-Python evaluator (stdlib only):
     - ITU-T X.690 strict DER primitives (get_length, parse_id_len, parse_integer,
       parse_non_negative_integer, parse_boolean, parse_null, bufs_differ,
       time_components_to_comparable_u64)
     - RFC 5280 X.509v3 certificate parser matching cert_parsing_ctx offsets/lengths
     - RFC 5280 X.509v2 CRL parser matching crl_parsing_ctx offsets/lengths
     - Relaxed streaming wrappers (parse_x509_cert_relaxed, parse_x509_crl_relaxed)
       and NULL/zero-length defensive contracts
     - Pure-Python NIST P-384 ECDSA / SHA-384 and NIST P-256 ECDSA / SHA-256
       cryptographic signature verification on all signed certs and CRLs
     - Direct evaluation of all 33 curated manifest vectors across 5 groups.
  3. 4-way constant, OID, and byte-vector sync across reference/ANSSI_X509_MANIFEST.json,
     c/x509-*.{c,h}, c/anssi_x509_kat_harness.c, c/anssi_x509_certc_harness.c,
     and rocq/{DerCodecSpec,X509GrammarSpec,NegativeWitnesses}.v, plus closed
     ACSL / Rocq / Markdown / LF / emoji hygiene audits.
  4. Computation and verification of reports/SHA256SUMS.json (--write-sums / --verify-sums).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
from typing import Any

# ---------------------------------------------------------------------------
# Locked Upstream Provenance, ASN.1/X.509 Constants, and Vector Counts
# ---------------------------------------------------------------------------

EXPECTED_UPSTREAM_COMMIT = "6f3bae3c52989180df6af46da1acb0329315b82a"
EXPECTED_UPSTREAM_SRC_FILES = 11
EXPECTED_UPSTREAM_SRC_LINES = 19953
EXPECTED_LINKED_SIBLING_FILES = 19
EXPECTED_LINKED_SIBLING_MANIFESTS = 3

EXPECTED_VECTOR_COUNTS: dict[str, int] = {
    "der_primitives": 12,
    "x509_certs_valid": 4,
    "x509_certs_invalid": 8,
    "x509_crls": 5,
    "relaxed_stream_and_null": 4,
}
EXPECTED_TOTAL_VECTORS = sum(EXPECTED_VECTOR_COUNTS.values())

# Tag classes (x509-common.h)
CLASS_UNIVERSAL = 0x00
CLASS_APPLICATION = 0x01
CLASS_CONTEXT_SPECIFIC = 0x02
CLASS_PRIVATE = 0x03

# ASN.1 universal types (x509-common.h)
ASN1_TYPE_BOOLEAN = 0x01
ASN1_TYPE_INTEGER = 0x02
ASN1_TYPE_BIT_STRING = 0x03
ASN1_TYPE_OCTET_STRING = 0x04
ASN1_TYPE_NULL = 0x05
ASN1_TYPE_OID = 0x06
ASN1_TYPE_ENUMERATED = 0x0A
ASN1_TYPE_SEQUENCE = 0x10
ASN1_TYPE_SET = 0x11
ASN1_TYPE_PRINTABLESTRING = 0x13
ASN1_TYPE_T61STRING = 0x14
ASN1_TYPE_IA5STRING = 0x16
ASN1_TYPE_UTCTIME = 0x17
ASN1_TYPE_GENERALIZEDTIME = 0x18

# Algorithm enum IDs (x509-common.h)
HASH_ALG_SHA256 = 11
HASH_ALG_SHA384 = 12
HASH_ALG_SHA512 = 13

SIG_ALG_ED25519 = 4
SIG_ALG_ECDSA = 12

SPKI_ALG_ECPUBKEY = 1
SPKI_ALG_ED25519 = 2

CURVE_SECP256R1 = 12
CURVE_SECP384R1 = 13

LOCKED_C_ENUMS: dict[str, int] = {
    "CLASS_UNIVERSAL": CLASS_UNIVERSAL,
    "CLASS_APPLICATION": CLASS_APPLICATION,
    "CLASS_CONTEXT_SPECIFIC": CLASS_CONTEXT_SPECIFIC,
    "CLASS_PRIVATE": CLASS_PRIVATE,
    "ASN1_TYPE_BOOLEAN": ASN1_TYPE_BOOLEAN,
    "ASN1_TYPE_INTEGER": ASN1_TYPE_INTEGER,
    "ASN1_TYPE_BIT_STRING": ASN1_TYPE_BIT_STRING,
    "ASN1_TYPE_OCTET_STRING": ASN1_TYPE_OCTET_STRING,
    "ASN1_TYPE_NULL": ASN1_TYPE_NULL,
    "ASN1_TYPE_OID": ASN1_TYPE_OID,
    "ASN1_TYPE_SEQUENCE": ASN1_TYPE_SEQUENCE,
    "ASN1_TYPE_SET": ASN1_TYPE_SET,
    "ASN1_TYPE_UTCTime": ASN1_TYPE_UTCTIME,
    "ASN1_TYPE_GeneralizedTime": ASN1_TYPE_GENERALIZEDTIME,
    "HASH_ALG_SHA256": HASH_ALG_SHA256,
    "HASH_ALG_SHA384": HASH_ALG_SHA384,
    "HASH_ALG_SHA512": HASH_ALG_SHA512,
    "SIG_ALG_ED25519": SIG_ALG_ED25519,
    "SIG_ALG_ECDSA": SIG_ALG_ECDSA,
    "SPKI_ALG_ECPUBKEY": SPKI_ALG_ECPUBKEY,
    "SPKI_ALG_ED25519": SPKI_ALG_ED25519,
    "CURVE_SECP256R1": CURVE_SECP256R1,
    "CURVE_SECP384R1": CURVE_SECP384R1,
}

LOCKED_DER_OIDS: dict[str, bytes] = {
    "oid_sha384": bytes([0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02]),
    "oid_secp384r1": bytes([0x06, 0x05, 0x2B, 0x81, 0x04, 0x00, 0x22]),
    "oid_secp256r1": bytes([0x06, 0x08, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07]),
    "oid_ecdsa_sha384": bytes([0x06, 0x08, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x04, 0x03, 0x03]),
    "oid_ecdsa_sha256": bytes([0x06, 0x08, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x04, 0x03, 0x02]),
    "oid_ed25519": bytes([0x06, 0x03, 0x2B, 0x65, 0x70]),
    "oid_ec_pubkey": bytes([0x06, 0x07, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01]),
}

ROCQ_ENUM_NAME_OVERRIDES: dict[str, str] = {
    "ASN1_TYPE_UTCTime": "ASN1_TYPE_UTCTIME",
    "ASN1_TYPE_GeneralizedTime": "ASN1_TYPE_GENERALIZEDTIME",
}

KAT_HEX_TO_MANIFEST_ID: dict[str, str] = {
    "HEX_CERT_P384_CA": "cert_valid_ecdsa_p384_sha384_ca",
    "HEX_CERT_P384_LEAF": "cert_valid_ecdsa_p384_sha384_leaf",
    "HEX_CERT_P256": "cert_valid_ecdsa_p256_sha256",
    "HEX_CERT_ED25519": "cert_valid_ed25519",
    "HEX_CERT_INV_TRAILING": "cert_invalid_trailing_bytes",
    "HEX_CERT_INV_VERSION_V2": "cert_invalid_version_v2",
    "HEX_CERT_INV_SIGALG_MISMATCH": "cert_invalid_sigalg_mismatch",
    "HEX_CERT_INV_INDEF_LEN": "cert_invalid_indefinite_length",
    "HEX_CERT_INV_NONMIN_LEN": "cert_invalid_nonminimal_length",
    "HEX_CERT_INV_TRUNCATED": "cert_invalid_truncated",
    "HEX_CERT_INV_NONCANON_BOOL": "cert_invalid_noncanonical_boolean_ext",
    "HEX_CERT_INV_VALIDITY": "cert_invalid_notbefore_after_notafter",
    "HEX_CRL_VALID_WITH_REVOKED": "crl_valid_v2_p384_with_revoked",
    "HEX_CRL_VALID_NO_REVOKED": "crl_valid_v2_p384_no_revoked",
    "HEX_CRL_INV_TRAILING": "crl_invalid_trailing_bytes",
    "HEX_CRL_INV_SIGALG": "crl_invalid_sigalg_mismatch",
    "HEX_CRL_INV_VALIDITY": "crl_invalid_thisupdate_ge_nextupdate",
    "HEX_RELAXED_CERT": "relaxed_cert_with_trailing_bytes",
    "HEX_RELAXED_CRL": "relaxed_crl_with_trailing_bytes",
}

CERTC_VEC_TO_MANIFEST_ID: dict[str, str] = {
    "VEC_CERT_P384_CA": "cert_valid_ecdsa_p384_sha384_ca",
    "VEC_CERT_P384_LEAF": "cert_valid_ecdsa_p384_sha384_leaf",
    "VEC_CRL_P384_REVOKED": "crl_valid_v2_p384_with_revoked",
    "VEC_CRL_P384_NO_REVOKED": "crl_valid_v2_p384_no_revoked",
}

REQUIRED_TEMPORARY_LAXIST_MACROS: tuple[str, ...] = (
    "TEMPORARY_LAXIST_HANDLE_ALL_REMAINING_RDN_OIDS",
    "TEMPORARY_LAXIST_HANDLE_COMMON_UNSUPPORTED_EXT_OIDS",
    "TEMPORARY_LAXIST_HANDLE_ALL_REMAINING_EXT_OIDS",
    "TEMPORARY_LAXIST_RDN_UPPER_BOUND",
    "TEMPORARY_LAXIST_CA_WO_SKI",
    "TEMPORARY_LAXIST_EMAILADDRESS_WITH_UTF8_ENCODING",
    "TEMPORARY_LAXIST_DIRECTORY_STRING",
    "TEMPORARY_LAXIST_SERIAL_NEGATIVE",
    "TEMPORARY_LAXIST_SERIAL_LENGTH",
    "TEMPORARY_LAXIST_SERIAL_NULL",
    "TEMPORARY_LAXIST_CA_BASIC_CONSTRAINTS_BOOLEAN_EXPLICIT_FALSE",
    "TEMPORARY_LAXIST_EXTENSION_CRITICAL_FLAG_BOOLEAN_EXPLICIT_FALSE",
    "TEMPORARY_LAXIST_SKI_CRITICAL_FLAG_SET",
    "TEMPORARY_LAXIST_SERIAL_RDN_AS_IA5STRING",
    "TEMPORARY_LAXIST_RSA_PUBKEY_AND_SIG_NO_PARAMS_INSTEAD_OF_NULL",
    "TEMPORARY_LAXIST_ALLOW_MISSING_CRL_NEXT_UPDATE",
    "TEMPORARY_LAXIST_ALLOW_CRL_ENTRY_EXT_WITH_EMPTY_SEQ",
    "TEMPORARY_LAXIST_ALLOW_IDP_CRL_EXT_WITHOUT_CRITICAL_BIT_SET",
    "TEMPORARY_LAXIST_ALLOW_REVOKED_CERTS_LIST_EMPTY",
    "TEMPORARY_LAXIST_ALLOW_MISSING_AKI_OR_CRLNUM",
)

OID_EXT_SKI = bytes([0x06, 0x03, 0x55, 0x1D, 0x0E])
OID_EXT_KEY_USAGE = bytes([0x06, 0x03, 0x55, 0x1D, 0x0F])
OID_EXT_BASIC_CONSTRAINTS = bytes([0x06, 0x03, 0x55, 0x1D, 0x13])
OID_EXT_CRL_NUMBER = bytes([0x06, 0x03, 0x55, 0x1D, 0x14])
OID_EXT_AKI = bytes([0x06, 0x03, 0x55, 0x1D, 0x23])
OID_EXT_EKU = bytes([0x06, 0x03, 0x55, 0x1D, 0x25])

# NIST P-384 and P-256 Curve Constants
P384_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFFFF0000000000000000FFFFFFFF
P384_A = P384_P - 3
P384_B = 0xB3312FA7E23EE7E4988E056BE3F82D19181D9C6EFE8141120314088F5013875AC656398D8A2ED19D2A85C8EDD3EC2AEF
P384_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973
P384_GX = 0xAA87CA22BE8B05378EB1C71EF320AD746E1D3B628BA79B9859F741E082542A385502F25DBF55296C3A545E3872760AB7
P384_GY = 0x3617DE4A96262C6F5D9E98BF9292DC29F8F41DBD289A147CE9DA3113B5F0B8C00A60B1CE1D7E819D7A431D7C90EA0E5F

P256_P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
P256_A = P256_P - 3
P256_B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
P256_N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
P256_GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
P256_GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5

EMOJI_RE = re.compile("[\U0001f300-\U0001faff\U00002600-\U000027bf\U0001f1e6-\U0001f1ff\U0001f900-\U0001f9ff]")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Pure-Python ECDSA Verifier (NIST P-384 / SHA-384 & NIST P-256 / SHA-256)
# ---------------------------------------------------------------------------


def ec_is_on_curve(p: int, a: int, b: int, x: int, y: int) -> bool:
    if not (0 <= x < p and 0 <= y < p):
        return False
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_add(p: int, a: int, p1: tuple[int, int] | None, p2: tuple[int, int] | None) -> tuple[int, int] | None:
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(p: int, a: int, k: int, pt: tuple[int, int]) -> tuple[int, int] | None:
    res: tuple[int, int] | None = None
    addend: tuple[int, int] | None = pt
    while k > 0:
        if k & 1:
            res = ec_add(p, a, res, addend)
        addend = ec_add(p, a, addend, addend)
        k >>= 1
    return res


def ecdsa_verify_p384_sha384(tbs: bytes, pub_x: bytes, pub_y: bytes, r_bytes: bytes, s_bytes: bytes) -> bool:
    if len(pub_x) != 48 or len(pub_y) != 48:
        return False
    qx = int.from_bytes(pub_x, "big")
    qy = int.from_bytes(pub_y, "big")
    if not ec_is_on_curve(P384_P, P384_A, P384_B, qx, qy):
        return False
    r = int.from_bytes(r_bytes, "big")
    s = int.from_bytes(s_bytes, "big")
    if not (1 <= r < P384_N and 1 <= s < P384_N):
        return False
    digest = hashlib.sha384(tbs).digest()
    e = int.from_bytes(digest, "big") % P384_N
    s_inv = pow(s, -1, P384_N)
    u1 = (e * s_inv) % P384_N
    u2 = (r * s_inv) % P384_N
    pt = ec_add(
        P384_P,
        P384_A,
        ec_mul(P384_P, P384_A, u1, (P384_GX, P384_GY)),
        ec_mul(P384_P, P384_A, u2, (qx, qy)),
    )
    return pt is not None and (pt[0] % P384_N) == r


def ecdsa_verify_p256_sha256(tbs: bytes, pub_x: bytes, pub_y: bytes, r_bytes: bytes, s_bytes: bytes) -> bool:
    if len(pub_x) != 32 or len(pub_y) != 32:
        return False
    qx = int.from_bytes(pub_x, "big")
    qy = int.from_bytes(pub_y, "big")
    if not ec_is_on_curve(P256_P, P256_A, P256_B, qx, qy):
        return False
    r = int.from_bytes(r_bytes, "big")
    s = int.from_bytes(s_bytes, "big")
    if not (1 <= r < P256_N and 1 <= s < P256_N):
        return False
    digest = hashlib.sha256(tbs).digest()
    e = int.from_bytes(digest, "big") % P256_N
    s_inv = pow(s, -1, P256_N)
    u1 = (e * s_inv) % P256_N
    u2 = (r * s_inv) % P256_N
    pt = ec_add(
        P256_P,
        P256_A,
        ec_mul(P256_P, P256_A, u1, (P256_GX, P256_GY)),
        ec_mul(P256_P, P256_A, u2, (qx, qy)),
    )
    return pt is not None and (pt[0] % P256_N) == r


# ---------------------------------------------------------------------------
# Pure-Python ITU-T X.690 DER Primitives (matching ANSSI x509-common.c)
# ---------------------------------------------------------------------------


def py_bufs_differ(b1: bytes, b2: bytes, n: int) -> int:
    for i in range(n):
        if b1[i] != b2[i]:
            return 1
    return 0


def py_time_components_to_comparable_u64(year: int, month: int, day: int, hour: int, minute: int, sec: int) -> int:
    return sec + (minute << 8) + (hour << 16) + (day << 24) + (month << 32) + (year << 40)


def py_get_identifier(buf: bytes | None) -> tuple[int, int, int, int, int]:
    """Return (rc, cls, pc, tag_num, eaten)."""
    if buf is None or len(buf) == 0:
        return (-1, 0, 0, 0, 0)
    b0 = buf[0]
    cls = (b0 >> 6) & 0x03
    pc = (b0 >> 5) & 0x01
    tag = b0 & 0x1F
    eaten = 1
    if tag == 0x1F:
        rem = buf[1:5]
        if not rem:
            return (-1, 0, 0, 0, 0)
        t = 0
        found = False
        for i, byte in enumerate(rem):
            t = (t << 7) + (byte & 0x7F)
            if (byte & 0x80) == 0:
                eaten += i + 1
                found = True
                break
        if not found or t < 0x1F:
            return (-1, 0, 0, 0, 0)
        tag = t
    return (0, cls, pc, tag, eaten)


def py_get_length(buf: bytes | None) -> tuple[int, int, int]:
    """Strict ITU-T X.690 DER length parser matching ANSSI get_length().
    Returns (rc, adv_len, eaten)."""
    if buf is None or len(buf) == 0:
        return (-1, 0, 0)
    n = len(buf)
    b0 = buf[0]
    if (b0 & 0x80) == 0:
        val = b0 & 0x7F
        if val + 1 > n:
            return (-1, 0, 0)
        return (0, val, 1)
    if b0 == 0x80:
        return (-1, 0, 0)
    len_len = b0 & 0x7F
    if len_len == 0 or len_len > 4 or (len_len + 1) > n:
        return (-1, 0, 0)
    val = int.from_bytes(buf[1 : 1 + len_len], "big")
    min_allowed = {1: 0x80, 2: 0x100, 3: 0x10000, 4: 0x1000000}[len_len]
    if val < min_allowed:
        return (-1, 0, 0)
    rbytes = 1 + len_len
    if (n - rbytes) < val:
        return (-1, 0, 0)
    return (0, val, rbytes)


def py_parse_id_len(buf: bytes | None, exp_class: int, exp_type: int) -> tuple[int, int, int]:
    """Return (rc, parsed_hdr_len, content_len)."""
    if buf is None or len(buf) == 0:
        return (-1, 0, 0)
    rc, cls, _pc, tag, id_len = py_get_identifier(buf)
    if rc != 0 or cls != exp_class or tag != exp_type:
        return (-1, 0, 0)
    rc, adv_len, l_len = py_get_length(buf[id_len:])
    if rc != 0:
        return (-1, 0, 0)
    hdr = id_len + l_len
    if adv_len > len(buf) - hdr:
        return (-1, 0, 0)
    return (0, hdr, adv_len)


def py_parse_integer(
    buf: bytes | None, exp_class: int, exp_type: int, non_negative: bool = False
) -> tuple[int, int, int]:
    """Return (rc, hdr_len, data_len) enforcing ITU-T X.690 Section 8.3.2 minimality."""
    rc, hdr_len, data_len = py_parse_id_len(buf, exp_class, exp_type)
    if rc != 0 or buf is None or data_len == 0:
        return (-1, 0, 0)
    val = buf[hdr_len : hdr_len + data_len]
    if data_len > 1:
        if val[0] == 0x00 and (val[1] & 0x80) == 0:
            return (-1, 0, 0)
        if val[0] == 0xFF and (val[1] & 0x80) != 0:
            return (-1, 0, 0)
    if non_negative and (val[0] & 0x80) != 0:
        return (-1, 0, 0)
    return (0, hdr_len, data_len)


def py_parse_boolean(buf: bytes | None) -> tuple[int, int]:
    if buf is None or len(buf) < 3:
        return (-1, 0)
    if buf[0] != ASN1_TYPE_BOOLEAN or buf[1] != 0x01:
        return (-1, 0)
    if buf[2] not in (0x00, 0xFF):
        return (-1, 0)
    return (0, 3)


def py_parse_null(buf: bytes | None) -> tuple[int, int]:
    if buf is None or len(buf) != 2 or buf != b"\x05\x00":
        return (-1, 0)
    return (0, 2)


def py_parse_time(buf: bytes) -> tuple[int, int, int]:
    """Parse UTCTime or GeneralizedTime per RFC 5280. Return (rc, eaten, comparable_u64)."""
    if len(buf) < 2:
        return (-1, 0, 0)
    t_type = buf[0]
    if t_type == ASN1_TYPE_UTCTIME:
        if len(buf) < 15 or buf[1] != 13 or buf[14] != ord("Z"):
            return (-1, 0, 0)
        digits = buf[2:14]
        if not all(0x30 <= b <= 0x39 for b in digits):
            return (-1, 0, 0)
        yy = int(digits[0:2].decode("ascii"))
        year = (1900 + yy) if yy >= 50 else (2000 + yy)
        month = int(digits[2:4].decode("ascii"))
        day = int(digits[4:6].decode("ascii"))
        hour = int(digits[6:8].decode("ascii"))
        minute = int(digits[8:10].decode("ascii"))
        sec = int(digits[10:12].decode("ascii"))
        eaten = 15
    elif t_type == ASN1_TYPE_GENERALIZEDTIME:
        if len(buf) < 17 or buf[1] != 15 or buf[16] != ord("Z"):
            return (-1, 0, 0)
        digits = buf[2:16]
        if not all(0x30 <= b <= 0x39 for b in digits):
            return (-1, 0, 0)
        year = int(digits[0:4].decode("ascii"))
        month = int(digits[4:6].decode("ascii"))
        day = int(digits[6:8].decode("ascii"))
        hour = int(digits[8:10].decode("ascii"))
        minute = int(digits[10:12].decode("ascii"))
        sec = int(digits[12:14].decode("ascii"))
        eaten = 17
    else:
        return (-1, 0, 0)
    if not (1 <= month <= 12 and 1 <= day <= 31 and hour <= 23 and minute <= 59 and sec <= 59):
        return (-1, 0, 0)
    return (0, eaten, py_time_components_to_comparable_u64(year, month, day, hour, minute, sec))


# ---------------------------------------------------------------------------
# Pure-Python RFC 5280 X.509v3 Certificate & X.509v2 CRL Parsers
# ---------------------------------------------------------------------------


def _parse_sig_alg_id(buf: bytes) -> tuple[int, int, int, int]:
    """Parse AlgorithmIdentifier SEQUENCE. Return (rc, total_len, sig_alg, hash_alg)."""
    rc, h, d = py_parse_id_len(buf, CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
    if rc != 0:
        return (-1, 0, 0, 0)
    total = h + d
    body = buf[h:total]
    rc2, oh, od = py_parse_id_len(body, CLASS_UNIVERSAL, ASN1_TYPE_OID)
    if rc2 != 0:
        return (-1, 0, 0, 0)
    oid_tlv = body[: oh + od]
    rest = body[oh + od :]
    if oid_tlv == LOCKED_DER_OIDS["oid_ecdsa_sha384"]:
        if rest != b"":
            return (-1, 0, 0, 0)
        return (0, total, SIG_ALG_ECDSA, HASH_ALG_SHA384)
    if oid_tlv == LOCKED_DER_OIDS["oid_ecdsa_sha256"]:
        if rest != b"":
            return (-1, 0, 0, 0)
        return (0, total, SIG_ALG_ECDSA, HASH_ALG_SHA256)
    if oid_tlv == LOCKED_DER_OIDS["oid_ed25519"]:
        if rest != b"":
            return (-1, 0, 0, 0)
        return (0, total, SIG_ALG_ED25519, HASH_ALG_SHA512)
    return (-1, 0, 0, 0)


def _parse_ecdsa_sig_value(cert: bytes, off: int, rem_len: int) -> tuple[int, int, dict[str, int]]:
    buf = cert[off : off + rem_len]
    rc, bh, bd = py_parse_id_len(buf, CLASS_UNIVERSAL, ASN1_TYPE_BIT_STRING)
    if rc != 0 or bd < 2 or buf[bh] != 0x00:
        return (-1, 0, {})
    sig_total = bh + bd
    inner_off = off + bh + 1
    inner = cert[inner_off : off + sig_total]
    rc, sh, sd = py_parse_id_len(inner, CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
    if rc != 0 or sh + sd != len(inner):
        return (-1, 0, {})
    pos = inner_off + sh
    end = inner_off + sh + sd
    rc, rh, rd = py_parse_integer(cert[pos:end], CLASS_UNIVERSAL, ASN1_TYPE_INTEGER, non_negative=True)
    if rc != 0:
        return (-1, 0, {})
    r_raw_off = pos + rh
    r_raw_len = rd
    pos += rh + rd
    rc, s_h, s_d = py_parse_integer(cert[pos:end], CLASS_UNIVERSAL, ASN1_TYPE_INTEGER, non_negative=True)
    if rc != 0 or pos + s_h + s_d != end:
        return (-1, 0, {})
    s_raw_off = pos + s_h
    s_raw_len = s_d
    return (
        0,
        sig_total,
        {
            "ecdsa_r_raw_off": r_raw_off,
            "ecdsa_r_raw_len": r_raw_len,
            "ecdsa_s_raw_off": s_raw_off,
            "ecdsa_s_raw_len": s_raw_len,
        },
    )


def _parse_ed25519_sig_value(cert: bytes, off: int, rem_len: int) -> tuple[int, int, dict[str, int]]:
    buf = cert[off : off + rem_len]
    rc, bh, bd = py_parse_id_len(buf, CLASS_UNIVERSAL, ASN1_TYPE_BIT_STRING)
    if rc != 0 or bd != 65 or buf[bh] != 0x00:
        return (-1, 0, {})
    sig_total = bh + bd
    r_off = off + bh + 1
    return (
        0,
        sig_total,
        {
            "ed25519_r_raw_off": r_off,
            "ed25519_r_raw_len": 32,
            "ed25519_s_raw_off": r_off + 32,
            "ed25519_s_raw_len": 32,
        },
    )


def py_parse_x509_cert(cert: bytes | None) -> tuple[int, dict[str, int]]:
    """Independent pure-Python strict DER + RFC 5280 X.509v3 certificate parser."""
    if cert is None or len(cert) == 0:
        return (-1, {})
    total_len = len(cert)
    rc, seq_h, seq_d = py_parse_id_len(cert, CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
    if rc != 0 or seq_h + seq_d != total_len:
        return (-1, {})

    off = seq_h
    ctx: dict[str, int] = {
        "bc_critical": 0,
        "ca_true": 0,
        "pathLenConstraint_set": 0,
        "has_keyUsage": 0,
        "keyCertSign_set": 0,
        "cRLSign_set": 0,
        "has_ski": 0,
        "has_eku": 0,
        "has_aki": 0,
    }

    # 1. tbsCertificate SEQUENCE
    rc, tbs_h, tbs_d = py_parse_id_len(cert[off:], CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
    if rc != 0:
        return (-1, {})
    ctx["tbs_start"] = off
    ctx["tbs_len"] = tbs_h + tbs_d
    tbs_pos = off + tbs_h
    tbs_end = off + tbs_h + tbs_d

    # 1a. version [0] EXPLICIT INTEGER (must be v3 == 2)
    rc, vh, vd = py_parse_id_len(cert[tbs_pos:tbs_end], CLASS_CONTEXT_SPECIFIC, 0)
    if rc != 0:
        return (-1, {})
    rc, ih, idlen = py_parse_integer(cert[tbs_pos + vh : tbs_pos + vh + vd], CLASS_UNIVERSAL, ASN1_TYPE_INTEGER)
    if rc != 0 or ih + idlen != vd or idlen != 1:
        return (-1, {})
    ver = cert[tbs_pos + vh + ih]
    if ver != 2:
        return (-3, {})
    ctx["version"] = ver
    tbs_pos += vh + vd

    # 1b. serialNumber INTEGER
    rc, sh, sd = py_parse_integer(cert[tbs_pos:tbs_end], CLASS_UNIVERSAL, ASN1_TYPE_INTEGER)
    if rc != 0:
        return (-1, {})
    ctx["serial_start"] = tbs_pos + sh
    ctx["serial_len"] = sd
    tbs_pos += sh + sd

    # 1c. inner signature AlgorithmIdentifier
    rc, sa_len, sig_alg, hash_alg = _parse_sig_alg_id(cert[tbs_pos:tbs_end])
    if rc != 0:
        return (-1, {})
    ctx["tbs_sig_alg_start"] = tbs_pos
    ctx["tbs_sig_alg_len"] = sa_len
    ctx["sig_alg"] = sig_alg
    ctx["hash_alg"] = hash_alg
    tbs_pos += sa_len

    # 1d. issuer Name SEQUENCE
    rc, iss_h, iss_d = py_parse_id_len(cert[tbs_pos:tbs_end], CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
    if rc != 0 or iss_d == 0:
        return (-1, {})
    ctx["issuer_start"] = tbs_pos
    ctx["issuer_len"] = iss_h + iss_d
    tbs_pos += iss_h + iss_d

    # 1e. validity SEQUENCE { notBefore, notAfter }
    rc, val_h, val_d = py_parse_id_len(cert[tbs_pos:tbs_end], CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
    if rc != 0:
        return (-1, {})
    vpos = tbs_pos + val_h
    vend = tbs_pos + val_h + val_d
    rc, nb_eaten, nb_u64 = py_parse_time(cert[vpos:vend])
    if rc != 0:
        return (-1, {})
    vpos += nb_eaten
    rc, na_eaten, na_u64 = py_parse_time(cert[vpos:vend])
    if rc != 0 or vpos + na_eaten != vend:
        return (-1, {})
    if nb_u64 >= na_u64:
        return (-1, {})
    ctx["not_before"] = nb_u64
    ctx["not_after"] = na_u64
    tbs_pos = vend

    # 1f. subject Name SEQUENCE
    rc, sub_h, sub_d = py_parse_id_len(cert[tbs_pos:tbs_end], CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
    if rc != 0:
        return (-1, {})
    ctx["subject_start"] = tbs_pos
    ctx["subject_len"] = sub_h + sub_d
    iss_slice = cert[ctx["issuer_start"] : ctx["issuer_start"] + ctx["issuer_len"]]
    sub_slice = cert[ctx["subject_start"] : ctx["subject_start"] + ctx["subject_len"]]
    ctx["subject_issuer_identical"] = 1 if iss_slice == sub_slice else 0
    tbs_pos += sub_h + sub_d

    # 1g. subjectPublicKeyInfo SEQUENCE { algorithm, subjectPublicKey }
    rc, sp_h, sp_d = py_parse_id_len(cert[tbs_pos:tbs_end], CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
    if rc != 0:
        return (-1, {})
    ctx["spki_start"] = tbs_pos
    ctx["spki_len"] = sp_h + sp_d
    sp_pos = tbs_pos + sp_h
    sp_end = tbs_pos + sp_h + sp_d
    rc, alg_h, alg_d = py_parse_id_len(cert[sp_pos:sp_end], CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
    if rc != 0:
        return (-1, {})
    alg_body = cert[sp_pos + alg_h : sp_pos + alg_h + alg_d]
    rc, o_h, o_d = py_parse_id_len(alg_body, CLASS_UNIVERSAL, ASN1_TYPE_OID)
    if rc != 0:
        return (-1, {})
    spki_oid = alg_body[: o_h + o_d]
    spki_param = alg_body[o_h + o_d :]
    pk_off = sp_pos + alg_h + alg_d
    ctx["spki_pub_key_start"] = pk_off
    ctx["spki_pub_key_len"] = sp_end - pk_off
    rc, pk_h, pk_d = py_parse_id_len(cert[pk_off:sp_end], CLASS_UNIVERSAL, ASN1_TYPE_BIT_STRING)
    if rc != 0 or pk_off + pk_h + pk_d != sp_end or pk_d < 2 or cert[pk_off + pk_h] != 0x00:
        return (-1, {})
    pk_raw_off = pk_off + pk_h + 1
    pk_raw_len = pk_d - 1
    if spki_oid == LOCKED_DER_OIDS["oid_ec_pubkey"]:
        ctx["spki_alg"] = SPKI_ALG_ECPUBKEY
        if spki_param == LOCKED_DER_OIDS["oid_secp384r1"]:
            coord_len = 48
            ctx["ec_curve"] = CURVE_SECP384R1
            ctx["ec_order_bit_len"] = 384
        elif spki_param == LOCKED_DER_OIDS["oid_secp256r1"]:
            coord_len = 32
            ctx["ec_curve"] = CURVE_SECP256R1
            ctx["ec_order_bit_len"] = 256
        else:
            return (-1, {})
        if pk_raw_len != 1 + 2 * coord_len or cert[pk_raw_off] != 0x04:
            return (-1, {})
        ctx["ec_compression"] = 0x04
        ctx["ecc_raw_x_off"] = pk_raw_off + 1
        ctx["ecc_raw_x_len"] = coord_len
        ctx["ecc_raw_y_off"] = pk_raw_off + 1 + coord_len
        ctx["ecc_raw_y_len"] = coord_len
    elif spki_oid == LOCKED_DER_OIDS["oid_ed25519"]:
        if spki_param != b"" or pk_raw_len != 32:
            return (-1, {})
        ctx["spki_alg"] = SPKI_ALG_ED25519
        ctx["ed25519_raw_pub_off"] = pk_raw_off
        ctx["ed25519_raw_pub_len"] = 32
    else:
        return (-1, {})
    tbs_pos = sp_end

    # 1h. optional extensions [3] EXPLICIT SEQUENCE OF Extension
    if tbs_pos < tbs_end:
        rc, ex_h, ex_d = py_parse_id_len(cert[tbs_pos:tbs_end], CLASS_CONTEXT_SPECIFIC, 3)
        if rc != 0 or tbs_pos + ex_h + ex_d != tbs_end:
            return (-1, {})
        ext_seq_off = tbs_pos + ex_h
        rc, es_h, es_d = py_parse_id_len(cert[ext_seq_off:tbs_end], CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
        if rc != 0 or ext_seq_off + es_h + es_d != tbs_end or es_d == 0:
            return (-1, {})
        epos = ext_seq_off + es_h
        while epos < tbs_end:
            rc, eh, ed = py_parse_id_len(cert[epos:tbs_end], CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
            if rc != 0:
                return (-1, {})
            ebody = cert[epos + eh : epos + eh + ed]
            rc, eo_h, eo_d = py_parse_id_len(ebody, CLASS_UNIVERSAL, ASN1_TYPE_OID)
            if rc != 0:
                return (-1, {})
            eoid = ebody[: eo_h + eo_d]
            erest = ebody[eo_h + eo_d :]
            critical = 0
            if erest and erest[0] == ASN1_TYPE_BOOLEAN:
                rc_b, b_eaten = py_parse_boolean(erest)
                if rc_b != 0:
                    return (-1, {})
                critical = 1 if erest[2] == 0xFF else 0
                erest = erest[b_eaten:]
            rc_ov, ov_h, ov_d = py_parse_id_len(erest, CLASS_UNIVERSAL, ASN1_TYPE_OCTET_STRING)
            if rc_ov != 0 or ov_h + ov_d != len(erest):
                return (-1, {})
            eval_bytes = erest[ov_h : ov_h + ov_d]
            if eoid == OID_EXT_BASIC_CONSTRAINTS:
                ctx["bc_critical"] = critical
                rc_bc, bch, bcd = py_parse_id_len(eval_bytes, CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
                if rc_bc != 0 or bch + bcd != len(eval_bytes):
                    return (-1, {})
                bc_rem = eval_bytes[bch : bch + bcd]
                if bc_rem and bc_rem[0] == ASN1_TYPE_BOOLEAN:
                    rc_b, be = py_parse_boolean(bc_rem)
                    if rc_b != 0:
                        return (-1, {})
                    ctx["ca_true"] = 1 if bc_rem[2] == 0xFF else 0
                    bc_rem = bc_rem[be:]
                if bc_rem:
                    rc_pl, plh, pld = py_parse_integer(bc_rem, CLASS_UNIVERSAL, ASN1_TYPE_INTEGER, non_negative=True)
                    if rc_pl != 0 or plh + pld != len(bc_rem):
                        return (-1, {})
                    ctx["pathLenConstraint_set"] = 1
            elif eoid == OID_EXT_KEY_USAGE:
                ctx["has_keyUsage"] = 1
                rc_ku, kuh, kud = py_parse_id_len(eval_bytes, CLASS_UNIVERSAL, ASN1_TYPE_BIT_STRING)
                if rc_ku != 0 or kuh + kud != len(eval_bytes) or kud < 2:
                    return (-1, {})
                ku_byte = eval_bytes[kuh + 1]
                # RFC 5280 KeyUsage bit 5 = keyCertSign (0x04), bit 6 = cRLSign (0x02)
                ctx["keyCertSign_set"] = 1 if (ku_byte & 0x04) != 0 else 0
                ctx["cRLSign_set"] = 1 if (ku_byte & 0x02) != 0 else 0
            elif eoid == OID_EXT_SKI:
                ctx["has_ski"] = 1
            elif eoid == OID_EXT_EKU:
                ctx["has_eku"] = 1
            elif eoid == OID_EXT_AKI:
                ctx["has_aki"] = 1
            epos += eh + ed

    # 2. outer signatureAlgorithm (must match tbsCertificate.signature byte-for-byte)
    off = tbs_end
    prev_len = ctx["tbs_sig_alg_len"]
    if off + prev_len > total_len:
        return (-1, {})
    inner_sa = cert[ctx["tbs_sig_alg_start"] : ctx["tbs_sig_alg_start"] + prev_len]
    outer_sa = cert[off : off + prev_len]
    if py_bufs_differ(inner_sa, outer_sa, prev_len) != 0:
        return (-1, {})
    ctx["sig_alg_start"] = off
    ctx["sig_alg_len"] = prev_len
    off += prev_len

    # 3. signatureValue BIT STRING
    rem_len = total_len - off
    if sig_alg == SIG_ALG_ECDSA:
        rc, sig_eaten, sig_fields = _parse_ecdsa_sig_value(cert, off, rem_len)
    elif sig_alg == SIG_ALG_ED25519:
        rc, sig_eaten, sig_fields = _parse_ed25519_sig_value(cert, off, rem_len)
    else:
        return (-1, {})
    if rc != 0 or sig_eaten != rem_len:
        return (-1, {})
    ctx["sig_start"] = off
    ctx["sig_len"] = sig_eaten
    ctx.update(sig_fields)
    return (0, ctx)


def py_parse_x509_crl(crl: bytes | None) -> tuple[int, dict[str, int]]:
    """Independent pure-Python strict DER + RFC 5280 X.509v2 CRL parser."""
    if crl is None or len(crl) == 0:
        return (-1, {})
    total_len = len(crl)
    rc, seq_h, seq_d = py_parse_id_len(crl, CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
    if rc != 0 or seq_h + seq_d != total_len:
        return (-1, {})

    off = seq_h
    ctx: dict[str, int] = {
        "has_revoked_certs": 0,
        "has_aki": 0,
        "has_crlnumber": 0,
        "crlnumber_start": 0,
        "crlnumber_len": 0,
    }

    # 1. tbsCertList SEQUENCE
    rc, tbs_h, tbs_d = py_parse_id_len(crl[off:], CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
    if rc != 0:
        return (-1, {})
    ctx["tbs_start"] = off
    ctx["tbs_len"] = tbs_h + tbs_d
    pos = off + tbs_h
    tbs_end = off + tbs_h + tbs_d

    # 1a. version INTEGER (v2 == 1)
    rc, vh, vd = py_parse_integer(crl[pos:tbs_end], CLASS_UNIVERSAL, ASN1_TYPE_INTEGER)
    if rc != 0 or vd != 1 or crl[pos + vh] != 1:
        return (-1, {})
    ctx["version"] = 1
    pos += vh + vd

    # 1b. signature AlgorithmIdentifier
    rc, sa_len, sig_alg, hash_alg = _parse_sig_alg_id(crl[pos:tbs_end])
    if rc != 0:
        return (-1, {})
    ctx["tbs_sig_alg_start"] = pos
    ctx["tbs_sig_alg_len"] = sa_len
    ctx["sig_alg"] = sig_alg
    ctx["hash_alg"] = hash_alg
    pos += sa_len

    # 1c. issuer Name SEQUENCE
    rc, ih, idlen = py_parse_id_len(crl[pos:tbs_end], CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
    if rc != 0 or idlen == 0:
        return (-1, {})
    ctx["issuer_start"] = pos
    ctx["issuer_len"] = ih + idlen
    pos += ih + idlen

    # 1d. thisUpdate, nextUpdate (enforcing thisUpdate < nextUpdate)
    rc, tu_eaten, tu_u64 = py_parse_time(crl[pos:tbs_end])
    if rc != 0:
        return (-1, {})
    pos += tu_eaten
    rc, nu_eaten, nu_u64 = py_parse_time(crl[pos:tbs_end])
    if rc != 0 or tu_u64 >= nu_u64:
        return (-1, {})
    pos += nu_eaten

    # 1e. optional revokedCertificates SEQUENCE
    if pos < tbs_end and crl[pos] == 0x30:
        rc, rh, rd = py_parse_id_len(crl[pos:tbs_end], CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
        if rc != 0 or rd == 0:
            return (-1, {})
        ctx["has_revoked_certs"] = 1
        pos += rh + rd

    # 1f. optional crlExtensions [0] EXPLICIT SEQUENCE OF Extension
    if pos < tbs_end:
        rc, eh, ed = py_parse_id_len(crl[pos:tbs_end], CLASS_CONTEXT_SPECIFIC, 0)
        if rc != 0 or pos + eh + ed != tbs_end:
            return (-1, {})
        es_off = pos + eh
        rc, es_h, es_d = py_parse_id_len(crl[es_off:tbs_end], CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
        if rc != 0 or es_off + es_h + es_d != tbs_end or es_d == 0:
            return (-1, {})
        epos = es_off + es_h
        while epos < tbs_end:
            rc, xh, xd = py_parse_id_len(crl[epos:tbs_end], CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
            if rc != 0:
                return (-1, {})
            ebody_off = epos + xh
            ebody = crl[ebody_off : ebody_off + xd]
            rc, oh, od = py_parse_id_len(ebody, CLASS_UNIVERSAL, ASN1_TYPE_OID)
            if rc != 0:
                return (-1, {})
            eoid = ebody[: oh + od]
            rel_pos = oh + od
            if rel_pos < len(ebody) and ebody[rel_pos] == ASN1_TYPE_BOOLEAN:
                rc_b, be = py_parse_boolean(ebody[rel_pos:])
                if rc_b != 0:
                    return (-1, {})
                rel_pos += be
            rc_ov, ov_h, ov_d = py_parse_id_len(ebody[rel_pos:], CLASS_UNIVERSAL, ASN1_TYPE_OCTET_STRING)
            if rc_ov != 0 or rel_pos + ov_h + ov_d != len(ebody):
                return (-1, {})
            val_off = ebody_off + rel_pos + ov_h
            if eoid == OID_EXT_AKI:
                ctx["has_aki"] = 1
            elif eoid == OID_EXT_CRL_NUMBER:
                rc_cn, cnh, cnd = py_parse_integer(
                    crl[val_off : val_off + ov_d], CLASS_UNIVERSAL, ASN1_TYPE_INTEGER, non_negative=True
                )
                if rc_cn != 0 or cnh + cnd != ov_d:
                    return (-1, {})
                ctx["has_crlnumber"] = 1
                ctx["crlnumber_start"] = val_off + cnh
                ctx["crlnumber_len"] = cnd
            epos += xh + xd

    # 2. outer signatureAlgorithm must match inner
    off = tbs_end
    prev_len = ctx["tbs_sig_alg_len"]
    if off + prev_len > total_len:
        return (-1, {})
    if (
        py_bufs_differ(
            crl[ctx["tbs_sig_alg_start"] : ctx["tbs_sig_alg_start"] + prev_len],
            crl[off : off + prev_len],
            prev_len,
        )
        != 0
    ):
        return (-1, {})
    ctx["sig_alg_start"] = off
    ctx["sig_alg_len"] = prev_len
    off += prev_len

    # 3. signatureValue
    rem_len = total_len - off
    if sig_alg == SIG_ALG_ECDSA:
        rc, sig_eaten, sig_fields = _parse_ecdsa_sig_value(crl, off, rem_len)
    else:
        return (-1, {})
    if rc != 0 or sig_eaten != rem_len:
        return (-1, {})
    ctx["sig_start"] = off
    ctx["sig_len"] = sig_eaten
    ctx.update(sig_fields)
    return (0, ctx)


def py_parse_x509_cert_relaxed(buf: bytes | None) -> tuple[int, int, dict[str, int]]:
    if buf is None or len(buf) == 0:
        return (-1, 0, {})
    rc, hdr_len, data_len = py_parse_id_len(buf, CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
    if rc != 0:
        return (1, 0, {})
    eaten = hdr_len + data_len
    prc, ctx = py_parse_x509_cert(buf[:eaten])
    return (prc, eaten, ctx)


def py_parse_x509_crl_relaxed(buf: bytes | None) -> tuple[int, int, dict[str, int]]:
    if buf is None or len(buf) == 0:
        return (-1, 0, {})
    rc, hdr_len, data_len = py_parse_id_len(buf, CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)
    if rc != 0:
        return (1, 0, {})
    eaten = hdr_len + data_len
    prc, ctx = py_parse_x509_crl(buf[:eaten])
    return (prc, eaten, ctx)


# ---------------------------------------------------------------------------
# Vector Group Evaluators
# ---------------------------------------------------------------------------


def _eval_der_primitives(vectors: list[dict[str, Any]]) -> int:
    passed = 0
    for vec in vectors:
        vid = vec["id"]
        kind = vec["kind"]
        for idx, case in enumerate(vec["cases"]):
            if kind == "get_length":
                rc, adv, eaten = py_get_length(bytes.fromhex(case["hex"]))
                if case["expected_rc"] == 0:
                    if rc != 0 or adv != case["expected_adv_len"] or eaten != case["expected_eaten"]:
                        raise RuntimeError(f"{vid}[{idx}]: got {(rc, adv, eaten)}")
                else:
                    if rc >= 0:
                        raise RuntimeError(f"{vid}[{idx}]: expected negative rc, got {rc}")
            elif kind == "parse_id_len":
                rc, parsed, clen = py_parse_id_len(bytes.fromhex(case["hex"]), case["exp_class"], case["exp_type"])
                if case["expected_rc"] == 0:
                    if rc != 0 or parsed != case["expected_parsed"] or clen != case["expected_content_len"]:
                        raise RuntimeError(f"{vid}[{idx}]: got {(rc, parsed, clen)}")
                else:
                    if rc >= 0:
                        raise RuntimeError(f"{vid}[{idx}]: expected negative rc, got {rc}")
            elif kind == "parse_integer":
                rc, hlen, dlen = py_parse_integer(
                    bytes.fromhex(case["hex"]),
                    CLASS_UNIVERSAL,
                    ASN1_TYPE_INTEGER,
                    non_negative=bool(case["non_negative"]),
                )
                if case["expected_rc"] == 0:
                    if rc != 0 or hlen != case["expected_hdr_len"] or dlen != case["expected_data_len"]:
                        raise RuntimeError(f"{vid}[{idx}]: got {(rc, hlen, dlen)}")
                else:
                    if rc >= 0:
                        raise RuntimeError(f"{vid}[{idx}]: expected negative rc, got {rc}")
            elif kind == "parse_boolean":
                rc, eaten = py_parse_boolean(bytes.fromhex(case["hex"]))
                if case["expected_rc"] == 0:
                    if rc != 0 or eaten != case["expected_eaten"]:
                        raise RuntimeError(f"{vid}[{idx}]: got {(rc, eaten)}")
                else:
                    if rc >= 0:
                        raise RuntimeError(f"{vid}[{idx}]: expected negative rc, got {rc}")
            elif kind == "parse_null":
                rc, parsed = py_parse_null(bytes.fromhex(case["hex"]))
                if case["expected_rc"] == 0:
                    if rc != 0 or parsed != case["expected_parsed"]:
                        raise RuntimeError(f"{vid}[{idx}]: got {(rc, parsed)}")
                else:
                    if rc >= 0:
                        raise RuntimeError(f"{vid}[{idx}]: expected negative rc, got {rc}")
            elif kind == "bufs_differ":
                got = py_bufs_differ(bytes.fromhex(case["b1_hex"]), bytes.fromhex(case["b2_hex"]), int(case["n"]))
                if got != int(case["expected"]):
                    raise RuntimeError(f"{vid}[{idx}]: got {got}, expected {case['expected']}")
            elif kind == "time_comparable_u64":
                got = py_time_components_to_comparable_u64(
                    case["year"], case["month"], case["day"], case["hour"], case["min"], case["sec"]
                )
                if got != int(case["expected_u64"]):
                    raise RuntimeError(f"{vid}[{idx}]: got {got}, expected {case['expected_u64']}")
            else:
                raise RuntimeError(f"Unknown der_primitives kind: {kind}")
        if kind == "time_comparable_u64":
            vals = [int(c["expected_u64"]) for c in vec["cases"]]
            if not all(vals[i] < vals[i + 1] for i in range(len(vals) - 1)):
                raise RuntimeError(f"{vid}: timestamps not strictly monotonic")
        passed += 1
    return passed


def _strip_leading_zero_pad(raw: bytes, width: int) -> bytes:
    if len(raw) == width + 1 and raw[0] == 0x00:
        raw = raw[1:]
    if len(raw) > width:
        raise RuntimeError(f"DER integer slice length {len(raw)} exceeds {width}")
    return raw.rjust(width, b"\x00")


def _eval_x509_certs_valid(vectors: list[dict[str, Any]]) -> tuple[int, dict[str, dict[str, int]]]:
    passed = 0
    parsed_by_id: dict[str, dict[str, int]] = {}
    for vec in vectors:
        vid = vec["id"]
        der = bytes.fromhex(vec["der_hex"])
        if len(der) != int(vec["der_len"]):
            raise RuntimeError(f"{vid}: der_len mismatch")
        rc, ctx = py_parse_x509_cert(der)
        if rc != 0:
            raise RuntimeError(f"{vid}: valid cert rejected with rc={rc}")
        for k, exp_v in vec["expected_ctx"].items():
            if ctx.get(k) != exp_v:
                raise RuntimeError(f"{vid}: ctx[{k}] got {ctx.get(k)}, expected {exp_v}")

        # Verify extracted byte slices & cryptographic signatures
        tbs = der[ctx["tbs_start"] : ctx["tbs_start"] + ctx["tbs_len"]]
        cv = vec["crypto_verify"]
        if cv in ("ecdsa_p384_sha384_self", "ecdsa_p384_sha384_by_ca"):
            dig = hashlib.sha384(tbs).hexdigest()
            if dig != vec["tbs_sha384_hex"]:
                raise RuntimeError(f"{vid}: tbs SHA-384 mismatch")
            x_raw = der[ctx["ecc_raw_x_off"] : ctx["ecc_raw_x_off"] + ctx["ecc_raw_x_len"]]
            y_raw = der[ctx["ecc_raw_y_off"] : ctx["ecc_raw_y_off"] + ctx["ecc_raw_y_len"]]
            if x_raw.hex() != vec["pub_key_x_hex"] or y_raw.hex() != vec["pub_key_y_hex"]:
                raise RuntimeError(f"{vid}: SPKI P-384 public key X/Y mismatch")
            r_raw = der[ctx["ecdsa_r_raw_off"] : ctx["ecdsa_r_raw_off"] + ctx["ecdsa_r_raw_len"]]
            s_raw = der[ctx["ecdsa_s_raw_off"] : ctx["ecdsa_s_raw_off"] + ctx["ecdsa_s_raw_len"]]
            r48 = _strip_leading_zero_pad(r_raw, 48)
            s48 = _strip_leading_zero_pad(s_raw, 48)
            if r48.hex() != vec["sig_r_hex"] or s48.hex() != vec["sig_s_hex"]:
                raise RuntimeError(f"{vid}: ECDSA P-384 (r, s) mismatch")
            signer_x = bytes.fromhex(vec["signer_pub_key_x_hex"])
            signer_y = bytes.fromhex(vec["signer_pub_key_y_hex"])
            if not ecdsa_verify_p384_sha384(tbs, signer_x, signer_y, r48, s48):
                raise RuntimeError(f"{vid}: ECDSA P-384 / SHA-384 verification FAILED")
        elif cv == "ecdsa_p256_sha256_self":
            if hashlib.sha256(tbs).hexdigest() != vec["tbs_sha256_hex"]:
                raise RuntimeError(f"{vid}: tbs SHA-256 mismatch")
            x_raw = der[ctx["ecc_raw_x_off"] : ctx["ecc_raw_x_off"] + ctx["ecc_raw_x_len"]]
            y_raw = der[ctx["ecc_raw_y_off"] : ctx["ecc_raw_y_off"] + ctx["ecc_raw_y_len"]]
            r32 = _strip_leading_zero_pad(
                der[ctx["ecdsa_r_raw_off"] : ctx["ecdsa_r_raw_off"] + ctx["ecdsa_r_raw_len"]], 32
            )
            s32 = _strip_leading_zero_pad(
                der[ctx["ecdsa_s_raw_off"] : ctx["ecdsa_s_raw_off"] + ctx["ecdsa_s_raw_len"]], 32
            )
            if not ecdsa_verify_p256_sha256(tbs, x_raw, y_raw, r32, s32):
                raise RuntimeError(f"{vid}: ECDSA P-256 / SHA-256 verification FAILED")
        elif cv == "der_syntax_only":
            pub_raw = der[ctx["ed25519_raw_pub_off"] : ctx["ed25519_raw_pub_off"] + ctx["ed25519_raw_pub_len"]]
            sig_r = der[ctx["ed25519_r_raw_off"] : ctx["ed25519_r_raw_off"] + ctx["ed25519_r_raw_len"]]
            sig_s = der[ctx["ed25519_s_raw_off"] : ctx["ed25519_s_raw_off"] + ctx["ed25519_s_raw_len"]]
            if pub_raw.hex() != vec["ed25519_pub_hex"] or (sig_r + sig_s).hex() != vec["ed25519_sig_hex"]:
                raise RuntimeError(f"{vid}: Ed25519 SPKI/sig slice mismatch")
        else:
            raise RuntimeError(f"{vid}: unknown crypto_verify mode {cv}")

        parsed_by_id[vid] = ctx
        passed += 1
    return (passed, parsed_by_id)


def _eval_x509_certs_invalid(vectors: list[dict[str, Any]]) -> int:
    passed = 0
    for vec in vectors:
        vid = vec["id"]
        der = bytes.fromhex(vec["der_hex"])
        if len(der) != int(vec["der_len"]):
            raise RuntimeError(f"{vid}: der_len mismatch")
        rc, _ = py_parse_x509_cert(der)
        if rc >= 0:
            raise RuntimeError(f"{vid}: invalid cert unexpectedly accepted (rc={rc})")
        if int(vec["anssi_c_rc"]) >= 0:
            raise RuntimeError(f"{vid}: manifest anssi_c_rc must be negative")
        passed += 1
    return passed


def _eval_x509_crls(vectors: list[dict[str, Any]]) -> tuple[int, dict[str, dict[str, int]]]:
    passed = 0
    parsed_by_id: dict[str, dict[str, int]] = {}
    for vec in vectors:
        vid = vec["id"]
        der = bytes.fromhex(vec["der_hex"])
        if len(der) != int(vec["der_len"]):
            raise RuntimeError(f"{vid}: der_len mismatch")
        rc, ctx = py_parse_x509_crl(der)
        if vec["valid"]:
            if rc != 0:
                raise RuntimeError(f"{vid}: valid CRL rejected with rc={rc}")
            for k, exp_v in vec["expected_ctx"].items():
                if ctx.get(k) != exp_v:
                    raise RuntimeError(f"{vid}: crl ctx[{k}] got {ctx.get(k)}, expected {exp_v}")
            tbs = der[ctx["tbs_start"] : ctx["tbs_start"] + ctx["tbs_len"]]
            if hashlib.sha384(tbs).hexdigest() != vec["tbs_sha384_hex"]:
                raise RuntimeError(f"{vid}: CRL tbs SHA-384 mismatch")
            r48 = _strip_leading_zero_pad(
                der[ctx["ecdsa_r_raw_off"] : ctx["ecdsa_r_raw_off"] + ctx["ecdsa_r_raw_len"]], 48
            )
            s48 = _strip_leading_zero_pad(
                der[ctx["ecdsa_s_raw_off"] : ctx["ecdsa_s_raw_off"] + ctx["ecdsa_s_raw_len"]], 48
            )
            if r48.hex() != vec["sig_r_hex"] or s48.hex() != vec["sig_s_hex"]:
                raise RuntimeError(f"{vid}: CRL ECDSA (r, s) mismatch")
            if not ecdsa_verify_p384_sha384(
                tbs,
                bytes.fromhex(vec["signer_pub_key_x_hex"]),
                bytes.fromhex(vec["signer_pub_key_y_hex"]),
                r48,
                s48,
            ):
                raise RuntimeError(f"{vid}: CRL ECDSA P-384 / SHA-384 verification FAILED")
            parsed_by_id[vid] = ctx
        else:
            if rc >= 0:
                raise RuntimeError(f"{vid}: invalid CRL unexpectedly accepted (rc={rc})")
            if int(vec["anssi_c_rc"]) >= 0:
                raise RuntimeError(f"{vid}: manifest anssi_c_rc must be negative")
        passed += 1
    return (passed, parsed_by_id)


def _eval_relaxed_stream_and_null(
    vectors: list[dict[str, Any]],
    cert_ctxs: dict[str, dict[str, int]],
    crl_ctxs: dict[str, dict[str, int]],
) -> int:
    passed = 0
    for vec in vectors:
        vid = vec["id"]
        kind = vec["kind"]
        if kind == "parse_x509_cert_relaxed":
            rc, eaten, ctx = py_parse_x509_cert_relaxed(bytes.fromhex(vec["der_hex"]))
            if rc != int(vec["expected_rc"]) or eaten != int(vec["expected_eaten"]):
                raise RuntimeError(f"{vid}: got rc={rc}, eaten={eaten}")
            if ctx != cert_ctxs[vec["base_cert_id"]]:
                raise RuntimeError(f"{vid}: relaxed cert ctx differs from strict ctx")
        elif kind == "parse_x509_crl_relaxed":
            rc, eaten, ctx = py_parse_x509_crl_relaxed(bytes.fromhex(vec["der_hex"]))
            if rc != int(vec["expected_rc"]) or eaten != int(vec["expected_eaten"]):
                raise RuntimeError(f"{vid}: got rc={rc}, eaten={eaten}")
            if ctx != crl_ctxs[vec["base_crl_id"]]:
                raise RuntimeError(f"{vid}: relaxed CRL ctx differs from strict ctx")
        elif kind == "relaxed_non_sequence":
            raw = bytes.fromhex(vec["der_hex"])
            rc1, _, _ = py_parse_x509_cert_relaxed(raw)
            rc2, _, _ = py_parse_x509_crl_relaxed(raw)
            if rc1 != int(vec["expected_rc"]) or rc2 != int(vec["expected_rc"]):
                raise RuntimeError(f"{vid}: non-SEQUENCE expected {vec['expected_rc']}, got {(rc1, rc2)}")
        elif kind == "null_pointer_defensive":
            if py_parse_x509_cert(None)[0] >= 0 or py_parse_x509_cert(b"")[0] >= 0:
                raise RuntimeError(f"{vid}: cert NULL/empty check failed")
            if py_parse_x509_crl(None)[0] >= 0 or py_parse_x509_crl(b"")[0] >= 0:
                raise RuntimeError(f"{vid}: CRL NULL/empty check failed")
            if py_parse_x509_cert_relaxed(None)[0] >= 0 or py_parse_x509_cert_relaxed(b"")[0] >= 0:
                raise RuntimeError(f"{vid}: cert_relaxed NULL/empty check failed")
            if py_parse_x509_crl_relaxed(None)[0] >= 0 or py_parse_x509_crl_relaxed(b"")[0] >= 0:
                raise RuntimeError(f"{vid}: crl_relaxed NULL/empty check failed")
            if py_get_length(None)[0] >= 0 or py_get_length(b"")[0] >= 0:
                raise RuntimeError(f"{vid}: get_length NULL/empty check failed")
            if py_parse_id_len(None, CLASS_UNIVERSAL, ASN1_TYPE_SEQUENCE)[0] >= 0:
                raise RuntimeError(f"{vid}: parse_id_len NULL check failed")
        else:
            raise RuntimeError(f"Unknown relaxed_stream_and_null kind: {kind}")
        passed += 1
    return passed


# ---------------------------------------------------------------------------
# Manifest Provenance, Sibling Pins, and Vector Evaluation
# ---------------------------------------------------------------------------


def verify_manifest_and_vectors(case_dir: pathlib.Path, require_hardening_diff: bool = False) -> dict[str, Any]:
    repo_root = case_dir.parent
    manifest_path = case_dir / "reference" / "ANSSI_X509_MANIFEST.json"
    if not manifest_path.is_file():
        raise RuntimeError(f"Missing {manifest_path}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    # 1. Upstream provenance: LICENSE verified byte-for-byte; 11 c/x509-*.{c,h}
    #    verified for existence, LF-only, non-empty, and baseline manifest audit
    #    while permitting Phase 2 Frama-C 35.0 hardening diffs.
    upstream = manifest.get("upstream", {})
    if upstream.get("commit") != EXPECTED_UPSTREAM_COMMIT:
        raise RuntimeError(f"Upstream commit mismatch: {upstream.get('commit')}")
    up_files: dict[str, Any] = upstream.get("files", {})
    baseline_src_count = 0
    baseline_src_lines = 0
    staged_src_count = 0
    staged_src_lines_current = 0
    license_verified = False
    unmodified_upstream_files: list[str] = []
    hardened_files: list[str] = []

    for rel, meta in up_files.items():
        if not re.fullmatch(r"[0-9a-f]{64}", str(meta.get("sha256_lf", ""))):
            raise RuntimeError(f"Invalid upstream sha256_lf in manifest for {rel}")
        if int(meta.get("bytes_lf", 0)) <= 0 or int(meta.get("lines", 0)) <= 0:
            raise RuntimeError(f"Invalid upstream size/lines in manifest for {rel}")
        if rel.startswith("src/"):
            baseline_src_count += 1
            baseline_src_lines += int(meta["lines"])

        staged_rel = meta.get("staged_path")
        if staged_rel is None:
            continue
        staged = case_dir / staged_rel
        if not staged.is_file():
            raise RuntimeError(f"Missing staged upstream file: {staged_rel}")
        raw = staged.read_bytes()
        if len(raw) == 0:
            raise RuntimeError(f"Empty staged upstream file: {staged_rel}")
        if b"\r" in raw:
            raise RuntimeError(f"CRLF detected in staged upstream file: {staged_rel}")
        actual_sha = sha256_bytes(raw)
        lines = raw.count(b"\n") + (0 if raw.endswith(b"\n") else 1)

        if rel == "LICENSE":
            if actual_sha != meta["sha256_lf"] or len(raw) != meta["bytes_lf"] or lines != meta["lines"]:
                raise RuntimeError(f"Staged upstream LICENSE digest/size/lines mismatch for {staged_rel}")
            license_verified = True
        elif rel.startswith("src/"):
            staged_src_count += 1
            staged_src_lines_current += lines
            if actual_sha == meta["sha256_lf"] and len(raw) == meta["bytes_lf"] and lines == meta["lines"]:
                unmodified_upstream_files.append(staged_rel)
            else:
                hardened_files.append(staged_rel)

    if not license_verified:
        raise RuntimeError("Missing LICENSE entry in upstream manifest")
    if baseline_src_count != EXPECTED_UPSTREAM_SRC_FILES or baseline_src_lines != EXPECTED_UPSTREAM_SRC_LINES:
        raise RuntimeError(
            f"Upstream manifest baseline totals mismatch: files={baseline_src_count}, lines={baseline_src_lines}"
        )
    if (
        upstream.get("staged_src_file_count") != EXPECTED_UPSTREAM_SRC_FILES
        or upstream.get("staged_src_total_lines") != EXPECTED_UPSTREAM_SRC_LINES
        or staged_src_count != EXPECTED_UPSTREAM_SRC_FILES
    ):
        raise RuntimeError(f"Staged upstream src file count mismatch: {staged_src_count}")

    hardening_diff_doc_present = (case_dir / "reference" / "UPSTREAM_HARDENING_DIFF.md").is_file()
    if hardened_files and require_hardening_diff and not hardening_diff_doc_present:
        raise RuntimeError(
            "Hardened c/x509-*.{c,h} files differ from upstream baseline but reference/UPSTREAM_HARDENING_DIFF.md is missing"
        )

    # 2. Verify pinned read-only sibling manifests and C/H files
    sib_manifests: dict[str, Any] = manifest.get("linked_sibling_manifests", {})
    if len(sib_manifests) != EXPECTED_LINKED_SIBLING_MANIFESTS:
        raise RuntimeError(f"Expected {EXPECTED_LINKED_SIBLING_MANIFESTS} sibling manifests, got {len(sib_manifests)}")
    for rel, meta in sib_manifests.items():
        target = repo_root / rel
        if not target.is_file():
            raise RuntimeError(f"Missing sibling manifest: {rel}")
        if sha256_file(target) != meta["sha256"] or target.stat().st_size != meta["bytes"]:
            raise RuntimeError(f"Sibling manifest pin mismatch for {rel}")

    linked: dict[str, Any] = manifest.get("linked_sibling_files", {})
    if len(linked) != EXPECTED_LINKED_SIBLING_FILES or manifest.get("linked_sibling_files_count") != len(linked):
        raise RuntimeError(f"Expected {EXPECTED_LINKED_SIBLING_FILES} linked sibling files, got {len(linked)}")
    for rel, meta in linked.items():
        target = repo_root / rel
        if not target.is_file():
            raise RuntimeError(f"Missing linked sibling file: {rel}")
        if sha256_file(target) != meta["sha256"] or target.stat().st_size != meta["bytes"]:
            raise RuntimeError(f"Linked sibling pin mismatch for {rel}")

    # 3. Evaluate all 33 curated vectors across 5 groups
    vectors = manifest.get("vectors", {})
    per_group: dict[str, int] = {}

    for grp, exp_cnt in EXPECTED_VECTOR_COUNTS.items():
        items = vectors.get(grp, [])
        if len(items) != exp_cnt:
            raise RuntimeError(f"Vector group {grp}: expected {exp_cnt}, got {len(items)}")

    per_group["der_primitives"] = _eval_der_primitives(vectors["der_primitives"])
    certs_valid_n, cert_ctxs = _eval_x509_certs_valid(vectors["x509_certs_valid"])
    per_group["x509_certs_valid"] = certs_valid_n
    per_group["x509_certs_invalid"] = _eval_x509_certs_invalid(vectors["x509_certs_invalid"])
    crls_n, crl_ctxs = _eval_x509_crls(vectors["x509_crls"])
    per_group["x509_crls"] = crls_n
    per_group["relaxed_stream_and_null"] = _eval_relaxed_stream_and_null(
        vectors["relaxed_stream_and_null"], cert_ctxs, crl_ctxs
    )

    total_passed = sum(per_group.values())
    if total_passed != EXPECTED_TOTAL_VECTORS:
        raise RuntimeError(f"Expected {EXPECTED_TOTAL_VECTORS} passed vectors, got {total_passed}")

    return {
        "manifest_sha256": sha256_file(manifest_path),
        "upstream_commit": EXPECTED_UPSTREAM_COMMIT,
        "license_verified": license_verified,
        "upstream_src_files_verified": staged_src_count,
        "upstream_baseline_src_lines": baseline_src_lines,
        "staged_src_lines_current": staged_src_lines_current,
        "unmodified_upstream_files": sorted(unmodified_upstream_files),
        "hardened_files": sorted(hardened_files),
        "hardening_diff_doc_present": hardening_diff_doc_present,
        "sibling_manifests_verified": len(sib_manifests),
        "linked_sibling_files_verified": len(linked),
        "vector_counts": per_group,
        "vectors_passed": total_passed,
    }


# ---------------------------------------------------------------------------
# Constant / OID Synchronization and Hygiene Auditing
# ---------------------------------------------------------------------------


def _strip_c_comments(text: str) -> str:
    no_block = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", "", no_block)


def _strip_rocq_comments(src: str) -> str:
    out: list[str] = []
    i, depth, n = 0, 0, len(src)
    while i < n:
        if i + 1 < n and src[i] == "(" and src[i + 1] == "*":
            depth += 1
            i += 2
        elif i + 1 < n and src[i] == "*" and src[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def _parse_c_enum_val(code: str, name: str) -> int:
    m = re.search(rf"\b{re.escape(name)}\s*=\s*(0x[0-9a-fA-F]+|-?\d+)\b", code)
    if not m:
        raise RuntimeError(f"Could not locate C enum constant {name}")
    return int(m.group(1), 0)


def verify_c_oid_and_constant_sync(case_dir: pathlib.Path) -> dict[str, Any]:
    c_dir = case_dir / "c"
    common_h = (c_dir / "x509-common.h").read_text(encoding="utf-8")
    common_c = (c_dir / "x509-common.c").read_text(encoding="utf-8")
    cert_c = (c_dir / "x509-cert-parser.c").read_text(encoding="utf-8")

    code_h = _strip_c_comments(common_h)
    for cname, exp in LOCKED_C_ENUMS.items():
        got = _parse_c_enum_val(code_h, cname)
        if got != exp:
            raise RuntimeError(f"x509-common.h enum {cname}: got {got}, expected {exp}")

    # Verify key DER OID byte arrays in x509-common.c and x509-cert-parser.c
    combined_c = common_c + "\n" + cert_c
    oids_checked = 0
    for oid_name, oid_bytes in LOCKED_DER_OIDS.items():
        pat = r"\s*,\s*".join(rf"0x0*{b:x}\b" for b in oid_bytes)
        if not re.search(pat, combined_c, flags=re.IGNORECASE):
            raise RuntimeError(f"Missing DER OID byte sequence for {oid_name} in c/x509-*.c")
        oids_checked += 1

    # Verify c/x509-config.h keeps all 20 ANSSI TEMPORARY_LAXIST_* definitions verbatim
    config_h = _strip_c_comments((c_dir / "x509-config.h").read_text(encoding="utf-8"))
    for knob in REQUIRED_TEMPORARY_LAXIST_MACROS:
        if not re.search(rf"^\s*#define\s+{re.escape(knob)}\s*$", config_h, flags=re.MULTILINE):
            raise RuntimeError(f"Missing required ANSSI default knob #define {knob} in c/x509-config.h")
        if re.search(rf"^\s*#undef\s+{re.escape(knob)}\b", config_h, flags=re.MULTILINE):
            raise RuntimeError(f"Forbidden #undef {knob} in c/x509-config.h")

    return {
        "c_enums_verified": len(LOCKED_C_ENUMS),
        "der_oids_verified": oids_checked,
        "temporary_laxist_knobs_verified": len(REQUIRED_TEMPORARY_LAXIST_MACROS),
    }


def _load_manifest_der_vectors(case_dir: pathlib.Path) -> dict[str, bytes]:
    manifest_path = case_dir / "reference" / "ANSSI_X509_MANIFEST.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    vectors = manifest.get("vectors", {})
    by_id: dict[str, bytes] = {}
    for group in ("x509_certs_valid", "x509_certs_invalid", "x509_crls", "relaxed_stream_and_null"):
        for item in vectors.get(group, []):
            der_hex = item.get("der_hex")
            if isinstance(der_hex, str) and der_hex:
                by_id[str(item["id"])] = bytes.fromhex(der_hex)
    return by_id


def _eval_rocq_byte_list_expr(expr: str, env: dict[str, bytes]) -> bytes:
    """Evaluate a constructive Rocq list Z byte expression using [], ::, ++, firstn, skipn."""
    expr = expr.strip()
    if "++" in expr:
        parts = [p.strip() for p in expr.split("++")]
        return b"".join(_eval_rocq_byte_list_expr(p, env) for p in parts)
    if "::" in expr:
        head_s, tail_s = expr.split("::", 1)
        b_val = int(head_s.strip(), 0)
        if not (0 <= b_val <= 255):
            raise RuntimeError(f"Rocq byte literal out of range: {b_val}")
        return bytes([b_val]) + _eval_rocq_byte_list_expr(tail_s, env)
    if expr.startswith("[") and expr.endswith("]"):
        inner = expr[1:-1].strip()
        if not inner:
            return b""
        vals = [int(tok.strip(), 0) for tok in inner.split(";") if tok.strip()]
        if any(not (0 <= v <= 255) for v in vals):
            raise RuntimeError(f"Rocq list byte out of range in {expr[:60]!r}")
        return bytes(vals)
    m_fn = re.fullmatch(r"(firstn|skipn)\s+(\d+)\s+([A-Za-z_][A-Za-z0-9_]*)", expr)
    if m_fn:
        op, count_s, ref_name = m_fn.group(1), m_fn.group(2), m_fn.group(3)
        if ref_name not in env:
            raise RuntimeError(f"Unresolved Rocq vector reference {ref_name!r} in {expr!r}")
        n = int(count_s)
        return env[ref_name][:n] if op == "firstn" else env[ref_name][n:]
    if expr in env:
        return env[expr]
    raise RuntimeError(f"Unsupported Rocq byte-list expression: {expr[:80]!r}")


def verify_rocq_4way_sync(case_dir: pathlib.Path, manifest_der_by_id: dict[str, bytes]) -> tuple[int, int, int]:
    """Verify Rocq constants, DER OIDs, and vec_* definitions against C and the manifest."""
    rocq_dir = case_dir / "rocq"
    der_v = _strip_rocq_comments((rocq_dir / "DerCodecSpec.v").read_text(encoding="utf-8"))
    x509_v = _strip_rocq_comments((rocq_dir / "X509GrammarSpec.v").read_text(encoding="utf-8"))
    neg_v = _strip_rocq_comments((rocq_dir / "NegativeWitnesses.v").read_text(encoding="utf-8"))

    # 1. Verify every constant in LOCKED_C_ENUMS matches DerCodecSpec.v / X509GrammarSpec.v
    combined_defs = der_v + "\n" + x509_v
    z_defs: dict[str, int] = {}
    for m in re.finditer(r"\bDefinition\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*Z\s*:=\s*(-?\d+)\s*\.", combined_defs):
        z_defs[m.group(1)] = int(m.group(2), 10)

    rocq_constants_verified = 0
    for c_name, exp_val in LOCKED_C_ENUMS.items():
        r_name = ROCQ_ENUM_NAME_OVERRIDES.get(c_name, c_name)
        if r_name not in z_defs:
            raise RuntimeError(f"Missing Rocq Z constant {r_name} (mapped from C enum {c_name})")
        if z_defs[r_name] != exp_val:
            raise RuntimeError(f"Rocq constant {r_name}: got {z_defs[r_name]}, expected {exp_val}")
        rocq_constants_verified += 1

    # 2. Verify every DER OID in LOCKED_DER_OIDS matches X509GrammarSpec.v
    list_def_re = re.compile(
        r"\bDefinition\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*list\s+Z\s*:=\s*(.*?)\.",
        re.DOTALL,
    )
    oid_defs: dict[str, bytes] = {}
    for m in list_def_re.finditer(x509_v):
        name, body = m.group(1), m.group(2)
        if name.startswith("oid_"):
            oid_defs[name] = _eval_rocq_byte_list_expr(body, oid_defs)

    rocq_oids_verified = 0
    for oid_name, exp_bytes in LOCKED_DER_OIDS.items():
        if oid_name not in oid_defs:
            raise RuntimeError(f"Missing Rocq OID definition {oid_name} in rocq/X509GrammarSpec.v")
        if oid_defs[oid_name] != exp_bytes:
            raise RuntimeError(
                f"Rocq OID {oid_name} mismatch: got {oid_defs[oid_name].hex()}, expected {exp_bytes.hex()}"
            )
        rocq_oids_verified += 1

    # 3. Verify every vec_* byte list in X509GrammarSpec.v and NegativeWitnesses.v matches manifest
    vec_env: dict[str, bytes] = {}
    verified_manifest_ids: set[str] = set()
    for src_name, src_text in (("X509GrammarSpec.v", x509_v), ("NegativeWitnesses.v", neg_v)):
        for m in list_def_re.finditer(src_text):
            vname, body = m.group(1), m.group(2)
            if not vname.startswith("vec_"):
                continue
            actual_bytes = _eval_rocq_byte_list_expr(body, vec_env)
            vec_env[vname] = actual_bytes
            manifest_id = vname[4:]
            if manifest_id in manifest_der_by_id:
                expected_bytes = manifest_der_by_id[manifest_id]
                if actual_bytes != expected_bytes:
                    raise RuntimeError(
                        f"Rocq vector {src_name}:{vname} byte mismatch vs manifest {manifest_id} "
                        f"(len {len(actual_bytes)} vs {len(expected_bytes)})"
                    )
                verified_manifest_ids.add(manifest_id)

    expected_rocq_manifest_ids = {k for k in manifest_der_by_id if k != "relaxed_non_sequence_returns_1"}
    missing_rocq_vecs = sorted(expected_rocq_manifest_ids - verified_manifest_ids)
    if missing_rocq_vecs:
        raise RuntimeError(f"Manifest DER vectors missing from Rocq vec_* definitions: {missing_rocq_vecs}")

    return (rocq_constants_verified, rocq_oids_verified, len(verified_manifest_ids))


def verify_c_harness_vector_sync(case_dir: pathlib.Path, manifest_der_by_id: dict[str, bytes]) -> int:
    """Verify every HEX_CERT_*/HEX_CRL_*/HEX_RELAXED_* in kat_harness and VEC_* in certc_harness."""
    c_dir = case_dir / "c"
    verified = 0

    # 1. c/anssi_x509_kat_harness.c HEX_{CERT,CRL,RELAXED}_* strings
    kat_src = _strip_c_comments((c_dir / "anssi_x509_kat_harness.c").read_text(encoding="utf-8"))
    kat_pat = re.compile(
        r"static\s+const\s+char\s+(HEX_(?:CERT|CRL|RELAXED)_[A-Z0-9_]+)\s*\[\s*\]\s*=\s*(.*?);",
        re.DOTALL,
    )
    kat_found: dict[str, bytes] = {}
    for m in kat_pat.finditer(kat_src):
        sym = m.group(1)
        literals = re.findall(r'"([^"]*)"', m.group(2))
        hex_str = "".join(literals)
        if not hex_str:
            raise RuntimeError(f"Empty hex string literal for {sym} in anssi_x509_kat_harness.c")
        kat_found[sym] = bytes.fromhex(hex_str)

    unmapped_kat = sorted(set(kat_found.keys()) - set(KAT_HEX_TO_MANIFEST_ID.keys()))
    if unmapped_kat:
        raise RuntimeError(f"Unmapped HEX_* vector constants in anssi_x509_kat_harness.c: {unmapped_kat}")
    for sym, mid in KAT_HEX_TO_MANIFEST_ID.items():
        if sym not in kat_found:
            raise RuntimeError(f"Missing expected constant {sym} in anssi_x509_kat_harness.c")
        if kat_found[sym] != manifest_der_by_id[mid]:
            raise RuntimeError(f"KAT harness {sym} byte mismatch vs manifest {mid}")
        verified += 1

    # 2. c/anssi_x509_certc_harness.c VEC_* byte arrays
    certc_src = _strip_c_comments((c_dir / "anssi_x509_certc_harness.c").read_text(encoding="utf-8"))
    certc_pat = re.compile(
        r"static\s+const\s+uint8_t\s+(VEC_[A-Z0-9_]+)\s*\[\s*(\d+)\s*\]\s*=\s*\{(.*?)\}\s*;",
        re.DOTALL,
    )
    certc_found: dict[str, bytes] = {}
    for m in certc_pat.finditer(certc_src):
        sym = m.group(1)
        declared_len = int(m.group(2))
        toks = re.findall(r"0x[0-9a-fA-F]+|\d+", m.group(3))
        vals = [int(t, 0) for t in toks]
        if len(vals) != declared_len:
            raise RuntimeError(f"certc harness {sym} length mismatch: declared {declared_len}, parsed {len(vals)}")
        if any(not (0 <= v <= 255) for v in vals):
            raise RuntimeError(f"certc harness {sym} contains out-of-range byte")
        certc_found[sym] = bytes(vals)

    unmapped_certc = sorted(set(certc_found.keys()) - set(CERTC_VEC_TO_MANIFEST_ID.keys()))
    if unmapped_certc:
        raise RuntimeError(f"Unmapped VEC_* byte arrays in anssi_x509_certc_harness.c: {unmapped_certc}")
    for sym, mid in CERTC_VEC_TO_MANIFEST_ID.items():
        if sym not in certc_found:
            raise RuntimeError(f"Missing expected byte array {sym} in anssi_x509_certc_harness.c")
        if certc_found[sym] != manifest_der_by_id[mid]:
            raise RuntimeError(f"certc harness {sym} byte mismatch vs manifest {mid}")
        verified += 1

    return verified


def audit_hygiene_and_rocq_sync(case_dir: pathlib.Path, eval_only: bool) -> dict[str, Any]:
    c_dir = case_dir / "c"
    rocq_dir = case_dir / "rocq"

    # 1. Zero solver caches
    for cache_ext in ("*.lia.cache", "*.nia.cache", "*.nra.cache"):
        found = list(case_dir.rglob(cache_ext))
        if found:
            raise RuntimeError(f"Solver cache file found: {found[0]}")

    # 2. Closed ACSL hygiene across all c/*.[ch]
    all_c_files = sorted(c_dir.glob("*.[ch]"))
    for cf in all_c_files:
        raw = cf.read_bytes()
        if b"\r" in raw:
            raise RuntimeError(f"CRLF detected in {cf.name}")
        txt = raw.decode("utf-8")
        if EMOJI_RE.search(txt):
            raise RuntimeError(f"Emoji detected in {cf.name}")
        for blk in re.findall(r"/\*@(.*?)\*/", txt, flags=re.DOTALL):
            if "/*" in blk:
                raise RuntimeError(f"Nested /* comment inside ACSL block in {cf.name}")
            blk_no_comments = re.sub(r"//[^\n]*", "", blk)
            if re.search(r"\b(?:axiom|axiomatic|admit|lemma)\b", blk_no_comments):
                raise RuntimeError(f"Forbidden ACSL keyword (axiom/axiomatic/admit/lemma) in {cf.name}")
        for line_annot in re.findall(r"^\s*//@([^\n]*)", txt, flags=re.MULTILINE):
            if re.search(r"\b(?:axiom|axiomatic|admit|lemma)\b", line_annot):
                raise RuntimeError(f"Forbidden ACSL line keyword in {cf.name}")

    # 3. LF, zero emojis, and explicit relative links across scripts, JSON, and Markdown
    text_exts = {".py", ".sh", ".json", ".md", ".v"}
    checked_text_files = 0
    md_files_checked = 0
    for path in sorted(case_dir.rglob("*")):
        if not path.is_file() or path.suffix not in text_exts:
            continue
        raw = path.read_bytes()
        if b"\r" in raw:
            raise RuntimeError(f"CRLF detected in {path.relative_to(case_dir).as_posix()}")
        txt = raw.decode("utf-8")
        if EMOJI_RE.search(txt):
            raise RuntimeError(f"Emoji detected in {path.relative_to(case_dir).as_posix()}")
        checked_text_files += 1
        if path.suffix == ".md":
            md_files_checked += 1
            for link in re.findall(r"\]\(([^)]+)\)", txt):
                if link.startswith(("http://", "https://", "mailto:", "#", "./", "../")):
                    continue
                raise RuntimeError(
                    f"Non-relative Markdown link '{link}' in {path.relative_to(case_dir).as_posix()} (must start with ./ or ../)"
                )

    # 4. Rocq 9.2 hygiene & real 4-way constant/OID/vector sync + C harness vector sync
    v_files = sorted(rocq_dir.glob("*.v")) if rocq_dir.is_dir() else []
    rocq_checked = 0
    rocq_constants_verified = 0
    rocq_oids_verified = 0
    rocq_vectors_verified = 0
    c_harness_vectors_verified = 0
    if v_files and not eval_only:
        always_forbidden_rocq = re.compile(
            r"\b(Admitted|admit|Give_up|Unsafe|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures)\b"
            r"|Type\s+in\s+Type|Declare\s+ML\s+Module"
        )
        sec_stmt_rocq = re.compile(r"\b(Section|End|Variable|Variables|Hypothesis|Hypotheses)\b")
        for vf in v_files:
            stripped = _strip_rocq_comments(vf.read_text(encoding="utf-8"))
            m_forb = always_forbidden_rocq.search(stripped)
            if m_forb is not None:
                raise RuntimeError(f"Forbidden Rocq construct '{m_forb.group(0)}' in {vf.name}")
            sec_depth = 0
            for tok in sec_stmt_rocq.finditer(stripped):
                word = tok.group(1)
                if word == "Section":
                    sec_depth += 1
                elif word == "End":
                    sec_depth -= 1
                    if sec_depth < 0:
                        raise RuntimeError(f"Unmatched End in {vf.name}")
                elif sec_depth <= 0:
                    raise RuntimeError(f"Top-level axiom-like '{word}' outside Section in {vf.name}")
            if sec_depth != 0:
                raise RuntimeError(f"Unclosed Section in {vf.name}")
            rocq_checked += 1

        manifest_der_by_id = _load_manifest_der_vectors(case_dir)
        rocq_constants_verified, rocq_oids_verified, rocq_vectors_verified = verify_rocq_4way_sync(
            case_dir, manifest_der_by_id
        )
        c_harness_vectors_verified = verify_c_harness_vector_sync(case_dir, manifest_der_by_id)

    return {
        "c_files_scanned": len(all_c_files),
        "text_files_checked_lf_no_emoji": checked_text_files,
        "markdown_files_checked": md_files_checked,
        "rocq_files_checked": rocq_checked,
        "rocq_constants_verified": rocq_constants_verified,
        "rocq_oids_verified": rocq_oids_verified,
        "rocq_vectors_verified": rocq_vectors_verified,
        "c_harness_vectors_verified": c_harness_vectors_verified,
        "zero_acsl_axioms_or_lemmas": True,
        "zero_nested_acsl_comments": True,
    }


# ---------------------------------------------------------------------------
# SHA256SUMS Management (reports/SHA256SUMS.json)
# ---------------------------------------------------------------------------


def collect_pin_files(case_dir: pathlib.Path) -> dict[str, dict[str, Any]]:
    entries: dict[str, dict[str, Any]] = {}
    patterns = [
        "reference/LICENSE",
        "reference/ANSSI_X509_MANIFEST.json",
        "reference/UPSTREAM_HARDENING_DIFF.md",
        "c/*.h",
        "c/*.c",
        "rocq/dune-project",
        "rocq/dune",
        "rocq/*.v",
        "rocq/verify.sh",
        "wp_scripts/**/*",
        "scripts/*.sh",
        "scripts/*.py",
        "tests/*.py",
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
    payload = {"schema_version": "1.0", "file_count": len(files), "files": files}
    sums_path.write_bytes((json.dumps(payload, indent=2) + "\n").encode("utf-8"))
    return sums_path


def verify_sha256sums(case_dir: pathlib.Path) -> dict[str, Any]:
    sums_path = case_dir / "reports" / "SHA256SUMS.json"
    if not sums_path.is_file():
        raise RuntimeError(f"Missing {sums_path}")
    data = json.loads(sums_path.read_text(encoding="utf-8"))
    files = data.get("files", {})
    if data.get("file_count") != len(files):
        raise RuntimeError(f"SHA256SUMS file_count mismatch: {data.get('file_count')} != {len(files)}")
    expected_files = collect_pin_files(case_dir)
    if set(files.keys()) != set(expected_files.keys()):
        missing = sorted(set(expected_files.keys()) - set(files.keys()))
        extra = sorted(set(files.keys()) - set(expected_files.keys()))
        raise RuntimeError(f"SHA256SUMS keyset mismatch: missing={missing[:10]}, extra={extra[:10]}")
    mismatches: list[str] = []
    for rel, meta in files.items():
        p = case_dir / rel
        if not p.is_file():
            mismatches.append(f"missing:{rel}")
            continue
        if p.stat().st_size != meta.get("bytes"):
            mismatches.append(f"bytes:{rel}")
        if sha256_file(p) != meta["sha256"]:
            mismatches.append(f"sha:{rel}")
    if mismatches:
        raise RuntimeError(f"SHA256SUMS verification failed: {mismatches[:10]}")
    return {"verified_files": len(files), "status": "passed"}


def verify_primitives_selftest() -> dict[str, Any]:
    empty_sha384 = hashlib.sha384(b"").hexdigest()
    if empty_sha384 != (
        "38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da274edebfe76f65fbd51ad2f14898b95b"
    ):
        raise RuntimeError("SHA-384 empty digest mismatch")
    if not ec_is_on_curve(P384_P, P384_A, P384_B, P384_GX, P384_GY):
        raise RuntimeError("NIST P-384 base point not on curve")
    if not ec_is_on_curve(P256_P, P256_A, P256_B, P256_GX, P256_GY):
        raise RuntimeError("NIST P-256 base point not on curve")
    return {"sha384_empty": "ok", "p384_generator": "ok", "p256_generator": "ok"}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Specification-sync auditor and pure-Python DER/X.509/CRL/P-384 evaluator for ANSSI x509-parser."
    )
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--write-sums", action="store_true", help="Write reports/SHA256SUMS.json")
    parser.add_argument("--verify-sums", action="store_true", help="Verify reports/SHA256SUMS.json")
    parser.add_argument("--eval-only", action="store_true", help="Skip Rocq file checks when running Phase 1 eval only")
    args = parser.parse_args(argv)

    case_dir = pathlib.Path(__file__).resolve().parent.parent
    prim_info = verify_primitives_selftest()
    manifest_info = verify_manifest_and_vectors(case_dir, require_hardening_diff=args.verify_sums)
    c_sync_info = verify_c_oid_and_constant_sync(case_dir)
    hygiene_info = audit_hygiene_and_rocq_sync(case_dir, eval_only=args.eval_only)

    sums_info: dict[str, Any] | None = None
    if args.verify_sums:
        sums_info = verify_sha256sums(case_dir)

    report = {
        "status": "passed",
        "eval_only": args.eval_only,
        "primitives_selftest": prim_info,
        "manifest_evaluation": manifest_info,
        "c_oid_and_constant_sync": c_sync_info,
        "hygiene_and_rocq_sync": hygiene_info,
        "sha256sums_verified": sums_info,
    }
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

    if args.write_sums:
        sums_path = write_sha256sums(case_dir)
        print(f"[spec-sync] Wrote {sums_path.name}.")

    print(
        f"[spec-sync] PASSED: "
        f"upstream={manifest_info['upstream_src_files_verified']}/{EXPECTED_UPSTREAM_SRC_FILES} "
        f"(baseline={manifest_info['upstream_baseline_src_lines']} LOC, "
        f"current={manifest_info['staged_src_lines_current']} LOC, "
        f"hardened={len(manifest_info['hardened_files'])}), "
        f"sibling_pins={manifest_info['linked_sibling_files_verified']}/{EXPECTED_LINKED_SIBLING_FILES}, "
        f"enums={c_sync_info['c_enums_verified']}, "
        f"oids={c_sync_info['der_oids_verified']}, "
        f"knobs={c_sync_info['temporary_laxist_knobs_verified']}, "
        f"rocq_sync=({hygiene_info['rocq_constants_verified']}c/{hygiene_info['rocq_oids_verified']}o/{hygiene_info['rocq_vectors_verified']}v), "
        f"c_harness_vecs={hygiene_info['c_harness_vectors_verified']}, "
        f"vectors={manifest_info['vectors_passed']}/{EXPECTED_TOTAL_VECTORS}."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
