#!/usr/bin/env python3
"""Independent 4-way specification-sync auditor and pure-Python evaluator for
Case Study #11: Full TLS 1.3 CNSA 2.0 1-RTT Handshake + Record + KeyUpdate
Protocol State Machine (RFC 8446 + RFC 10024 + draft-ietf-tls-mldsa +
custom raw ML-DSA-87 public-key profile inspired by RFC 7250).

Audits:
  1. Offline provenance manifest (reference/RFC8446_CNSA2_MANIFEST.json):
     - SHA-256 + byte-size pins for all 69 linked read-only C99 and Rocq 9.2
       library files across all 6 sibling case studies:
       p384-case-study, sha3-kdf-case-study, mlkem1024-case-study,
       secp384r1-mlkem1024-case-study, aes256-gcm-case-study, mldsa87-case-study.
     - SHA-256 + byte-size pins for sibling provenance manifests.
     - Upstream NIST ACVP TLS-v1.3-KDF-RFC8446 (SHA2-384) reference vectors.
  2. Zero-dependency pure-Python evaluator (stdlib only):
     - SEC 1 / SP 800-56Ar3 P-384 ECDH
     - NIST FIPS 203 ML-KEM-1024
     - IETF RFC 10024 SecP384r1MLKEM1024 (IANA group 0x11ED)
     - IETF RFC 8446 Section 7.1/7.2/7.3 TLS_AES_256_GCM_SHA384 HKDF-SHA-384
       (including Finished MAC and "traffic upd" KeyUpdate ratchet)
     - FIPS 197 AES-256 + NIST SP 800-38D AES-256-GCM + RFC 8446 Record AEAD
     - NIST FIPS 204 ML-DSA-87 (pure Algorithm 2/3 signing & verification)
     - Strict canonical RFC 8446 + RFC 7250 RPK wire codecs & monotonic FSM
     - Direct evaluation of all 31 curated manifest vectors across 6 groups.
  3. 4-way synchronization across Manifest/Python, C99 (c/tls13_cnsa2_types.h &
     c/*.c), ACSL (c/*_spec.h), and Rocq 9.2 (rocq/*.v) (Phase 2 C/ACSL/Rocq
     checks skipped when --eval-only is passed).
  4. Computation and verification of reports/SHA256SUMS.json.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import hmac
import json
import pathlib
import re
import struct
from typing import Any

# ---------------------------------------------------------------------------
# Locked Protocol, Algorithm, Wire-Size, State, and Error Constants
# ---------------------------------------------------------------------------

EXPECTED_LINKED_SIBLING_FILES = 69
EXPECTED_VECTOR_COUNTS: dict[str, int] = {
    "wire_codecs": 6,
    "downgrade_and_validation": 7,
    "finished_and_key_update": 5,
    "server_auth_handshake": 4,
    "mtls_handshake": 3,
    "state_machine_attacks": 6,
}
EXPECTED_TOTAL_VECTORS = sum(EXPECTED_VECTOR_COUNTS.values())

# Versions & CNSA 2.0 code points
TLS13_LEGACY_VERSION = 0x0303
TLS13_VERSION = 0x0304
TLS13_CNSA2_CIPHER_SUITE = 0x1302
TLS13_CNSA2_GROUP_ID = 0x11ED
TLS13_SIG_ALG_MLDSA87 = 0x0906

# Record ContentTypes
TLS13_CT_ALERT = 0x15
TLS13_CT_HANDSHAKE = 0x16
TLS13_CT_APPLICATION_DATA = 0x17

# Alert levels & descriptions
TLS13_ALERT_WARNING = 1
TLS13_ALERT_FATAL = 2
TLS13_ALERT_CLOSE_NOTIFY = 0
TLS13_ALERT_UNEXPECTED_MESSAGE = 10
TLS13_ALERT_BAD_RECORD_MAC = 20
TLS13_ALERT_RECORD_OVERFLOW = 22
TLS13_ALERT_ILLEGAL_PARAMETER = 47
TLS13_ALERT_DECODE_ERROR = 50
TLS13_ALERT_DECRYPT_ERROR = 51
TLS13_ALERT_PROTOCOL_VERSION = 70

# Handshake message types
TLS13_HS_CLIENT_HELLO = 1
TLS13_HS_SERVER_HELLO = 2
TLS13_HS_ENCRYPTED_EXTENSIONS = 8
TLS13_HS_CERTIFICATE = 11
TLS13_HS_CERTIFICATE_REQUEST = 13
TLS13_HS_CERTIFICATE_VERIFY = 15
TLS13_HS_FINISHED = 20
TLS13_HS_KEY_UPDATE = 24

# Extension types
TLS13_EXT_SUPPORTED_GROUPS = 0x000A
TLS13_EXT_SIGNATURE_ALGORITHMS = 0x000D
TLS13_EXT_SUPPORTED_VERSIONS = 0x002B
TLS13_EXT_KEY_SHARE = 0x0033

# Canonical wire sizes
TLS13_HS_HDR_LEN = 4
TLS13_RANDOM_LEN = 32
TLS13_DOWNGRADE_SENTINEL_LEN = 8
TLS13_CV_PAD_LEN = 64
TLS13_CV_CONTEXT_LEN = 33
TLS13_CV_INPUT_LEN = 146
TLS13_FINISHED_LEN = 48
TLS13_FINISHED_MSG_LEN = 52
TLS13_CH_BODY_LEN = 1741
TLS13_CH_MSG_LEN = 1745
TLS13_SH_BODY_LEN = 1719
TLS13_SH_MSG_LEN = 1723
TLS13_EE_BODY_LEN = 2
TLS13_EE_MSG_LEN = 6
TLS13_CR_BODY_LEN = 11
TLS13_CR_MSG_LEN = 15
TLS13_CERT_BODY_LEN = 2601
TLS13_CERT_MSG_LEN = 2605
TLS13_CV_BODY_LEN = 4631
TLS13_CV_MSG_LEN = 4635
TLS13_KEY_UPDATE_BODY_LEN = 1
TLS13_KEY_UPDATE_MSG_LEN = 5
TLS13_KEY_UPDATE_NOT_REQUESTED = 0
TLS13_KEY_UPDATE_REQUESTED = 1
TLS13_MAX_KEY_UPDATES = 16
TLS13_ALERT_LEN = 2
TLS13_MAX_HS_RECORD_LEN = 4656
TLS13_MAX_APP_PAYLOAD_LEN = 4096
TLS13_MAX_APP_SEQ = 16777216

# Downgrade sentinels, HRR magic random, and CV context strings
TLS13_DOWNGRADE_TLS12 = b"DOWNGRD\x01"
TLS13_DOWNGRADE_TLS11 = b"DOWNGRD\x00"
TLS13_HRR_RANDOM = bytes.fromhex("cf21ad74e59a6111be1d8c021e65b891c2a211167abb8c5e079e09e2c8a8339c")
TLS13_CV_SERVER_CONTEXT = b"TLS 1.3, server CertificateVerify"
TLS13_CV_CLIENT_CONTEXT = b"TLS 1.3, client CertificateVerify"

# Roles & strict monotonic FSM states
TLS13_ROLE_CLIENT = 0
TLS13_ROLE_SERVER = 1

TLS13_ST_INIT = 0
TLS13_ST_C_WAIT_SH = 1
TLS13_ST_C_WAIT_EE = 2
TLS13_ST_C_WAIT_CR_OR_CERT = 3
TLS13_ST_C_WAIT_CERT = 4
TLS13_ST_C_WAIT_CV = 5
TLS13_ST_C_WAIT_FIN = 6
TLS13_ST_C_READY_FINISH = 7
TLS13_ST_S_WAIT_CH = 10
TLS13_ST_S_WAIT_CLIENT_CERT = 11
TLS13_ST_S_WAIT_CLIENT_CV = 12
TLS13_ST_S_WAIT_CLIENT_FIN = 13
TLS13_ST_CONNECTED = 20
TLS13_ST_CLOSED = 21
TLS13_ST_ERROR = 22

# Negative error codes
TLS13_OK = 0
TLS13_ERR_INVALID_ARG = -1
TLS13_ERR_STATE = -2
TLS13_ERR_DECODE = -3
TLS13_ERR_UNSUPPORTED_VERSION = -4
TLS13_ERR_UNSUPPORTED_CIPHER = -5
TLS13_ERR_UNSUPPORTED_GROUP = -6
TLS13_ERR_UNSUPPORTED_SIGALG = -7
TLS13_ERR_DOWNGRADE = -8
TLS13_ERR_HRR_REJECTED = -9
TLS13_ERR_CRYPTO = -10
TLS13_ERR_BAD_SIGNATURE = -11
TLS13_ERR_BAD_FINISHED = -12
TLS13_ERR_BAD_RECORD_MAC = -13
TLS13_ERR_KEY_UPDATE_LIMIT = -14
TLS13_ERR_PEER_PK_MISMATCH = -15
TLS13_ERR_ALERT_RECEIVED = -16
TLS13_ERR_UNEXPECTED_MSG = -17

LOCKED_C_MACROS: dict[str, int] = {
    "TLS13_LEGACY_VERSION": TLS13_LEGACY_VERSION,
    "TLS13_VERSION": TLS13_VERSION,
    "TLS13_CNSA2_CIPHER_SUITE": TLS13_CNSA2_CIPHER_SUITE,
    "TLS13_CNSA2_GROUP_ID": TLS13_CNSA2_GROUP_ID,
    "TLS13_SIG_ALG_MLDSA87": TLS13_SIG_ALG_MLDSA87,
    "TLS13_CT_ALERT": TLS13_CT_ALERT,
    "TLS13_CT_HANDSHAKE": TLS13_CT_HANDSHAKE,
    "TLS13_CT_APPLICATION_DATA": TLS13_CT_APPLICATION_DATA,
    "TLS13_ALERT_WARNING": TLS13_ALERT_WARNING,
    "TLS13_ALERT_FATAL": TLS13_ALERT_FATAL,
    "TLS13_ALERT_CLOSE_NOTIFY": TLS13_ALERT_CLOSE_NOTIFY,
    "TLS13_ALERT_UNEXPECTED_MESSAGE": TLS13_ALERT_UNEXPECTED_MESSAGE,
    "TLS13_ALERT_BAD_RECORD_MAC": TLS13_ALERT_BAD_RECORD_MAC,
    "TLS13_ALERT_RECORD_OVERFLOW": TLS13_ALERT_RECORD_OVERFLOW,
    "TLS13_ALERT_ILLEGAL_PARAMETER": TLS13_ALERT_ILLEGAL_PARAMETER,
    "TLS13_ALERT_DECODE_ERROR": TLS13_ALERT_DECODE_ERROR,
    "TLS13_ALERT_DECRYPT_ERROR": TLS13_ALERT_DECRYPT_ERROR,
    "TLS13_ALERT_PROTOCOL_VERSION": TLS13_ALERT_PROTOCOL_VERSION,
    "TLS13_HS_CLIENT_HELLO": TLS13_HS_CLIENT_HELLO,
    "TLS13_HS_SERVER_HELLO": TLS13_HS_SERVER_HELLO,
    "TLS13_HS_ENCRYPTED_EXTENSIONS": TLS13_HS_ENCRYPTED_EXTENSIONS,
    "TLS13_HS_CERTIFICATE": TLS13_HS_CERTIFICATE,
    "TLS13_HS_CERTIFICATE_REQUEST": TLS13_HS_CERTIFICATE_REQUEST,
    "TLS13_HS_CERTIFICATE_VERIFY": TLS13_HS_CERTIFICATE_VERIFY,
    "TLS13_HS_FINISHED": TLS13_HS_FINISHED,
    "TLS13_HS_KEY_UPDATE": TLS13_HS_KEY_UPDATE,
    "TLS13_EXT_SUPPORTED_GROUPS": TLS13_EXT_SUPPORTED_GROUPS,
    "TLS13_EXT_SIGNATURE_ALGORITHMS": TLS13_EXT_SIGNATURE_ALGORITHMS,
    "TLS13_EXT_SUPPORTED_VERSIONS": TLS13_EXT_SUPPORTED_VERSIONS,
    "TLS13_EXT_KEY_SHARE": TLS13_EXT_KEY_SHARE,
    "TLS13_HS_HDR_LEN": TLS13_HS_HDR_LEN,
    "TLS13_RANDOM_LEN": TLS13_RANDOM_LEN,
    "TLS13_DOWNGRADE_SENTINEL_LEN": TLS13_DOWNGRADE_SENTINEL_LEN,
    "TLS13_CV_PAD_LEN": TLS13_CV_PAD_LEN,
    "TLS13_CV_CONTEXT_LEN": TLS13_CV_CONTEXT_LEN,
    "TLS13_CV_INPUT_LEN": TLS13_CV_INPUT_LEN,
    "TLS13_FINISHED_LEN": TLS13_FINISHED_LEN,
    "TLS13_FINISHED_MSG_LEN": TLS13_FINISHED_MSG_LEN,
    "TLS13_CH_BODY_LEN": TLS13_CH_BODY_LEN,
    "TLS13_CH_MSG_LEN": TLS13_CH_MSG_LEN,
    "TLS13_SH_BODY_LEN": TLS13_SH_BODY_LEN,
    "TLS13_SH_MSG_LEN": TLS13_SH_MSG_LEN,
    "TLS13_EE_BODY_LEN": TLS13_EE_BODY_LEN,
    "TLS13_EE_MSG_LEN": TLS13_EE_MSG_LEN,
    "TLS13_CR_BODY_LEN": TLS13_CR_BODY_LEN,
    "TLS13_CR_MSG_LEN": TLS13_CR_MSG_LEN,
    "TLS13_CERT_BODY_LEN": TLS13_CERT_BODY_LEN,
    "TLS13_CERT_MSG_LEN": TLS13_CERT_MSG_LEN,
    "TLS13_CV_BODY_LEN": TLS13_CV_BODY_LEN,
    "TLS13_CV_MSG_LEN": TLS13_CV_MSG_LEN,
    "TLS13_KEY_UPDATE_BODY_LEN": TLS13_KEY_UPDATE_BODY_LEN,
    "TLS13_KEY_UPDATE_MSG_LEN": TLS13_KEY_UPDATE_MSG_LEN,
    "TLS13_KEY_UPDATE_NOT_REQUESTED": TLS13_KEY_UPDATE_NOT_REQUESTED,
    "TLS13_KEY_UPDATE_REQUESTED": TLS13_KEY_UPDATE_REQUESTED,
    "TLS13_MAX_KEY_UPDATES": TLS13_MAX_KEY_UPDATES,
    "TLS13_ALERT_LEN": TLS13_ALERT_LEN,
    "TLS13_MAX_HS_RECORD_LEN": TLS13_MAX_HS_RECORD_LEN,
    "TLS13_MAX_APP_PAYLOAD_LEN": TLS13_MAX_APP_PAYLOAD_LEN,
    "TLS13_MAX_APP_SEQ": TLS13_MAX_APP_SEQ,
    "TLS13_ROLE_CLIENT": TLS13_ROLE_CLIENT,
    "TLS13_ROLE_SERVER": TLS13_ROLE_SERVER,
    "TLS13_ST_INIT": TLS13_ST_INIT,
    "TLS13_ST_C_WAIT_SH": TLS13_ST_C_WAIT_SH,
    "TLS13_ST_C_WAIT_EE": TLS13_ST_C_WAIT_EE,
    "TLS13_ST_C_WAIT_CR_OR_CERT": TLS13_ST_C_WAIT_CR_OR_CERT,
    "TLS13_ST_C_WAIT_CERT": TLS13_ST_C_WAIT_CERT,
    "TLS13_ST_C_WAIT_CV": TLS13_ST_C_WAIT_CV,
    "TLS13_ST_C_WAIT_FIN": TLS13_ST_C_WAIT_FIN,
    "TLS13_ST_C_READY_FINISH": TLS13_ST_C_READY_FINISH,
    "TLS13_ST_S_WAIT_CH": TLS13_ST_S_WAIT_CH,
    "TLS13_ST_S_WAIT_CLIENT_CERT": TLS13_ST_S_WAIT_CLIENT_CERT,
    "TLS13_ST_S_WAIT_CLIENT_CV": TLS13_ST_S_WAIT_CLIENT_CV,
    "TLS13_ST_S_WAIT_CLIENT_FIN": TLS13_ST_S_WAIT_CLIENT_FIN,
    "TLS13_ST_CONNECTED": TLS13_ST_CONNECTED,
    "TLS13_ST_CLOSED": TLS13_ST_CLOSED,
    "TLS13_ST_ERROR": TLS13_ST_ERROR,
    "TLS13_OK": TLS13_OK,
    "TLS13_ERR_INVALID_ARG": TLS13_ERR_INVALID_ARG,
    "TLS13_ERR_STATE": TLS13_ERR_STATE,
    "TLS13_ERR_DECODE": TLS13_ERR_DECODE,
    "TLS13_ERR_UNSUPPORTED_VERSION": TLS13_ERR_UNSUPPORTED_VERSION,
    "TLS13_ERR_UNSUPPORTED_CIPHER": TLS13_ERR_UNSUPPORTED_CIPHER,
    "TLS13_ERR_UNSUPPORTED_GROUP": TLS13_ERR_UNSUPPORTED_GROUP,
    "TLS13_ERR_UNSUPPORTED_SIGALG": TLS13_ERR_UNSUPPORTED_SIGALG,
    "TLS13_ERR_DOWNGRADE": TLS13_ERR_DOWNGRADE,
    "TLS13_ERR_HRR_REJECTED": TLS13_ERR_HRR_REJECTED,
    "TLS13_ERR_CRYPTO": TLS13_ERR_CRYPTO,
    "TLS13_ERR_BAD_SIGNATURE": TLS13_ERR_BAD_SIGNATURE,
    "TLS13_ERR_BAD_FINISHED": TLS13_ERR_BAD_FINISHED,
    "TLS13_ERR_BAD_RECORD_MAC": TLS13_ERR_BAD_RECORD_MAC,
    "TLS13_ERR_KEY_UPDATE_LIMIT": TLS13_ERR_KEY_UPDATE_LIMIT,
    "TLS13_ERR_PEER_PK_MISMATCH": TLS13_ERR_PEER_PK_MISMATCH,
    "TLS13_ERR_ALERT_RECEIVED": TLS13_ERR_ALERT_RECEIVED,
    "TLS13_ERR_UNEXPECTED_MSG": TLS13_ERR_UNEXPECTED_MSG,
}

LOCKED_ROCQ_CONSTANTS: dict[str, int] = dict(LOCKED_C_MACROS)

LOCKED_BYTE_INIT_MACROS: dict[str, bytes] = {
    "TLS13_DOWNGRADE_TLS12_INIT": TLS13_DOWNGRADE_TLS12,
    "TLS13_DOWNGRADE_TLS11_INIT": TLS13_DOWNGRADE_TLS11,
    "TLS13_HRR_RANDOM_INIT": TLS13_HRR_RANDOM,
    "TLS13_CV_SERVER_CONTEXT_INIT": TLS13_CV_SERVER_CONTEXT,
    "TLS13_CV_CLIENT_CONTEXT_INIT": TLS13_CV_CLIENT_CONTEXT,
}

REQUIRED_CONN_FIELDS: tuple[str, ...] = (
    "role",
    "state",
    "require_client_auth",
    "cert_requested",
    "peer_cert_received",
    "peer_cv_verified",
    "peer_fin_verified",
    "hs_keys_active",
    "app_keys_active",
    "ephem_active",
    "key_updates_tx",
    "key_updates_rx",
    "last_alert",
    "peer_pk_pinned",
    "pending_key_update_tx",
    "transcript",
    "client_random",
    "server_random",
    "expected_peer_pk",
    "peer_pk",
    "ephem_ec_sk",
    "ephem_mlkem_dk",
    "handshake_secret",
    "client_hs_traffic_secret",
    "server_hs_traffic_secret",
    "hs_tx_aead",
    "hs_rx_aead",
    "master_secret",
    "client_app_traffic_secret",
    "server_app_traffic_secret",
    "app_tx_aead",
    "app_rx_aead",
    "sf_transcript_hash",
)

# ---------------------------------------------------------------------------
# Underlying Primitive Constants (matching sibling case studies)
# ---------------------------------------------------------------------------

P384_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFFFF0000000000000000FFFFFFFF
P384_A = P384_P - 3
P384_B = 0xB3312FA7E23EE7E4988E056BE3F82D19181D9C6EFE8141120314088F5013875AC656398D8A2ED19D2A85C8EDD3EC2AEF
P384_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973
P384_GX = 0xAA87CA22BE8B05378EB1C71EF320AD746E1D3B628BA79B9859F741E082542A385502F25DBF55296C3A545E3872760AB7
P384_GY = 0x3617DE4A96262C6F5D9E98BF9292DC29F8F41DBD289A147CE9DA3113B5F0B8C00A60B1CE1D7E819D7A431D7C90EA0E5F
P384_G = (P384_GX, P384_GY)
P384_COORD_BYTES = 48
P384_SCALAR_BYTES = 48
P384_UNCOMPRESSED_TAG = 0x04
P384_UNCOMPRESSED_BYTES = 97

MLKEM_Q = 3329
MLKEM_N = 256
MLKEM_K = 4
MLKEM_ETA1 = 2
MLKEM_ETA2 = 2
MLKEM_DU = 11
MLKEM_DV = 5
MLKEM_ZETA = 17
MLKEM_EK_BYTES = 1568
MLKEM_DK_PKE_BYTES = 1536
MLKEM_DK_BYTES = 3168
MLKEM_CT_BYTES = 1568
MLKEM_SS_BYTES = 32
MLKEM_F_INVNTT_STD = 3303

HYBRID_CLIENT_SHARE_BYTES = P384_UNCOMPRESSED_BYTES + MLKEM_EK_BYTES  # 1665
HYBRID_SERVER_SHARE_BYTES = P384_UNCOMPRESSED_BYTES + MLKEM_CT_BYTES  # 1665
HYBRID_SS_BYTES = 80

TLS13_SHA384_HASH_LEN = 48
TLS13_AES256_GCM_KEY_LEN = 32
TLS13_AES256_GCM_IV_LEN = 12
TLS13_LABEL_PREFIX = b"tls13 "
TLS13_MAX_LABEL_LEN = 249
TLS13_MAX_CONTEXT_LEN = 255
TLS13_EMPTY_SHA384 = hashlib.sha384(b"").digest()

GCM_IV96_BYTES = 12
GCM_TAG_BYTES = 16
TLS13_RECORD_AAD_BYTES = 5
TLS13_MAX_PLAINTEXT_BYTES = 16384
TLS13_MAX_INNER_PLAINTEXT_BYTES = 16385
TLS13_MAX_CIPHERTEXT_BYTES = 16640
UINT64_MAX = 0xFFFFFFFFFFFFFFFF

MLDSA_Q = 8380417
MLDSA_HALF_Q = (MLDSA_Q - 1) // 2
MLDSA_N = 256
MLDSA_K = 8
MLDSA_L = 7
MLDSA_D = 13
MLDSA_TAU = 60
MLDSA_GAMMA1 = 1 << 19
MLDSA_GAMMA2 = (MLDSA_Q - 1) // 32
MLDSA_ETA = 2
MLDSA_BETA = MLDSA_TAU * MLDSA_ETA
MLDSA_OMEGA = 75
MLDSA_ZETA = 1753
MLDSA_PK_BYTES = 2592
MLDSA_SK_BYTES = 4896
MLDSA_SIG_BYTES = 4627
MLDSA_SEED_BYTES = 32
MLDSA_CRH_BYTES = 64
MLDSA_TR_BYTES = 64
MLDSA_RNDBYTES = 32
MLDSA_CTILDE_BYTES = 64
MLDSA_POLYT1_PACKEDBYTES = 320
MLDSA_POLYT0_PACKEDBYTES = 416
MLDSA_POLYETA_PACKEDBYTES = 96
MLDSA_POLYZ_PACKEDBYTES = 640
MLDSA_HINT_BYTES = 83
MLDSA_MAX_CTX_LEN = 255
MLDSA_SIGN_MAX_ATTEMPTS = 1024
MLDSA_DECOMPOSE_ALPHA = 2 * MLDSA_GAMMA2
MLDSA_DECOMPOSE_M = (MLDSA_Q - 1) // MLDSA_DECOMPOSE_ALPHA
MLDSA_F_INVNTT_STD = pow(MLDSA_N, -1, MLDSA_Q)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _bit_rev(x: int, width: int) -> int:
    r = 0
    for _ in range(width):
        r = (r << 1) | (x & 1)
        x >>= 1
    return r


_MLKEM_ZETAS_STD: list[int] = [pow(MLKEM_ZETA, _bit_rev(i, 7), MLKEM_Q) for i in range(128)]
_MLKEM_ZETAS_BASEMUL: list[int] = [pow(MLKEM_ZETA, 2 * _bit_rev(i, 7) + 1, MLKEM_Q) for i in range(128)]
_MLDSA_ZETAS_STD: list[int] = [pow(MLDSA_ZETA, _bit_rev(i, 8), MLDSA_Q) for i in range(MLDSA_N)]


# ---------------------------------------------------------------------------
# Pure-Python P-384 ECDH (SEC 1 / SP 800-56Ar3)
# ---------------------------------------------------------------------------


class P384Ecdh:
    @staticmethod
    def is_lt_p(buf: bytes) -> bool:
        return len(buf) == P384_COORD_BYTES and int.from_bytes(buf, "big") < P384_P

    @staticmethod
    def is_valid_scalar(sk: bytes) -> bool:
        if len(sk) != P384_SCALAR_BYTES:
            return False
        d = int.from_bytes(sk, "big")
        return 1 <= d < P384_N

    @staticmethod
    def is_on_curve(x: int, y: int) -> bool:
        if not (0 <= x < P384_P and 0 <= y < P384_P):
            return False
        return (y * y - (x * x * x + P384_A * x + P384_B)) % P384_P == 0

    @staticmethod
    def ec_add(p1: tuple[int, int] | None, p2: tuple[int, int] | None) -> tuple[int, int] | None:
        if p1 is None:
            return p2
        if p2 is None:
            return p1
        x1, y1 = p1
        x2, y2 = p2
        if x1 == x2:
            if (y1 + y2) % P384_P == 0:
                return None
            lam = (3 * x1 * x1 + P384_A) * pow(2 * y1, -1, P384_P) % P384_P
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, P384_P) % P384_P
        x3 = (lam * lam - x1 - x2) % P384_P
        y3 = (lam * (x1 - x3) - y1) % P384_P
        return (x3, y3)

    @classmethod
    def ec_mul(cls, k: int, pt: tuple[int, int]) -> tuple[int, int] | None:
        res: tuple[int, int] | None = None
        addend: tuple[int, int] | None = pt
        while k > 0:
            if k & 1:
                res = cls.ec_add(res, addend)
            addend = cls.ec_add(addend, addend)
            k >>= 1
        return res

    @staticmethod
    def uncompressed_encode(pt: tuple[int, int]) -> bytes:
        return bytes([P384_UNCOMPRESSED_TAG]) + pt[0].to_bytes(48, "big") + pt[1].to_bytes(48, "big")

    @classmethod
    def uncompressed_decode(cls, pk: bytes) -> tuple[int, int] | None:
        if len(pk) != P384_UNCOMPRESSED_BYTES or pk[0] != P384_UNCOMPRESSED_TAG:
            return None
        xb, yb = pk[1:49], pk[49:97]
        if not (cls.is_lt_p(xb) and cls.is_lt_p(yb)):
            return None
        x, y = int.from_bytes(xb, "big"), int.from_bytes(yb, "big")
        if not cls.is_on_curve(x, y):
            return None
        return (x, y)

    @classmethod
    def keygen(cls, sk: bytes) -> bytes | None:
        if not cls.is_valid_scalar(sk):
            return None
        pt = cls.ec_mul(int.from_bytes(sk, "big"), P384_G)
        return None if pt is None else cls.uncompressed_encode(pt)

    @classmethod
    def shared_secret(cls, sk: bytes, peer_pk: bytes) -> bytes | None:
        if not cls.is_valid_scalar(sk):
            return None
        peer_pt = cls.uncompressed_decode(peer_pk)
        if peer_pt is None:
            return None
        pt = cls.ec_mul(int.from_bytes(sk, "big"), peer_pt)
        return None if pt is None else pt[0].to_bytes(48, "big")


# ---------------------------------------------------------------------------
# Pure-Python FIPS 203 ML-KEM-1024 + RFC 10024 Hybrid KEM
# ---------------------------------------------------------------------------


class MlKem1024Ref:
    @staticmethod
    def hash_h(s: bytes) -> bytes:
        return hashlib.sha3_256(s).digest()

    @staticmethod
    def hash_g(s: bytes) -> tuple[bytes, bytes]:
        d = hashlib.sha3_512(s).digest()
        return d[:32], d[32:]

    @staticmethod
    def hash_j(s: bytes) -> bytes:
        return hashlib.shake_256(s).digest(32)

    @staticmethod
    def prf(eta: int, s: bytes, b: int) -> bytes:
        return hashlib.shake_256(s + bytes([b])).digest(64 * eta)

    @staticmethod
    def xof(rho: bytes, i: int, j: int, nbytes: int) -> bytes:
        return hashlib.shake_128(rho + bytes([i, j])).digest(nbytes)

    @staticmethod
    def compress(d: int, x: int) -> int:
        return (((x << d) + 1664) // MLKEM_Q) & ((1 << d) - 1)

    @staticmethod
    def decompress(d: int, y: int) -> int:
        return (MLKEM_Q * y + (1 << (d - 1))) >> d

    @staticmethod
    def bytes_to_bits(b: bytes) -> list[int]:
        return [(byte >> j) & 1 for byte in b for j in range(8)]

    @staticmethod
    def bits_to_bytes(bits: list[int]) -> bytes:
        out = bytearray(len(bits) // 8)
        for i, bit in enumerate(bits):
            out[i // 8] |= bit << (i % 8)
        return bytes(out)

    @classmethod
    def byte_encode(cls, d: int, coeffs: list[int]) -> bytes:
        bits: list[int] = []
        for a in coeffs:
            v = a
            for _ in range(d):
                bits.append(v & 1)
                v >>= 1
        return cls.bits_to_bytes(bits)

    @classmethod
    def byte_decode(cls, d: int, b: bytes) -> list[int]:
        modulus = MLKEM_Q if d == 12 else (1 << d)
        bits = cls.bytes_to_bits(b)
        return [sum(bits[i * d + j] << j for j in range(d)) % modulus for i in range(MLKEM_N)]

    @classmethod
    def byte_decode_12_raw(cls, b: bytes) -> list[int]:
        bits = cls.bytes_to_bits(b)
        return [sum(bits[i * 12 + j] << j for j in range(12)) for i in range(MLKEM_N)]

    @classmethod
    def sample_ntt(cls, rho: bytes, i: int, j: int) -> list[int]:
        stream = cls.xof(rho, i, j, 168 * 6)
        a: list[int] = []
        pos = 0
        while len(a) < MLKEM_N:
            b0, b1, b2 = stream[pos], stream[pos + 1], stream[pos + 2]
            pos += 3
            d1 = b0 + 256 * (b1 & 0x0F)
            d2 = (b1 >> 4) + 16 * b2
            if d1 < MLKEM_Q:
                a.append(d1)
            if d2 < MLKEM_Q and len(a) < MLKEM_N:
                a.append(d2)
        return a

    @classmethod
    def sample_poly_cbd(cls, eta: int, b: bytes) -> list[int]:
        bits = cls.bytes_to_bits(b)
        return [
            (sum(bits[2 * i * eta + j] for j in range(eta)) - sum(bits[2 * i * eta + eta + j] for j in range(eta)))
            % MLKEM_Q
            for i in range(MLKEM_N)
        ]

    @staticmethod
    def ntt(f: list[int]) -> list[int]:
        a = list(f)
        idx = 1
        length = 128
        while length >= 2:
            for start in range(0, MLKEM_N, 2 * length):
                zeta = _MLKEM_ZETAS_STD[idx]
                idx += 1
                for j in range(start, start + length):
                    t = (zeta * a[j + length]) % MLKEM_Q
                    a[j + length] = (a[j] - t) % MLKEM_Q
                    a[j] = (a[j] + t) % MLKEM_Q
            length //= 2
        return a

    @staticmethod
    def inv_ntt(f_hat: list[int]) -> list[int]:
        a = list(f_hat)
        idx = 127
        length = 2
        while length <= 128:
            for start in range(0, MLKEM_N, 2 * length):
                zeta = _MLKEM_ZETAS_STD[idx]
                idx -= 1
                for j in range(start, start + length):
                    t = a[j]
                    a[j] = (t + a[j + length]) % MLKEM_Q
                    a[j + length] = (zeta * (a[j + length] - t)) % MLKEM_Q
            length *= 2
        return [(x * MLKEM_F_INVNTT_STD) % MLKEM_Q for x in a]

    @staticmethod
    def multiply_ntts(f_hat: list[int], g_hat: list[int]) -> list[int]:
        h = [0] * MLKEM_N
        for i in range(128):
            a0, a1 = f_hat[2 * i], f_hat[2 * i + 1]
            b0, b1 = g_hat[2 * i], g_hat[2 * i + 1]
            gamma = _MLKEM_ZETAS_BASEMUL[i]
            h[2 * i] = (a0 * b0 + a1 * b1 * gamma) % MLKEM_Q
            h[2 * i + 1] = (a0 * b1 + a1 * b0) % MLKEM_Q
        return h

    @staticmethod
    def poly_add(a: list[int], b: list[int]) -> list[int]:
        return [(x + y) % MLKEM_Q for x, y in zip(a, b, strict=True)]

    @staticmethod
    def poly_sub(a: list[int], b: list[int]) -> list[int]:
        return [(x - y) % MLKEM_Q for x, y in zip(a, b, strict=True)]

    @classmethod
    def check_ek(cls, ek: bytes) -> bool:
        if len(ek) != MLKEM_EK_BYTES:
            return False
        for i in range(MLKEM_K):
            if any(c >= MLKEM_Q for c in cls.byte_decode_12_raw(ek[384 * i : 384 * (i + 1)])):
                return False
        return True

    @classmethod
    def check_dk(cls, dk: bytes) -> bool:
        if len(dk) != MLKEM_DK_BYTES:
            return False
        ek_pke = dk[MLKEM_DK_PKE_BYTES : MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES]
        h_ek = dk[MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES : MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES + 32]
        return cls.hash_h(ek_pke) == h_ek

    @classmethod
    def kpke_keygen(cls, d: bytes) -> tuple[bytes, bytes]:
        rho, sigma = cls.hash_g(d + bytes([MLKEM_K]))
        a_hat = [[cls.sample_ntt(rho, j, i) for j in range(MLKEM_K)] for i in range(MLKEM_K)]
        s = [cls.sample_poly_cbd(MLKEM_ETA1, cls.prf(MLKEM_ETA1, sigma, i)) for i in range(MLKEM_K)]
        e = [cls.sample_poly_cbd(MLKEM_ETA1, cls.prf(MLKEM_ETA1, sigma, MLKEM_K + i)) for i in range(MLKEM_K)]
        s_hat = [cls.ntt(p) for p in s]
        e_hat = [cls.ntt(p) for p in e]
        t_hat: list[list[int]] = []
        for i in range(MLKEM_K):
            acc = [0] * MLKEM_N
            for j in range(MLKEM_K):
                acc = cls.poly_add(acc, cls.multiply_ntts(a_hat[i][j], s_hat[j]))
            t_hat.append(cls.poly_add(acc, e_hat[i]))
        ek_pke = b"".join(cls.byte_encode(12, p) for p in t_hat) + rho
        dk_pke = b"".join(cls.byte_encode(12, p) for p in s_hat)
        return ek_pke, dk_pke

    @classmethod
    def kpke_encrypt(cls, ek_pke: bytes, m: bytes, r: bytes) -> bytes:
        t_hat = [cls.byte_decode(12, ek_pke[384 * i : 384 * (i + 1)]) for i in range(MLKEM_K)]
        rho = ek_pke[384 * MLKEM_K : 384 * MLKEM_K + 32]
        a_hat = [[cls.sample_ntt(rho, j, i) for j in range(MLKEM_K)] for i in range(MLKEM_K)]
        y = [cls.sample_poly_cbd(MLKEM_ETA1, cls.prf(MLKEM_ETA1, r, i)) for i in range(MLKEM_K)]
        e1 = [cls.sample_poly_cbd(MLKEM_ETA2, cls.prf(MLKEM_ETA2, r, MLKEM_K + i)) for i in range(MLKEM_K)]
        e2 = cls.sample_poly_cbd(MLKEM_ETA2, cls.prf(MLKEM_ETA2, r, 2 * MLKEM_K))
        y_hat = [cls.ntt(p) for p in y]
        u: list[list[int]] = []
        for i in range(MLKEM_K):
            acc = [0] * MLKEM_N
            for j in range(MLKEM_K):
                acc = cls.poly_add(acc, cls.multiply_ntts(a_hat[j][i], y_hat[j]))
            u.append(cls.poly_add(cls.inv_ntt(acc), e1[i]))
        mu = [cls.decompress(1, c) for c in cls.byte_decode(1, m)]
        acc_v = [0] * MLKEM_N
        for i in range(MLKEM_K):
            acc_v = cls.poly_add(acc_v, cls.multiply_ntts(t_hat[i], y_hat[i]))
        v = cls.poly_add(cls.poly_add(cls.inv_ntt(acc_v), e2), mu)
        c1 = b"".join(cls.byte_encode(MLKEM_DU, [cls.compress(MLKEM_DU, x) for x in u[i]]) for i in range(MLKEM_K))
        c2 = cls.byte_encode(MLKEM_DV, [cls.compress(MLKEM_DV, x) for x in v])
        return c1 + c2

    @classmethod
    def kpke_decrypt(cls, dk_pke: bytes, c: bytes) -> bytes:
        c1_len = 32 * MLKEM_DU * MLKEM_K
        c1, c2 = c[:c1_len], c[c1_len:]
        u = [
            [
                cls.decompress(MLKEM_DU, x)
                for x in cls.byte_decode(MLKEM_DU, c1[32 * MLKEM_DU * i : 32 * MLKEM_DU * (i + 1)])
            ]
            for i in range(MLKEM_K)
        ]
        v = [cls.decompress(MLKEM_DV, x) for x in cls.byte_decode(MLKEM_DV, c2)]
        s_hat = [cls.byte_decode(12, dk_pke[384 * i : 384 * (i + 1)]) for i in range(MLKEM_K)]
        acc = [0] * MLKEM_N
        for i in range(MLKEM_K):
            acc = cls.poly_add(acc, cls.multiply_ntts(s_hat[i], cls.ntt(u[i])))
        w = cls.poly_sub(v, cls.inv_ntt(acc))
        return cls.byte_encode(1, [cls.compress(1, x) for x in w])

    @classmethod
    def keygen_internal(cls, d: bytes, z: bytes) -> tuple[bytes, bytes]:
        ek_pke, dk_pke = cls.kpke_keygen(d)
        return ek_pke, dk_pke + ek_pke + cls.hash_h(ek_pke) + z

    @classmethod
    def encaps_internal(cls, ek: bytes, m: bytes) -> tuple[bytes, bytes]:
        k_shared, r = cls.hash_g(m + cls.hash_h(ek))
        return k_shared, cls.kpke_encrypt(ek, m, r)

    @classmethod
    def decaps_internal(cls, dk: bytes, c: bytes) -> tuple[bytes, bool]:
        dk_pke = dk[:MLKEM_DK_PKE_BYTES]
        ek_pke = dk[MLKEM_DK_PKE_BYTES : MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES]
        h = dk[MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES : MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES + 32]
        z = dk[MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES + 32 : MLKEM_DK_BYTES]
        m_prime = cls.kpke_decrypt(dk_pke, c)
        k_prime, r_prime = cls.hash_g(m_prime + h)
        k_bar = cls.hash_j(z + c)
        c_prime = cls.kpke_encrypt(ek_pke, m_prime, r_prime)
        return (k_prime, False) if c == c_prime else (k_bar, True)


class SecP384r1MlKem1024Hybrid:
    @staticmethod
    def validate_client_share(client_share: bytes) -> bool:
        if len(client_share) != HYBRID_CLIENT_SHARE_BYTES:
            return False
        if P384Ecdh.uncompressed_decode(client_share[:P384_UNCOMPRESSED_BYTES]) is None:
            return False
        return MlKem1024Ref.check_ek(client_share[P384_UNCOMPRESSED_BYTES:])

    @staticmethod
    def client_keygen(ec_sk: bytes, mlkem_d: bytes, mlkem_z: bytes) -> tuple[bytes, bytes] | None:
        ec_pk = P384Ecdh.keygen(ec_sk)
        if ec_pk is None or len(mlkem_d) != 32 or len(mlkem_z) != 32:
            return None
        ek, dk = MlKem1024Ref.keygen_internal(mlkem_d, mlkem_z)
        return ec_pk + ek, dk

    @staticmethod
    def server_encaps(ec_sk: bytes, mlkem_m: bytes, client_share: bytes) -> tuple[bytes, bytes] | None:
        if len(client_share) != HYBRID_CLIENT_SHARE_BYTES or len(mlkem_m) != 32:
            return None
        client_ec_pk = client_share[:P384_UNCOMPRESSED_BYTES]
        client_ek = client_share[P384_UNCOMPRESSED_BYTES:]
        if not MlKem1024Ref.check_ek(client_ek):
            return None
        server_ec_pk = P384Ecdh.keygen(ec_sk)
        ss_ecdh = P384Ecdh.shared_secret(ec_sk, client_ec_pk)
        if server_ec_pk is None or ss_ecdh is None:
            return None
        ss_mlkem, ct = MlKem1024Ref.encaps_internal(client_ek, mlkem_m)
        return server_ec_pk + ct, ss_ecdh + ss_mlkem

    @staticmethod
    def client_decaps(ec_sk: bytes, mlkem_dk: bytes, server_share: bytes) -> tuple[bytes, bool] | None:
        if len(server_share) != HYBRID_SERVER_SHARE_BYTES or not MlKem1024Ref.check_dk(mlkem_dk):
            return None
        ss_ecdh = P384Ecdh.shared_secret(ec_sk, server_share[:P384_UNCOMPRESSED_BYTES])
        if ss_ecdh is None:
            return None
        ss_mlkem, implicit_reject = MlKem1024Ref.decaps_internal(mlkem_dk, server_share[P384_UNCOMPRESSED_BYTES:])
        return ss_ecdh + ss_mlkem, implicit_reject


# ---------------------------------------------------------------------------
# Pure-Python RFC 8446 HKDF-SHA-384 + Finished + KeyUpdate
# ---------------------------------------------------------------------------


class Tls13HkdfSha384:
    @staticmethod
    def hkdf_extract(salt: bytes, ikm: bytes) -> bytes:
        return hmac.new(salt, ikm, hashlib.sha384).digest()

    @staticmethod
    def hkdf_expand(prk: bytes, info: bytes, length: int) -> bytes:
        out = bytearray()
        t = b""
        counter = 1
        while len(out) < length:
            t = hmac.new(prk, t + info + bytes([counter]), hashlib.sha384).digest()
            out.extend(t)
            counter += 1
        return bytes(out[:length])

    @staticmethod
    def build_hkdf_label(length: int, label: bytes, context: bytes) -> bytes:
        if length > 0xFFFF or len(label) > TLS13_MAX_LABEL_LEN or len(context) > TLS13_MAX_CONTEXT_LEN:
            raise ValueError("HkdfLabel parameter out of RFC 8446 bounds")
        full_label = TLS13_LABEL_PREFIX + label
        return struct.pack("!H", length) + bytes([len(full_label)]) + full_label + bytes([len(context)]) + context

    @classmethod
    def hkdf_expand_label(cls, secret: bytes, label: bytes, context: bytes, length: int) -> bytes:
        return cls.hkdf_expand(secret, cls.build_hkdf_label(length, label, context), length)

    @classmethod
    def derive_secret(cls, secret: bytes, label: bytes, transcript_hash: bytes) -> bytes:
        return cls.hkdf_expand_label(secret, label, transcript_hash, TLS13_SHA384_HASH_LEN)

    @classmethod
    def derive_traffic_keys(cls, traffic_secret: bytes) -> tuple[bytes, bytes]:
        key = cls.hkdf_expand_label(traffic_secret, b"key", b"", TLS13_AES256_GCM_KEY_LEN)
        iv = cls.hkdf_expand_label(traffic_secret, b"iv", b"", TLS13_AES256_GCM_IV_LEN)
        return key, iv

    @classmethod
    def derive_finished_key(cls, base_key: bytes) -> bytes:
        return cls.hkdf_expand_label(base_key, b"finished", b"", TLS13_SHA384_HASH_LEN)

    @classmethod
    def compute_finished(cls, base_key: bytes, transcript_hash: bytes) -> bytes:
        fin_key = cls.derive_finished_key(base_key)
        return hmac.new(fin_key, transcript_hash, hashlib.sha384).digest()

    @classmethod
    def derive_next_traffic_secret(cls, traffic_secret: bytes) -> bytes:
        return cls.hkdf_expand_label(traffic_secret, b"traffic upd", b"", TLS13_SHA384_HASH_LEN)

    @classmethod
    def derive_handshake_keys(
        cls,
        psk: bytes | None,
        shared_secret: bytes,
        ch_sh_hash: bytes,
    ) -> dict[str, bytes]:
        zero48 = b"\x00" * TLS13_SHA384_HASH_LEN
        ikm_early = zero48 if (psk is None or len(psk) == 0) else psk
        early_secret = cls.hkdf_extract(zero48, ikm_early)
        derived_early = cls.derive_secret(early_secret, b"derived", TLS13_EMPTY_SHA384)
        handshake_secret = cls.hkdf_extract(derived_early, shared_secret)
        c_hs = cls.derive_secret(handshake_secret, b"c hs traffic", ch_sh_hash)
        s_hs = cls.derive_secret(handshake_secret, b"s hs traffic", ch_sh_hash)
        c_key, c_iv = cls.derive_traffic_keys(c_hs)
        s_key, s_iv = cls.derive_traffic_keys(s_hs)
        return {
            "early_secret": early_secret,
            "derived_early": derived_early,
            "handshake_secret": handshake_secret,
            "client_hs_traffic_secret": c_hs,
            "server_hs_traffic_secret": s_hs,
            "client_hs_key": c_key,
            "client_hs_iv": c_iv,
            "server_hs_key": s_key,
            "server_hs_iv": s_iv,
        }

    @classmethod
    def derive_app_keys(cls, handshake_secret: bytes, sf_hash: bytes) -> dict[str, bytes]:
        zero48 = b"\x00" * TLS13_SHA384_HASH_LEN
        derived_hs = cls.derive_secret(handshake_secret, b"derived", TLS13_EMPTY_SHA384)
        master_secret = cls.hkdf_extract(derived_hs, zero48)
        c_ap = cls.derive_secret(master_secret, b"c ap traffic", sf_hash)
        s_ap = cls.derive_secret(master_secret, b"s ap traffic", sf_hash)
        c_key, c_iv = cls.derive_traffic_keys(c_ap)
        s_key, s_iv = cls.derive_traffic_keys(s_ap)
        return {
            "derived_hs": derived_hs,
            "master_secret": master_secret,
            "client_app_traffic_secret_0": c_ap,
            "server_app_traffic_secret_0": s_ap,
            "client_app_key": c_key,
            "client_app_iv": c_iv,
            "server_app_key": s_key,
            "server_app_iv": s_iv,
        }


# ---------------------------------------------------------------------------
# Pure-Python FIPS 197 AES-256 + SP 800-38D GCM + RFC 8446 Record Protection
# ---------------------------------------------------------------------------

# fmt: off
_AES_SBOX: list[int] = [
    0x63, 0x7C, 0x77, 0x7B, 0xF2, 0x6B, 0x6F, 0xC5, 0x30, 0x01, 0x67, 0x2B, 0xFE, 0xD7, 0xAB, 0x76,
    0xCA, 0x82, 0xC9, 0x7D, 0xFA, 0x59, 0x47, 0xF0, 0xAD, 0xD4, 0xA2, 0xAF, 0x9C, 0xA4, 0x72, 0xC0,
    0xB7, 0xFD, 0x93, 0x26, 0x36, 0x3F, 0xF7, 0xCC, 0x34, 0xA5, 0xE5, 0xF1, 0x71, 0xD8, 0x31, 0x15,
    0x04, 0xC7, 0x23, 0xC3, 0x18, 0x96, 0x05, 0x9A, 0x07, 0x12, 0x80, 0xE2, 0xEB, 0x27, 0xB2, 0x75,
    0x09, 0x83, 0x2C, 0x1A, 0x1B, 0x6E, 0x5A, 0xA0, 0x52, 0x3B, 0xD6, 0xB3, 0x29, 0xE3, 0x2F, 0x84,
    0x53, 0xD1, 0x00, 0xED, 0x20, 0xFC, 0xB1, 0x5B, 0x6A, 0xCB, 0xBE, 0x39, 0x4A, 0x4C, 0x58, 0xCF,
    0xD0, 0xEF, 0xAA, 0xFB, 0x43, 0x4D, 0x33, 0x85, 0x45, 0xF9, 0x02, 0x7F, 0x50, 0x3C, 0x9F, 0xA8,
    0x51, 0xA3, 0x40, 0x8F, 0x92, 0x9D, 0x38, 0xF5, 0xBC, 0xB6, 0xDA, 0x21, 0x10, 0xFF, 0xF3, 0xD2,
    0xCD, 0x0C, 0x13, 0xEC, 0x5F, 0x97, 0x44, 0x17, 0xC4, 0xA7, 0x7E, 0x3D, 0x64, 0x5D, 0x19, 0x73,
    0x60, 0x81, 0x4F, 0xDC, 0x22, 0x2A, 0x90, 0x88, 0x46, 0xEE, 0xB8, 0x14, 0xDE, 0x5E, 0x0B, 0xDB,
    0xE0, 0x32, 0x3A, 0x0A, 0x49, 0x06, 0x24, 0x5C, 0xC2, 0xD3, 0xAC, 0x62, 0x91, 0x95, 0xE4, 0x79,
    0xE7, 0xC8, 0x37, 0x6D, 0x8D, 0xD5, 0x4E, 0xA9, 0x6C, 0x56, 0xF4, 0xEA, 0x65, 0x7A, 0xAE, 0x08,
    0xBA, 0x78, 0x25, 0x2E, 0x1C, 0xA6, 0xB4, 0xC6, 0xE8, 0xDD, 0x74, 0x1F, 0x4B, 0xBD, 0x8B, 0x8A,
    0x70, 0x3E, 0xB5, 0x66, 0x48, 0x03, 0xF6, 0x0E, 0x61, 0x35, 0x57, 0xB9, 0x86, 0xC1, 0x1D, 0x9E,
    0xE1, 0xF8, 0x98, 0x11, 0x69, 0xD9, 0x8E, 0x94, 0x9B, 0x1E, 0x87, 0xE9, 0xCE, 0x55, 0x28, 0xDF,
    0x8C, 0xA1, 0x89, 0x0D, 0xBF, 0xE6, 0x42, 0x68, 0x41, 0x99, 0x2D, 0x0F, 0xB0, 0x54, 0xBB, 0x16,
]
# fmt: on
_AES_RCON: list[int] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40]
_GCM_R_HI = 0xE100000000000000


def _aes_xtime(x: int) -> int:
    return ((x << 1) & 0xFF) ^ (0x1B if (x & 0x80) != 0 else 0)


def aes256_expand_key(key: bytes) -> list[list[int]]:
    w: list[list[int]] = [list(key[4 * i : 4 * i + 4]) for i in range(8)]
    for i in range(8, 60):
        temp = list(w[i - 1])
        if i % 8 == 0:
            temp = [
                _AES_SBOX[temp[1]] ^ _AES_RCON[(i // 8) - 1],
                _AES_SBOX[temp[2]],
                _AES_SBOX[temp[3]],
                _AES_SBOX[temp[0]],
            ]
        elif i % 8 == 4:
            temp = [_AES_SBOX[b] for b in temp]
        w.append([w[i - 8][j] ^ temp[j] for j in range(4)])
    return [w[4 * r] + w[4 * r + 1] + w[4 * r + 2] + w[4 * r + 3] for r in range(15)]


def _aes256_encrypt_block_rks(rks: list[list[int]], pt: bytes) -> bytes:
    s = [a ^ b for a, b in zip(pt, rks[0], strict=True)]
    for r in range(1, 14):
        s = [_AES_SBOX[b] for b in s]
        s = [s[i] for i in (0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11)]
        out: list[int] = []
        for c in range(0, 16, 4):
            b0, b1, b2, b3 = s[c], s[c + 1], s[c + 2], s[c + 3]
            out.extend(
                [
                    _aes_xtime(b0) ^ _aes_xtime(b1) ^ b1 ^ b2 ^ b3,
                    b0 ^ _aes_xtime(b1) ^ _aes_xtime(b2) ^ b2 ^ b3,
                    b0 ^ b1 ^ _aes_xtime(b2) ^ _aes_xtime(b3) ^ b3,
                    _aes_xtime(b0) ^ b0 ^ b1 ^ b2 ^ _aes_xtime(b3),
                ]
            )
        s = [a ^ b for a, b in zip(out, rks[r], strict=True)]
    s = [_AES_SBOX[b] for b in s]
    s = [s[i] for i in (0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11)]
    return bytes(a ^ b for a, b in zip(s, rks[14], strict=True))


def _gf128_mul(x_hi: int, x_lo: int, y_hi: int, y_lo: int) -> tuple[int, int]:
    m64 = 0xFFFFFFFFFFFFFFFF
    z_hi = 0
    z_lo = 0
    v_hi = y_hi & m64
    v_lo = y_lo & m64
    for word in (x_hi, x_lo):
        for i in range(64):
            if (word >> (63 - i)) & 1:
                z_hi ^= v_hi
                z_lo ^= v_lo
            lsb = v_lo & 1
            carry = v_hi & 1
            v_lo = ((v_lo >> 1) | (carry << 63)) & m64
            v_hi = ((v_hi >> 1) ^ (_GCM_R_HI if lsb else 0)) & m64
    return z_hi, z_lo


def _ghash(h_bytes: bytes, data: bytes) -> bytes:
    h_int = int.from_bytes(h_bytes, "big")
    h_hi, h_lo = (h_int >> 64) & 0xFFFFFFFFFFFFFFFF, h_int & 0xFFFFFFFFFFFFFFFF
    y_hi, y_lo = 0, 0
    for off in range(0, len(data), 16):
        blk = data[off : off + 16]
        if len(blk) < 16:
            blk = blk + b"\x00" * (16 - len(blk))
        b_int = int.from_bytes(blk, "big")
        y_hi, y_lo = _gf128_mul(
            y_hi ^ ((b_int >> 64) & 0xFFFFFFFFFFFFFFFF),
            y_lo ^ (b_int & 0xFFFFFFFFFFFFFFFF),
            h_hi,
            h_lo,
        )
    return (((y_hi << 64) | y_lo) & ((1 << 128) - 1)).to_bytes(16, "big")


def _gcm_inc32(cb: bytes) -> bytes:
    ctr = (int.from_bytes(cb[12:16], "big") + 1) & 0xFFFFFFFF
    return cb[:12] + ctr.to_bytes(4, "big")


def _gcm_gctr(rks: list[list[int]], icb: bytes, data: bytes) -> bytes:
    if not data:
        return b""
    cb = icb
    out = bytearray()
    for off in range(0, len(data), 16):
        chunk = data[off : off + 16]
        ks = _aes256_encrypt_block_rks(rks, cb)
        out.extend(a ^ b for a, b in zip(chunk, ks[: len(chunk)], strict=True))
        cb = _gcm_inc32(cb)
    return bytes(out)


def gcm_seal(key: bytes, iv: bytes, aad: bytes, pt: bytes) -> tuple[bytes, bytes]:
    rks = aes256_expand_key(key)
    h = _aes256_encrypt_block_rks(rks, b"\x00" * 16)
    j0 = iv + b"\x00\x00\x00\x01"
    ct = _gcm_gctr(rks, _gcm_inc32(j0), pt)
    v = (-len(aad)) % 16
    u = (-len(ct)) % 16
    s_in = aad + b"\x00" * v + ct + b"\x00" * u + (len(aad) * 8).to_bytes(8, "big") + (len(ct) * 8).to_bytes(8, "big")
    tag = _gcm_gctr(rks, j0, _ghash(h, s_in))
    return ct, tag


def gcm_open(key: bytes, iv: bytes, aad: bytes, ct: bytes, tag: bytes) -> bytes | None:
    if len(iv) != GCM_IV96_BYTES or len(tag) != GCM_TAG_BYTES:
        return None
    rks = aes256_expand_key(key)
    h = _aes256_encrypt_block_rks(rks, b"\x00" * 16)
    j0 = iv + b"\x00\x00\x00\x01"
    v = (-len(aad)) % 16
    u = (-len(ct)) % 16
    s_in = aad + b"\x00" * v + ct + b"\x00" * u + (len(aad) * 8).to_bytes(8, "big") + (len(ct) * 8).to_bytes(8, "big")
    expected_tag = _gcm_gctr(rks, j0, _ghash(h, s_in))
    if not hmac.compare_digest(expected_tag, tag):
        return None
    return _gcm_gctr(rks, _gcm_inc32(j0), ct)


def tls13_make_nonce(iv: bytes, seq: int) -> bytes:
    padded = b"\x00\x00\x00\x00" + struct.pack(">Q", seq)
    return bytes(a ^ b for a, b in zip(iv, padded, strict=True))


def tls13_record_protect(
    key: bytes,
    iv: bytes,
    seq: int,
    content: bytes,
    content_type: int,
    pad_len: int = 0,
) -> tuple[bytes, bytes, int] | None:
    if seq >= UINT64_MAX or content_type == 0 or len(content) > TLS13_MAX_PLAINTEXT_BYTES:
        return None
    inner = content + bytes([content_type]) + (b"\x00" * pad_len)
    if len(inner) > TLS13_MAX_INNER_PLAINTEXT_BYTES:
        return None
    enc_len = len(inner) + GCM_TAG_BYTES
    aad = bytes([TLS13_CT_APPLICATION_DATA, 0x03, 0x03]) + struct.pack(">H", enc_len)
    nonce = tls13_make_nonce(iv, seq)
    ct, tag = gcm_seal(key, nonce, aad, inner)
    return aad, ct + tag, seq + 1


def tls13_record_unprotect(
    key: bytes,
    iv: bytes,
    seq: int,
    aad: bytes,
    encrypted_record: bytes,
) -> tuple[bytes, int, int] | None:
    if seq >= UINT64_MAX:
        return None
    if (
        len(aad) != TLS13_RECORD_AAD_BYTES
        or len(encrypted_record) < GCM_TAG_BYTES + 1
        or len(encrypted_record) > TLS13_MAX_INNER_PLAINTEXT_BYTES + GCM_TAG_BYTES
    ):
        return None
    if aad[0] != TLS13_CT_APPLICATION_DATA or aad[1] != 0x03 or aad[2] != 0x03:
        return None
    if ((aad[3] << 8) | aad[4]) != len(encrypted_record):
        return None
    nonce = tls13_make_nonce(iv, seq)
    inner = gcm_open(key, nonce, aad, encrypted_record[:-GCM_TAG_BYTES], encrypted_record[-GCM_TAG_BYTES:])
    if inner is None:
        return None
    idx = len(inner) - 1
    while idx >= 0 and inner[idx] == 0:
        idx -= 1
    if idx < 0:
        return None
    return inner[:idx], inner[idx], seq + 1


# ---------------------------------------------------------------------------
# Pure-Python FIPS 204 ML-DSA-87 Evaluator
# ---------------------------------------------------------------------------


def _mldsa_to_centered(x: int) -> int:
    v = x % MLDSA_Q
    return v - MLDSA_Q if v > MLDSA_HALF_Q else v


class Fips204MlDsa87:
    _keygen_cache: dict[bytes, tuple[bytes, bytes]] = {}

    @staticmethod
    def shake128(data: bytes, nbytes: int) -> bytes:
        return hashlib.shake_128(data).digest(nbytes)

    @staticmethod
    def shake256(data: bytes, nbytes: int) -> bytes:
        return hashlib.shake_256(data).digest(nbytes)

    @staticmethod
    def mod_pm(r: int, alpha: int) -> int:
        v = r % alpha
        return v - alpha if v > alpha // 2 else v

    @classmethod
    def power2round(cls, r: int) -> tuple[int, int]:
        rp = r % MLDSA_Q
        r0 = cls.mod_pm(rp, 1 << MLDSA_D)
        return (rp - r0) >> MLDSA_D, r0

    @classmethod
    def decompose(cls, r: int) -> tuple[int, int]:
        rp = r % MLDSA_Q
        r0 = cls.mod_pm(rp, MLDSA_DECOMPOSE_ALPHA)
        if rp - r0 == MLDSA_Q - 1:
            return 0, r0 - 1
        return (rp - r0) // MLDSA_DECOMPOSE_ALPHA, r0

    @classmethod
    def highbits(cls, r: int) -> int:
        return cls.decompose(r)[0]

    @classmethod
    def lowbits(cls, r: int) -> int:
        return cls.decompose(r)[1]

    @classmethod
    def make_hint(cls, z: int, r: int) -> int:
        return 1 if cls.highbits(r) != cls.highbits((r + z) % MLDSA_Q) else 0

    @classmethod
    def use_hint(cls, h: int, r: int) -> int:
        r1, r0 = cls.decompose(r)
        if h == 1:
            return (r1 + 1) % MLDSA_DECOMPOSE_M if r0 > 0 else (r1 - 1) % MLDSA_DECOMPOSE_M
        return r1

    @staticmethod
    def ntt(w: list[int]) -> list[int]:
        a = [x % MLDSA_Q for x in w]
        m = 0
        length = 128
        while length >= 1:
            start = 0
            while start < MLDSA_N:
                m += 1
                zeta = _MLDSA_ZETAS_STD[m]
                for j in range(start, start + length):
                    t = (zeta * a[j + length]) % MLDSA_Q
                    a[j + length] = (a[j] - t) % MLDSA_Q
                    a[j] = (a[j] + t) % MLDSA_Q
                start += 2 * length
            length //= 2
        return a

    @staticmethod
    def inv_ntt(w_hat: list[int]) -> list[int]:
        a = [x % MLDSA_Q for x in w_hat]
        m = 256
        length = 1
        while length < MLDSA_N:
            start = 0
            while start < MLDSA_N:
                m -= 1
                zeta = (-_MLDSA_ZETAS_STD[m]) % MLDSA_Q
                for j in range(start, start + length):
                    t = a[j]
                    a[j] = (t + a[j + length]) % MLDSA_Q
                    a[j + length] = (zeta * (t - a[j + length])) % MLDSA_Q
                start += 2 * length
            length *= 2
        return [(x * MLDSA_F_INVNTT_STD) % MLDSA_Q for x in a]

    @staticmethod
    def multiply_ntts(a: list[int], b: list[int]) -> list[int]:
        return [(x * y) % MLDSA_Q for x, y in zip(a, b, strict=True)]

    @staticmethod
    def poly_add(a: list[int], b: list[int]) -> list[int]:
        return [(x + y) % MLDSA_Q for x, y in zip(a, b, strict=True)]

    @staticmethod
    def poly_sub(a: list[int], b: list[int]) -> list[int]:
        return [(x - y) % MLDSA_Q for x, y in zip(a, b, strict=True)]

    @staticmethod
    def inf_norm_vec(v: list[list[int]]) -> int:
        return max(max(abs(_mldsa_to_centered(x)) for x in p) for p in v)

    @staticmethod
    def bytes_to_bits(b: bytes) -> list[int]:
        return [(byte >> j) & 1 for byte in b for j in range(8)]

    @staticmethod
    def bits_to_bytes(bits: list[int]) -> bytes:
        out = bytearray(len(bits) // 8)
        for i, bit in enumerate(bits):
            out[i // 8] |= bit << (i % 8)
        return bytes(out)

    @classmethod
    def simple_bit_pack(cls, w: list[int], b: int) -> bytes:
        bitlen = b.bit_length()
        bits: list[int] = []
        for c in w:
            v = c
            for _ in range(bitlen):
                bits.append(v & 1)
                v >>= 1
        return cls.bits_to_bytes(bits)

    @classmethod
    def bit_pack(cls, w: list[int], a: int, b: int) -> bytes:
        bitlen = (a + b).bit_length()
        bits: list[int] = []
        for c in w:
            v = b - c
            for _ in range(bitlen):
                bits.append(v & 1)
                v >>= 1
        return cls.bits_to_bytes(bits)

    @classmethod
    def simple_bit_unpack(cls, v: bytes, b: int) -> list[int]:
        bitlen = b.bit_length()
        bits = cls.bytes_to_bits(v)
        return [sum(bits[i * bitlen + j] << j for j in range(bitlen)) for i in range(MLDSA_N)]

    @classmethod
    def bit_unpack(cls, v: bytes, a: int, b: int) -> list[int]:
        bitlen = (a + b).bit_length()
        bits = cls.bytes_to_bits(v)
        return [b - sum(bits[i * bitlen + j] << j for j in range(bitlen)) for i in range(MLDSA_N)]

    @classmethod
    def polyeta_unpack_strict(cls, v: bytes) -> list[int] | None:
        if len(v) != MLDSA_POLYETA_PACKEDBYTES:
            return None
        bits = cls.bytes_to_bits(v)
        out: list[int] = []
        for i in range(MLDSA_N):
            val = bits[3 * i] | (bits[3 * i + 1] << 1) | (bits[3 * i + 2] << 2)
            if val > 2 * MLDSA_ETA:
                return None
            out.append((MLDSA_ETA - val) % MLDSA_Q)
        return out

    @staticmethod
    def hint_bit_pack(h: list[list[int]]) -> bytes:
        y = bytearray(MLDSA_HINT_BYTES)
        idx = 0
        for i in range(MLDSA_K):
            for j in range(MLDSA_N):
                if h[i][j] != 0:
                    y[idx] = j
                    idx += 1
            y[MLDSA_OMEGA + i] = idx
        return bytes(y)

    @staticmethod
    def hint_bit_unpack(y: bytes) -> list[list[int]] | None:
        if len(y) != MLDSA_HINT_BYTES:
            return None
        h = [[0] * MLDSA_N for _ in range(MLDSA_K)]
        idx = 0
        for i in range(MLDSA_K):
            if y[MLDSA_OMEGA + i] < idx or y[MLDSA_OMEGA + i] > MLDSA_OMEGA:
                return None
            first = idx
            while idx < y[MLDSA_OMEGA + i]:
                if idx > first and y[idx - 1] >= y[idx]:
                    return None
                h[i][y[idx]] = 1
                idx += 1
        for i in range(idx, MLDSA_OMEGA):
            if y[i] != 0:
                return None
        return h

    @classmethod
    def rej_ntt_poly(cls, rho: bytes, s: int, r: int) -> list[int]:
        stream = cls.shake128(rho + bytes([s, r]), 168 * 8)
        a: list[int] = []
        pos = 0
        while len(a) < MLDSA_N:
            b0, b1, b2 = stream[pos], stream[pos + 1], stream[pos + 2]
            pos += 3
            val = b0 | (b1 << 8) | ((b2 & 0x7F) << 16)
            if val < MLDSA_Q:
                a.append(val)
        return a

    @classmethod
    def rej_bounded_poly(cls, rho_prime: bytes, nonce: int) -> list[int]:
        stream = cls.shake256(rho_prime + nonce.to_bytes(2, "little"), 136 * 4)
        a: list[int] = []
        pos = 0
        while len(a) < MLDSA_N:
            byte = stream[pos]
            pos += 1
            z0, z1 = byte & 0x0F, byte >> 4
            if z0 < 15:
                a.append((MLDSA_ETA - (z0 % 5)) % MLDSA_Q)
            if z1 < 15 and len(a) < MLDSA_N:
                a.append((MLDSA_ETA - (z1 % 5)) % MLDSA_Q)
        return a

    @classmethod
    def expand_a(cls, rho: bytes) -> list[list[list[int]]]:
        return [[cls.rej_ntt_poly(rho, j, i) for j in range(MLDSA_L)] for i in range(MLDSA_K)]

    @classmethod
    def expand_s(cls, rho_prime: bytes) -> tuple[list[list[int]], list[list[int]]]:
        s1 = [cls.rej_bounded_poly(rho_prime, r) for r in range(MLDSA_L)]
        s2 = [cls.rej_bounded_poly(rho_prime, MLDSA_L + r) for r in range(MLDSA_K)]
        return s1, s2

    @classmethod
    def expand_mask(cls, rho_prime: bytes, mu: int) -> list[list[int]]:
        y: list[list[int]] = []
        for r in range(MLDSA_L):
            v = cls.shake256(rho_prime + (mu + r).to_bytes(2, "little"), MLDSA_POLYZ_PACKEDBYTES)
            y.append([x % MLDSA_Q for x in cls.bit_unpack(v, MLDSA_GAMMA1 - 1, MLDSA_GAMMA1)])
        return y

    @classmethod
    def sample_in_ball(cls, rho: bytes) -> list[int]:
        stream = cls.shake256(rho, 136 * 4)
        c = [0] * MLDSA_N
        h_bits = cls.bytes_to_bits(stream[:8])
        pos = 8
        for i in range(MLDSA_N - MLDSA_TAU, MLDSA_N):
            while True:
                j = stream[pos]
                pos += 1
                if j <= i:
                    break
            c[i] = c[j]
            c[j] = (1 - 2 * h_bits[i + MLDSA_TAU - MLDSA_N]) % MLDSA_Q
        return c

    @classmethod
    def pk_encode(cls, rho: bytes, t1: list[list[int]]) -> bytes:
        return rho + b"".join(cls.simple_bit_pack(p, (1 << 10) - 1) for p in t1)

    @classmethod
    def pk_decode(cls, pk: bytes) -> tuple[bytes, list[list[int]]]:
        rho = pk[:MLDSA_SEED_BYTES]
        t1 = [
            cls.simple_bit_unpack(
                pk[
                    MLDSA_SEED_BYTES + MLDSA_POLYT1_PACKEDBYTES * i : MLDSA_SEED_BYTES
                    + MLDSA_POLYT1_PACKEDBYTES * (i + 1)
                ],
                (1 << 10) - 1,
            )
            for i in range(MLDSA_K)
        ]
        return rho, t1

    @classmethod
    def sk_encode(
        cls,
        rho: bytes,
        k_key: bytes,
        tr: bytes,
        s1: list[list[int]],
        s2: list[list[int]],
        t0: list[list[int]],
    ) -> bytes:
        s1_c = [[_mldsa_to_centered(x) for x in p] for p in s1]
        s2_c = [[_mldsa_to_centered(x) for x in p] for p in s2]
        return (
            rho
            + k_key
            + tr
            + b"".join(cls.bit_pack(p, MLDSA_ETA, MLDSA_ETA) for p in s1_c)
            + b"".join(cls.bit_pack(p, MLDSA_ETA, MLDSA_ETA) for p in s2_c)
            + b"".join(cls.bit_pack(p, (1 << (MLDSA_D - 1)) - 1, 1 << (MLDSA_D - 1)) for p in t0)
        )

    @classmethod
    def sk_decode(
        cls, sk: bytes
    ) -> tuple[bytes, bytes, bytes, list[list[int]], list[list[int]], list[list[int]]] | None:
        if len(sk) != MLDSA_SK_BYTES:
            return None
        rho, k_key, tr = sk[0:32], sk[32:64], sk[64:128]
        off = 128
        s1: list[list[int]] = []
        for _ in range(MLDSA_L):
            poly = cls.polyeta_unpack_strict(sk[off : off + MLDSA_POLYETA_PACKEDBYTES])
            if poly is None:
                return None
            s1.append(poly)
            off += MLDSA_POLYETA_PACKEDBYTES
        s2: list[list[int]] = []
        for _ in range(MLDSA_K):
            poly = cls.polyeta_unpack_strict(sk[off : off + MLDSA_POLYETA_PACKEDBYTES])
            if poly is None:
                return None
            s2.append(poly)
            off += MLDSA_POLYETA_PACKEDBYTES
        t0: list[list[int]] = []
        for _ in range(MLDSA_K):
            t0.append(
                [
                    x % MLDSA_Q
                    for x in cls.bit_unpack(
                        sk[off : off + MLDSA_POLYT0_PACKEDBYTES], (1 << (MLDSA_D - 1)) - 1, 1 << (MLDSA_D - 1)
                    )
                ]
            )
            off += MLDSA_POLYT0_PACKEDBYTES
        return rho, k_key, tr, s1, s2, t0

    @classmethod
    def sig_encode(cls, c_tilde: bytes, z: list[list[int]], h: list[list[int]]) -> bytes:
        z_c = [[_mldsa_to_centered(x) for x in p] for p in z]
        return c_tilde + b"".join(cls.bit_pack(p, MLDSA_GAMMA1 - 1, MLDSA_GAMMA1) for p in z_c) + cls.hint_bit_pack(h)

    @classmethod
    def sig_decode(cls, sig: bytes) -> tuple[bytes, list[list[int]], list[list[int]]] | None:
        if len(sig) != MLDSA_SIG_BYTES:
            return None
        c_tilde = sig[:MLDSA_CTILDE_BYTES]
        off = MLDSA_CTILDE_BYTES
        z: list[list[int]] = []
        for _ in range(MLDSA_L):
            z.append(cls.bit_unpack(sig[off : off + MLDSA_POLYZ_PACKEDBYTES], MLDSA_GAMMA1 - 1, MLDSA_GAMMA1))
            off += MLDSA_POLYZ_PACKEDBYTES
        h = cls.hint_bit_unpack(sig[off:])
        if h is None:
            return None
        return c_tilde, z, h

    @classmethod
    def w1_encode(cls, w1: list[list[int]]) -> bytes:
        return b"".join(cls.simple_bit_pack(p, MLDSA_DECOMPOSE_M - 1) for p in w1)

    @classmethod
    def keygen_internal(cls, xi: bytes) -> tuple[bytes, bytes]:
        if xi in cls._keygen_cache:
            return cls._keygen_cache[xi]
        expanded = cls.shake256(xi + bytes([MLDSA_K, MLDSA_L]), 128)
        rho, rho_prime, k_key = expanded[:32], expanded[32:96], expanded[96:128]
        a_hat = cls.expand_a(rho)
        s1, s2 = cls.expand_s(rho_prime)
        s1_hat = [cls.ntt(p) for p in s1]
        t: list[list[int]] = []
        for i in range(MLDSA_K):
            acc = [0] * MLDSA_N
            for j in range(MLDSA_L):
                acc = cls.poly_add(acc, cls.multiply_ntts(a_hat[i][j], s1_hat[j]))
            t.append(cls.poly_add(cls.inv_ntt(acc), s2[i]))
        t1 = [[cls.power2round(c)[0] for c in p] for p in t]
        t0 = [[cls.power2round(c)[1] for c in p] for p in t]
        pk = cls.pk_encode(rho, t1)
        tr = cls.shake256(pk, MLDSA_TR_BYTES)
        sk = cls.sk_encode(rho, k_key, tr, s1, s2, t0)
        cls._keygen_cache[xi] = (pk, sk)
        return pk, sk

    @classmethod
    def sign_pure(cls, sk: bytes, msg: bytes, ctx: bytes, rnd: bytes) -> bytes:
        tr = sk[64:128]
        mu = cls.shake256(tr + bytes([0, len(ctx)]) + ctx + msg, MLDSA_CRH_BYTES)
        decoded = cls.sk_decode(sk)
        if decoded is None:
            raise ValueError("Malformed ML-DSA-87 secret key")
        rho, k_key, _tr, s1, s2, t0 = decoded
        s1_hat = [cls.ntt(p) for p in s1]
        s2_hat = [cls.ntt(p) for p in s2]
        t0_hat = [cls.ntt(p) for p in t0]
        a_hat = cls.expand_a(rho)
        rho_pp = cls.shake256(k_key + rnd + mu, MLDSA_CRH_BYTES)
        kappa = 0
        for _ in range(MLDSA_SIGN_MAX_ATTEMPTS):
            y = cls.expand_mask(rho_pp, kappa)
            y_hat = [cls.ntt(p) for p in y]
            w: list[list[int]] = []
            for i in range(MLDSA_K):
                acc = [0] * MLDSA_N
                for j in range(MLDSA_L):
                    acc = cls.poly_add(acc, cls.multiply_ntts(a_hat[i][j], y_hat[j]))
                w.append(cls.inv_ntt(acc))
            w1 = [[cls.highbits(c) for c in p] for p in w]
            c_tilde = cls.shake256(mu + cls.w1_encode(w1), MLDSA_CTILDE_BYTES)
            c = cls.sample_in_ball(c_tilde)
            c_hat = cls.ntt(c)
            cs1 = [cls.inv_ntt(cls.multiply_ntts(c_hat, s1_hat[j])) for j in range(MLDSA_L)]
            cs2 = [cls.inv_ntt(cls.multiply_ntts(c_hat, s2_hat[i])) for i in range(MLDSA_K)]
            z = [cls.poly_add(y[j], cs1[j]) for j in range(MLDSA_L)]
            r0 = [[cls.lowbits((w[i][idx] - cs2[i][idx]) % MLDSA_Q) for idx in range(MLDSA_N)] for i in range(MLDSA_K)]
            if cls.inf_norm_vec(z) >= MLDSA_GAMMA1 - MLDSA_BETA or cls.inf_norm_vec(r0) >= MLDSA_GAMMA2 - MLDSA_BETA:
                kappa += MLDSA_L
                continue
            ct0 = [cls.inv_ntt(cls.multiply_ntts(c_hat, t0_hat[i])) for i in range(MLDSA_K)]
            h = [
                [
                    cls.make_hint((-ct0[i][idx]) % MLDSA_Q, (w[i][idx] - cs2[i][idx] + ct0[i][idx]) % MLDSA_Q)
                    for idx in range(MLDSA_N)
                ]
                for i in range(MLDSA_K)
            ]
            if cls.inf_norm_vec(ct0) >= MLDSA_GAMMA2 or sum(sum(p) for p in h) > MLDSA_OMEGA:
                kappa += MLDSA_L
                continue
            return cls.sig_encode(c_tilde, z, h)
        raise RuntimeError("ML-DSA-87 signing exceeded max attempts")

    @classmethod
    def verify_pure(cls, pk: bytes, msg: bytes, ctx: bytes, sig: bytes) -> bool:
        if len(pk) != MLDSA_PK_BYTES or len(ctx) > MLDSA_MAX_CTX_LEN:
            return False
        decoded = cls.sig_decode(sig)
        if decoded is None:
            return False
        c_tilde, z, h = decoded
        if max(max(abs(c) for c in p) for p in z) >= MLDSA_GAMMA1 - MLDSA_BETA:
            return False
        tr = cls.shake256(pk, MLDSA_TR_BYTES)
        mu = cls.shake256(tr + bytes([0, len(ctx)]) + ctx + msg, MLDSA_CRH_BYTES)
        rho, t1 = cls.pk_decode(pk)
        a_hat = cls.expand_a(rho)
        c = cls.sample_in_ball(c_tilde)
        c_hat = cls.ntt(c)
        z_hat = [cls.ntt([x % MLDSA_Q for x in p]) for p in z]
        t1_2d_hat = [cls.ntt([(x << MLDSA_D) % MLDSA_Q for x in p]) for p in t1]
        w_approx: list[list[int]] = []
        for i in range(MLDSA_K):
            acc = [0] * MLDSA_N
            for j in range(MLDSA_L):
                acc = cls.poly_add(acc, cls.multiply_ntts(a_hat[i][j], z_hat[j]))
            ct1 = cls.multiply_ntts(c_hat, t1_2d_hat[i])
            w_approx.append(cls.inv_ntt(cls.poly_sub(acc, ct1)))
        w1_prime = [[cls.use_hint(h[i][idx], w_approx[i][idx]) for idx in range(MLDSA_N)] for i in range(MLDSA_K)]
        c_tilde_prime = cls.shake256(mu + cls.w1_encode(w1_prime), MLDSA_CTILDE_BYTES)
        return hmac.compare_digest(c_tilde_prime, c_tilde)


# ---------------------------------------------------------------------------
# Pure-Python RFC 8446 + RFC 10024 + RFC 7250 Canonical Wire Codecs
# ---------------------------------------------------------------------------


def _hs_hdr(msg_type: int, body_len: int) -> bytes:
    return bytes([msg_type, (body_len >> 16) & 0xFF, (body_len >> 8) & 0xFF, body_len & 0xFF])


def _parse_hs_hdr(buf: bytes) -> tuple[int, int] | None:
    if len(buf) < TLS13_HS_HDR_LEN:
        return None
    body_len = (buf[1] << 16) | (buf[2] << 8) | buf[3]
    return buf[0], body_len


def encode_client_hello(client_random: bytes, client_share: bytes) -> bytes:
    if len(client_random) != TLS13_RANDOM_LEN or len(client_share) != HYBRID_CLIENT_SHARE_BYTES:
        raise ValueError("Invalid ClientHello inputs")
    ext_sv = struct.pack(">HHBH", TLS13_EXT_SUPPORTED_VERSIONS, 3, 2, TLS13_VERSION)
    ext_sg = struct.pack(">HHHH", TLS13_EXT_SUPPORTED_GROUPS, 4, 2, TLS13_CNSA2_GROUP_ID)
    ext_sa = struct.pack(">HHHH", TLS13_EXT_SIGNATURE_ALGORITHMS, 4, 2, TLS13_SIG_ALG_MLDSA87)
    ext_ks = (
        struct.pack(">HHHHH", TLS13_EXT_KEY_SHARE, 1671, 1669, TLS13_CNSA2_GROUP_ID, HYBRID_CLIENT_SHARE_BYTES)
        + client_share
    )
    exts = ext_sv + ext_sg + ext_sa + ext_ks
    body = (
        struct.pack(">H", TLS13_LEGACY_VERSION)
        + client_random
        + b"\x00"
        + struct.pack(">HH", 2, TLS13_CNSA2_CIPHER_SUITE)
        + b"\x01\x00"
        + struct.pack(">H", len(exts))
        + exts
    )
    assert len(body) == TLS13_CH_BODY_LEN
    return _hs_hdr(TLS13_HS_CLIENT_HELLO, TLS13_CH_BODY_LEN) + body


def decode_client_hello(msg: bytes) -> tuple[int, bytes, bytes]:
    if len(msg) != TLS13_CH_MSG_LEN:
        return TLS13_ERR_DECODE, b"", b""
    hdr = _parse_hs_hdr(msg)
    if hdr is None or hdr[0] != TLS13_HS_CLIENT_HELLO or hdr[1] != TLS13_CH_BODY_LEN:
        return TLS13_ERR_DECODE, b"", b""
    b = msg[TLS13_HS_HDR_LEN:]
    if struct.unpack(">H", b[0:2])[0] != TLS13_LEGACY_VERSION:
        return TLS13_ERR_UNSUPPORTED_VERSION, b"", b""
    client_random = b[2:34]
    if b[34] != 0:
        return TLS13_ERR_DECODE, b"", b""
    if struct.unpack(">H", b[35:37])[0] != 2:
        return TLS13_ERR_DECODE, b"", b""
    if struct.unpack(">H", b[37:39])[0] != TLS13_CNSA2_CIPHER_SUITE:
        return TLS13_ERR_UNSUPPORTED_CIPHER, b"", b""
    if b[39:41] != b"\x01\x00":
        return TLS13_ERR_DECODE, b"", b""
    if struct.unpack(">H", b[41:43])[0] != 1698:
        return TLS13_ERR_DECODE, b"", b""
    # Ext 1: supported_versions (offsets 43..49)
    et1, el1, vl1, ver = struct.unpack(">HHBH", b[43:50])
    if et1 != TLS13_EXT_SUPPORTED_VERSIONS or el1 != 3 or vl1 != 2:
        return TLS13_ERR_DECODE, b"", b""
    if ver != TLS13_VERSION:
        return TLS13_ERR_UNSUPPORTED_VERSION, b"", b""
    # Ext 2: supported_groups (offsets 50..57)
    et2, el2, gl2, grp = struct.unpack(">HHHH", b[50:58])
    if et2 != TLS13_EXT_SUPPORTED_GROUPS or el2 != 4 or gl2 != 2:
        return TLS13_ERR_DECODE, b"", b""
    if grp != TLS13_CNSA2_GROUP_ID:
        return TLS13_ERR_UNSUPPORTED_GROUP, b"", b""
    # Ext 3: signature_algorithms (offsets 58..65)
    et3, el3, al3, alg = struct.unpack(">HHHH", b[58:66])
    if et3 != TLS13_EXT_SIGNATURE_ALGORITHMS or el3 != 4 or al3 != 2:
        return TLS13_ERR_DECODE, b"", b""
    if alg != TLS13_SIG_ALG_MLDSA87:
        return TLS13_ERR_UNSUPPORTED_SIGALG, b"", b""
    # Ext 4: key_share (offsets 66..1740)
    et4, el4, csl4, ks_grp, kex_len = struct.unpack(">HHHHH", b[66:76])
    if et4 != TLS13_EXT_KEY_SHARE or el4 != 1671 or csl4 != 1669:
        return TLS13_ERR_DECODE, b"", b""
    if ks_grp != TLS13_CNSA2_GROUP_ID:
        return TLS13_ERR_UNSUPPORTED_GROUP, b"", b""
    if kex_len != HYBRID_CLIENT_SHARE_BYTES:
        return TLS13_ERR_DECODE, b"", b""
    return TLS13_OK, client_random, b[76:1741]


def encode_server_hello(server_random: bytes, server_share: bytes) -> bytes:
    if len(server_random) != TLS13_RANDOM_LEN or len(server_share) != HYBRID_SERVER_SHARE_BYTES:
        raise ValueError("Invalid ServerHello inputs")
    ext_sv = struct.pack(">HHH", TLS13_EXT_SUPPORTED_VERSIONS, 2, TLS13_VERSION)
    ext_ks = (
        struct.pack(">HHHH", TLS13_EXT_KEY_SHARE, 1669, TLS13_CNSA2_GROUP_ID, HYBRID_SERVER_SHARE_BYTES) + server_share
    )
    exts = ext_sv + ext_ks
    body = (
        struct.pack(">H", TLS13_LEGACY_VERSION)
        + server_random
        + b"\x00"
        + struct.pack(">HBH", TLS13_CNSA2_CIPHER_SUITE, 0, len(exts))
        + exts
    )
    assert len(body) == TLS13_SH_BODY_LEN
    return _hs_hdr(TLS13_HS_SERVER_HELLO, TLS13_SH_BODY_LEN) + body


def check_server_random(server_random: bytes) -> int:
    if len(server_random) != TLS13_RANDOM_LEN:
        return TLS13_ERR_DECODE
    if hmac.compare_digest(server_random, TLS13_HRR_RANDOM):
        return TLS13_ERR_HRR_REJECTED
    tail = server_random[24:32]
    if hmac.compare_digest(tail, TLS13_DOWNGRADE_TLS12) or hmac.compare_digest(tail, TLS13_DOWNGRADE_TLS11):
        return TLS13_ERR_DOWNGRADE
    return TLS13_OK


def decode_server_hello(msg: bytes) -> tuple[int, bytes, bytes]:
    if len(msg) != TLS13_SH_MSG_LEN:
        return TLS13_ERR_DECODE, b"", b""
    hdr = _parse_hs_hdr(msg)
    if hdr is None or hdr[0] != TLS13_HS_SERVER_HELLO or hdr[1] != TLS13_SH_BODY_LEN:
        return TLS13_ERR_DECODE, b"", b""
    b = msg[TLS13_HS_HDR_LEN:]
    if struct.unpack(">H", b[0:2])[0] != TLS13_LEGACY_VERSION:
        return TLS13_ERR_UNSUPPORTED_VERSION, b"", b""
    server_random = b[2:34]
    rc_rand = check_server_random(server_random)
    if rc_rand != TLS13_OK:
        return rc_rand, b"", b""
    if b[34] != 0:
        return TLS13_ERR_DECODE, b"", b""
    if struct.unpack(">H", b[35:37])[0] != TLS13_CNSA2_CIPHER_SUITE:
        return TLS13_ERR_UNSUPPORTED_CIPHER, b"", b""
    if b[37] != 0:
        return TLS13_ERR_DECODE, b"", b""
    if struct.unpack(">H", b[38:40])[0] != 1679:
        return TLS13_ERR_DECODE, b"", b""
    et1, el1, ver = struct.unpack(">HHH", b[40:46])
    if et1 != TLS13_EXT_SUPPORTED_VERSIONS or el1 != 2:
        return TLS13_ERR_DECODE, b"", b""
    if ver != TLS13_VERSION:
        return TLS13_ERR_UNSUPPORTED_VERSION, b"", b""
    et2, el2, grp, kex_len = struct.unpack(">HHHH", b[46:54])
    if et2 != TLS13_EXT_KEY_SHARE or el2 != 1669:
        return TLS13_ERR_DECODE, b"", b""
    if grp != TLS13_CNSA2_GROUP_ID:
        return TLS13_ERR_UNSUPPORTED_GROUP, b"", b""
    if kex_len != HYBRID_SERVER_SHARE_BYTES:
        return TLS13_ERR_DECODE, b"", b""
    return TLS13_OK, server_random, b[54:1719]


def encode_encrypted_extensions() -> bytes:
    return _hs_hdr(TLS13_HS_ENCRYPTED_EXTENSIONS, TLS13_EE_BODY_LEN) + b"\x00\x00"


def decode_encrypted_extensions(msg: bytes) -> int:
    return TLS13_OK if msg == encode_encrypted_extensions() else TLS13_ERR_DECODE


def encode_certificate_request() -> bytes:
    body = b"\x00" + struct.pack(">HHHHH", 8, TLS13_EXT_SIGNATURE_ALGORITHMS, 4, 2, TLS13_SIG_ALG_MLDSA87)
    assert len(body) == TLS13_CR_BODY_LEN
    return _hs_hdr(TLS13_HS_CERTIFICATE_REQUEST, TLS13_CR_BODY_LEN) + body


def decode_certificate_request(msg: bytes) -> int:
    if len(msg) != TLS13_CR_MSG_LEN:
        return TLS13_ERR_DECODE
    hdr = _parse_hs_hdr(msg)
    if hdr is None or hdr[0] != TLS13_HS_CERTIFICATE_REQUEST or hdr[1] != TLS13_CR_BODY_LEN:
        return TLS13_ERR_DECODE
    b = msg[TLS13_HS_HDR_LEN:]
    if b[0] != 0:
        return TLS13_ERR_DECODE
    exts_len, et, el, al, alg = struct.unpack(">HHHHH", b[1:11])
    if exts_len != 8 or et != TLS13_EXT_SIGNATURE_ALGORITHMS or el != 4 or al != 2:
        return TLS13_ERR_DECODE
    if alg != TLS13_SIG_ALG_MLDSA87:
        return TLS13_ERR_UNSUPPORTED_SIGALG
    return TLS13_OK


def encode_certificate(pk: bytes) -> bytes:
    if len(pk) != MLDSA_PK_BYTES:
        raise ValueError("Invalid ML-DSA-87 public key length")
    entry_len = 3 + MLDSA_PK_BYTES + 2  # 2597
    body = (
        b"\x00"
        + bytes([(entry_len >> 16) & 0xFF, (entry_len >> 8) & 0xFF, entry_len & 0xFF])
        + bytes([(MLDSA_PK_BYTES >> 16) & 0xFF, (MLDSA_PK_BYTES >> 8) & 0xFF, MLDSA_PK_BYTES & 0xFF])
        + pk
        + b"\x00\x00"
    )
    assert len(body) == TLS13_CERT_BODY_LEN
    return _hs_hdr(TLS13_HS_CERTIFICATE, TLS13_CERT_BODY_LEN) + body


def decode_certificate(msg: bytes) -> tuple[int, bytes]:
    if len(msg) != TLS13_CERT_MSG_LEN:
        return TLS13_ERR_DECODE, b""
    hdr = _parse_hs_hdr(msg)
    if hdr is None or hdr[0] != TLS13_HS_CERTIFICATE or hdr[1] != TLS13_CERT_BODY_LEN:
        return TLS13_ERR_DECODE, b""
    b = msg[TLS13_HS_HDR_LEN:]
    list_len = (b[1] << 16) | (b[2] << 8) | b[3]
    pk_len = (b[4] << 16) | (b[5] << 8) | b[6]
    if b[0] != 0 or list_len != 2597 or pk_len != MLDSA_PK_BYTES or b[2599:2601] != b"\x00\x00":
        return TLS13_ERR_DECODE, b""
    return TLS13_OK, b[7:2599]


def build_cv_input(is_server: bool, transcript_hash: bytes) -> bytes:
    if len(transcript_hash) != TLS13_SHA384_HASH_LEN:
        raise ValueError("Transcript hash must be 48 bytes")
    ctx = TLS13_CV_SERVER_CONTEXT if is_server else TLS13_CV_CLIENT_CONTEXT
    out = (b"\x20" * TLS13_CV_PAD_LEN) + ctx + b"\x00" + transcript_hash
    assert len(out) == TLS13_CV_INPUT_LEN
    return out


def encode_certificate_verify(sig: bytes) -> bytes:
    if len(sig) != MLDSA_SIG_BYTES:
        raise ValueError("Invalid ML-DSA-87 signature length")
    body = struct.pack(">HH", TLS13_SIG_ALG_MLDSA87, MLDSA_SIG_BYTES) + sig
    assert len(body) == TLS13_CV_BODY_LEN
    return _hs_hdr(TLS13_HS_CERTIFICATE_VERIFY, TLS13_CV_BODY_LEN) + body


def decode_certificate_verify(msg: bytes) -> tuple[int, bytes]:
    if len(msg) != TLS13_CV_MSG_LEN:
        return TLS13_ERR_DECODE, b""
    hdr = _parse_hs_hdr(msg)
    if hdr is None or hdr[0] != TLS13_HS_CERTIFICATE_VERIFY or hdr[1] != TLS13_CV_BODY_LEN:
        return TLS13_ERR_DECODE, b""
    b = msg[TLS13_HS_HDR_LEN:]
    alg, sig_len = struct.unpack(">HH", b[0:4])
    if alg != TLS13_SIG_ALG_MLDSA87:
        return TLS13_ERR_UNSUPPORTED_SIGALG, b""
    if sig_len != MLDSA_SIG_BYTES:
        return TLS13_ERR_DECODE, b""
    return TLS13_OK, b[4:4631]


def encode_finished(verify_data: bytes) -> bytes:
    if len(verify_data) != TLS13_FINISHED_LEN:
        raise ValueError("Finished verify_data must be 48 bytes")
    return _hs_hdr(TLS13_HS_FINISHED, TLS13_FINISHED_LEN) + verify_data


def decode_finished(msg: bytes) -> tuple[int, bytes]:
    if len(msg) != TLS13_FINISHED_MSG_LEN:
        return TLS13_ERR_DECODE, b""
    hdr = _parse_hs_hdr(msg)
    if hdr is None or hdr[0] != TLS13_HS_FINISHED or hdr[1] != TLS13_FINISHED_LEN:
        return TLS13_ERR_DECODE, b""
    return TLS13_OK, msg[TLS13_HS_HDR_LEN:]


def encode_key_update(request_update: int) -> tuple[int, bytes]:
    if request_update not in (TLS13_KEY_UPDATE_NOT_REQUESTED, TLS13_KEY_UPDATE_REQUESTED):
        return TLS13_ERR_INVALID_ARG, b""
    return TLS13_OK, _hs_hdr(TLS13_HS_KEY_UPDATE, TLS13_KEY_UPDATE_BODY_LEN) + bytes([request_update])


def decode_key_update(msg: bytes) -> tuple[int, int]:
    if len(msg) != TLS13_KEY_UPDATE_MSG_LEN:
        return TLS13_ERR_DECODE, 0
    hdr = _parse_hs_hdr(msg)
    if hdr is None or hdr[0] != TLS13_HS_KEY_UPDATE or hdr[1] != TLS13_KEY_UPDATE_BODY_LEN:
        return TLS13_ERR_DECODE, 0
    req = msg[4]
    if req not in (TLS13_KEY_UPDATE_NOT_REQUESTED, TLS13_KEY_UPDATE_REQUESTED):
        return TLS13_ERR_DECODE, 0
    return TLS13_OK, req


def encode_alert(level: int, description: int) -> bytes:
    return bytes([level & 0xFF, description & 0xFF])


def decode_alert(buf: bytes) -> tuple[int, int, int]:
    if len(buf) != TLS13_ALERT_LEN:
        return TLS13_ERR_DECODE, 0, 0
    if buf[0] not in (TLS13_ALERT_WARNING, TLS13_ALERT_FATAL):
        return TLS13_ERR_DECODE, 0, 0
    return TLS13_OK, buf[0], buf[1]


# ---------------------------------------------------------------------------
# Pure-Python Strict Monotonic TLS 1.3 CNSA 2.0 Connection State Machine
# ---------------------------------------------------------------------------


class Tls13AeadCtx:
    def __init__(self, key: bytes | None = None, iv: bytes | None = None, seq: int = 0) -> None:
        self.key: bytes = (b"\x00" * TLS13_AES256_GCM_KEY_LEN) if key is None else key
        self.iv: bytes = (b"\x00" * TLS13_AES256_GCM_IV_LEN) if iv is None else iv
        self.seq: int = seq

    def zeroize(self) -> None:
        self.key = b"\x00" * TLS13_AES256_GCM_KEY_LEN
        self.iv = b"\x00" * TLS13_AES256_GCM_IV_LEN
        self.seq = 0

    def protect(self, content: bytes, content_type: int, pad_len: int = 0) -> tuple[bytes, bytes] | None:
        res = tls13_record_protect(self.key, self.iv, self.seq, content, content_type, pad_len)
        if res is None:
            return None
        aad, enc, next_seq = res
        self.seq = next_seq
        return aad, enc

    def unprotect(self, aad: bytes, enc: bytes) -> tuple[bytes, int] | None:
        res = tls13_record_unprotect(self.key, self.iv, self.seq, aad, enc)
        if res is None:
            return None
        content, ctype, next_seq = res
        self.seq = next_seq
        return content, ctype


class Tls13Cnsa2Conn:
    """Reference state machine mirroring tls13_conn_t and Phase 2 C/Rocq semantics."""

    def __init__(self, role: int, require_client_auth: int = 0) -> None:
        self.role: int = role
        self.state: int = TLS13_ST_INIT if role == TLS13_ROLE_CLIENT else TLS13_ST_S_WAIT_CH
        self.require_client_auth: int = 1 if (role == TLS13_ROLE_SERVER and require_client_auth != 0) else 0
        self.cert_requested: int = 0
        self.peer_cert_received: int = 0
        self.peer_cv_verified: int = 0
        self.peer_fin_verified: int = 0
        self.hs_keys_active: int = 0
        self.app_keys_active: int = 0
        self.ephem_active: int = 0
        self.key_updates_tx: int = 0
        self.key_updates_rx: int = 0
        self.last_alert: int = 0
        self.peer_pk_pinned: int = 0
        self.pending_key_update_tx: int = 0
        self.transcript_buf: bytearray = bytearray()
        self.client_random: bytes = b"\x00" * TLS13_RANDOM_LEN
        self.server_random: bytes = b"\x00" * TLS13_RANDOM_LEN
        self.expected_peer_pk: bytes = b"\x00" * MLDSA_PK_BYTES
        self.peer_pk: bytes = b"\x00" * MLDSA_PK_BYTES
        self.ephem_ec_sk: bytes = b"\x00" * P384_SCALAR_BYTES
        self.ephem_mlkem_dk: bytes = b"\x00" * MLKEM_DK_BYTES
        self.handshake_secret: bytes = b"\x00" * TLS13_SHA384_HASH_LEN
        self.client_hs_traffic_secret: bytes = b"\x00" * TLS13_SHA384_HASH_LEN
        self.server_hs_traffic_secret: bytes = b"\x00" * TLS13_SHA384_HASH_LEN
        self.hs_tx_aead: Tls13AeadCtx = Tls13AeadCtx()
        self.hs_rx_aead: Tls13AeadCtx = Tls13AeadCtx()
        self.master_secret: bytes = b"\x00" * TLS13_SHA384_HASH_LEN
        self.client_app_traffic_secret: bytes = b"\x00" * TLS13_SHA384_HASH_LEN
        self.server_app_traffic_secret: bytes = b"\x00" * TLS13_SHA384_HASH_LEN
        self.app_tx_aead: Tls13AeadCtx = Tls13AeadCtx()
        self.app_rx_aead: Tls13AeadCtx = Tls13AeadCtx()
        self.sf_transcript_hash: bytes = b"\x00" * TLS13_SHA384_HASH_LEN

    def clone(self) -> Tls13Cnsa2Conn:
        return copy.deepcopy(self)

    def pin_peer_pk(self, pk: bytes) -> int:
        if len(pk) != MLDSA_PK_BYTES:
            return TLS13_ERR_INVALID_ARG
        if self.role == TLS13_ROLE_CLIENT:
            if self.state != TLS13_ST_INIT:
                return TLS13_ERR_STATE
        elif self.role == TLS13_ROLE_SERVER:
            if self.state != TLS13_ST_S_WAIT_CH:
                return TLS13_ERR_STATE
        else:
            return TLS13_ERR_STATE
        self.expected_peer_pk = pk
        self.peer_pk_pinned = 1
        return TLS13_OK

    def transcript_hash(self) -> bytes:
        return hashlib.sha384(self.transcript_buf).digest()

    def _zeroize_ephem(self) -> None:
        self.ephem_ec_sk = b"\x00" * P384_SCALAR_BYTES
        self.ephem_mlkem_dk = b"\x00" * MLKEM_DK_BYTES
        self.ephem_active = 0

    def _zeroize_hs_keys(self) -> None:
        self.handshake_secret = b"\x00" * TLS13_SHA384_HASH_LEN
        self.client_hs_traffic_secret = b"\x00" * TLS13_SHA384_HASH_LEN
        self.server_hs_traffic_secret = b"\x00" * TLS13_SHA384_HASH_LEN
        self.hs_tx_aead.zeroize()
        self.hs_rx_aead.zeroize()
        self.hs_keys_active = 0

    def _zeroize_app_keys(self) -> None:
        self.master_secret = b"\x00" * TLS13_SHA384_HASH_LEN
        self.sf_transcript_hash = b"\x00" * TLS13_SHA384_HASH_LEN
        self.client_app_traffic_secret = b"\x00" * TLS13_SHA384_HASH_LEN
        self.server_app_traffic_secret = b"\x00" * TLS13_SHA384_HASH_LEN
        self.app_tx_aead.zeroize()
        self.app_rx_aead.zeroize()
        self.app_keys_active = 0
        self.pending_key_update_tx = 0

    def _fail(self, rc: int, alert: int) -> int:
        self.last_alert = alert
        self.state = TLS13_ST_ERROR
        self.pending_key_update_tx = 0
        self._zeroize_ephem()
        self._zeroize_hs_keys()
        self._zeroize_app_keys()
        return rc

    # --- Client Flight 1 ---
    def client_build_hello(
        self, client_random: bytes, ec_sk: bytes, mlkem_d: bytes, mlkem_z: bytes
    ) -> tuple[int, bytes]:
        if self.role != TLS13_ROLE_CLIENT or self.state != TLS13_ST_INIT:
            return TLS13_ERR_STATE, b""
        if len(client_random) != TLS13_RANDOM_LEN:
            return TLS13_ERR_INVALID_ARG, b""
        kg = SecP384r1MlKem1024Hybrid.client_keygen(ec_sk, mlkem_d, mlkem_z)
        if kg is None:
            return self._fail(TLS13_ERR_CRYPTO, TLS13_ALERT_ILLEGAL_PARAMETER), b""
        client_share, mlkem_dk = kg
        self.client_random = client_random
        self.ephem_ec_sk = ec_sk
        self.ephem_mlkem_dk = mlkem_dk
        self.ephem_active = 1
        ch = encode_client_hello(client_random, client_share)
        self.transcript_buf.extend(ch)
        self.state = TLS13_ST_C_WAIT_SH
        return TLS13_OK, ch

    # --- Server Flight 2 ---
    def server_process_client_hello_and_build_flight(
        self,
        ch_msg: bytes,
        server_random: bytes,
        server_ec_sk: bytes,
        mlkem_m: bytes,
        server_pk: bytes,
        server_sk: bytes,
        server_sig_rnd: bytes,
    ) -> tuple[int, dict[str, Any]]:
        if self.role != TLS13_ROLE_SERVER or self.state != TLS13_ST_S_WAIT_CH:
            return TLS13_ERR_STATE, {}
        rc_rand = check_server_random(server_random)
        if rc_rand != TLS13_OK:
            return self._fail(rc_rand, TLS13_ALERT_ILLEGAL_PARAMETER), {}
        rc_ch, client_random, client_share = decode_client_hello(ch_msg)
        if rc_ch != TLS13_OK:
            alert = (
                TLS13_ALERT_PROTOCOL_VERSION
                if rc_ch == TLS13_ERR_UNSUPPORTED_VERSION
                else TLS13_ALERT_ILLEGAL_PARAMETER
            )
            return self._fail(rc_ch, alert), {}
        if not SecP384r1MlKem1024Hybrid.validate_client_share(client_share):
            return self._fail(TLS13_ERR_CRYPTO, TLS13_ALERT_ILLEGAL_PARAMETER), {}
        self.client_random = client_random
        self.server_random = server_random
        self.transcript_buf.extend(ch_msg)

        enc = SecP384r1MlKem1024Hybrid.server_encaps(server_ec_sk, mlkem_m, client_share)
        if enc is None:
            return self._fail(TLS13_ERR_CRYPTO, TLS13_ALERT_ILLEGAL_PARAMETER), {}
        server_share, hybrid_ss = enc

        sh_msg = encode_server_hello(server_random, server_share)
        self.transcript_buf.extend(sh_msg)
        ch_sh_hash = self.transcript_hash()

        hs_keys = Tls13HkdfSha384.derive_handshake_keys(None, hybrid_ss, ch_sh_hash)
        self.handshake_secret = hs_keys["handshake_secret"]
        self.client_hs_traffic_secret = hs_keys["client_hs_traffic_secret"]
        self.server_hs_traffic_secret = hs_keys["server_hs_traffic_secret"]
        self.hs_tx_aead = Tls13AeadCtx(hs_keys["server_hs_key"], hs_keys["server_hs_iv"], 0)
        self.hs_rx_aead = Tls13AeadCtx(hs_keys["client_hs_key"], hs_keys["client_hs_iv"], 0)
        self.hs_keys_active = 1

        ee_msg = encode_encrypted_extensions()
        self.transcript_buf.extend(ee_msg)
        ee_rec = self.hs_tx_aead.protect(ee_msg, TLS13_CT_HANDSHAKE)
        assert ee_rec is not None

        cr_msg = b""
        cr_rec: tuple[bytes, bytes] | None = None
        if self.require_client_auth != 0:
            cr_msg = encode_certificate_request()
            self.transcript_buf.extend(cr_msg)
            cr_rec = self.hs_tx_aead.protect(cr_msg, TLS13_CT_HANDSHAKE)
            assert cr_rec is not None
            self.cert_requested = 1

        cert_msg = encode_certificate(server_pk)
        self.transcript_buf.extend(cert_msg)
        cert_rec = self.hs_tx_aead.protect(cert_msg, TLS13_CT_HANDSHAKE)
        assert cert_rec is not None

        cert_hash = self.transcript_hash()
        cv_input = build_cv_input(True, cert_hash)
        sig = Fips204MlDsa87.sign_pure(server_sk, cv_input, b"", server_sig_rnd)
        cv_msg = encode_certificate_verify(sig)
        self.transcript_buf.extend(cv_msg)
        cv_rec = self.hs_tx_aead.protect(cv_msg, TLS13_CT_HANDSHAKE)
        assert cv_rec is not None

        cv_hash = self.transcript_hash()
        server_verify_data = Tls13HkdfSha384.compute_finished(self.server_hs_traffic_secret, cv_hash)
        sf_msg = encode_finished(server_verify_data)
        self.transcript_buf.extend(sf_msg)
        sf_rec = self.hs_tx_aead.protect(sf_msg, TLS13_CT_HANDSHAKE)
        assert sf_rec is not None

        self.sf_transcript_hash = self.transcript_hash()
        app_keys = Tls13HkdfSha384.derive_app_keys(self.handshake_secret, self.sf_transcript_hash)
        self.master_secret = app_keys["master_secret"]
        self.client_app_traffic_secret = app_keys["client_app_traffic_secret_0"]
        self.server_app_traffic_secret = app_keys["server_app_traffic_secret_0"]
        self.app_tx_aead = Tls13AeadCtx(app_keys["server_app_key"], app_keys["server_app_iv"], 0)
        self.app_rx_aead = Tls13AeadCtx(app_keys["client_app_key"], app_keys["client_app_iv"], 0)
        self.app_keys_active = 1

        self.state = TLS13_ST_S_WAIT_CLIENT_CERT if self.require_client_auth != 0 else TLS13_ST_S_WAIT_CLIENT_FIN
        return TLS13_OK, {
            "sh_msg": sh_msg,
            "ee_msg": ee_msg,
            "ee_rec": ee_rec,
            "cr_msg": cr_msg,
            "cr_rec": cr_rec,
            "cert_msg": cert_msg,
            "cert_rec": cert_rec,
            "cv_msg": cv_msg,
            "cv_rec": cv_rec,
            "sf_msg": sf_msg,
            "sf_rec": sf_rec,
            "ch_sh_hash": ch_sh_hash,
            "server_verify_data": server_verify_data,
        }

    # --- Client processes Server Flight 2 ---
    def client_process_server_hello(self, sh_msg: bytes) -> int:
        if self.role != TLS13_ROLE_CLIENT or self.state != TLS13_ST_C_WAIT_SH:
            return TLS13_ERR_STATE
        rc_sh, server_random, server_share = decode_server_hello(sh_msg)
        if rc_sh != TLS13_OK:
            alert = (
                TLS13_ALERT_PROTOCOL_VERSION
                if rc_sh == TLS13_ERR_UNSUPPORTED_VERSION
                else TLS13_ALERT_ILLEGAL_PARAMETER
            )
            return self._fail(rc_sh, alert)
        dec = SecP384r1MlKem1024Hybrid.client_decaps(self.ephem_ec_sk, self.ephem_mlkem_dk, server_share)
        self._zeroize_ephem()
        if dec is None:
            return self._fail(TLS13_ERR_CRYPTO, TLS13_ALERT_ILLEGAL_PARAMETER)
        hybrid_ss, _implicit_reject = dec
        self.server_random = server_random
        self.transcript_buf.extend(sh_msg)
        ch_sh_hash = self.transcript_hash()
        hs_keys = Tls13HkdfSha384.derive_handshake_keys(None, hybrid_ss, ch_sh_hash)
        self.handshake_secret = hs_keys["handshake_secret"]
        self.client_hs_traffic_secret = hs_keys["client_hs_traffic_secret"]
        self.server_hs_traffic_secret = hs_keys["server_hs_traffic_secret"]
        self.hs_tx_aead = Tls13AeadCtx(hs_keys["client_hs_key"], hs_keys["client_hs_iv"], 0)
        self.hs_rx_aead = Tls13AeadCtx(hs_keys["server_hs_key"], hs_keys["server_hs_iv"], 0)
        self.hs_keys_active = 1
        self.state = TLS13_ST_C_WAIT_EE
        return TLS13_OK

    def client_process_encrypted_hs_record(self, aad: bytes, enc: bytes) -> int:
        if self.role != TLS13_ROLE_CLIENT or self.hs_keys_active == 0:
            return TLS13_ERR_STATE
        if self.state not in (
            TLS13_ST_C_WAIT_EE,
            TLS13_ST_C_WAIT_CR_OR_CERT,
            TLS13_ST_C_WAIT_CERT,
            TLS13_ST_C_WAIT_CV,
            TLS13_ST_C_WAIT_FIN,
        ):
            return TLS13_ERR_STATE
        if len(enc) < GCM_TAG_BYTES + 1:
            return self._fail(TLS13_ERR_BAD_RECORD_MAC, TLS13_ALERT_BAD_RECORD_MAC)
        if len(enc) > TLS13_MAX_HS_RECORD_LEN:
            return self._fail(TLS13_ERR_DECODE, TLS13_ALERT_RECORD_OVERFLOW)
        unp = self.hs_rx_aead.unprotect(aad, enc)
        if unp is None:
            return self._fail(TLS13_ERR_BAD_RECORD_MAC, TLS13_ALERT_BAD_RECORD_MAC)
        msg, ctype = unp
        if ctype == TLS13_CT_ALERT:
            rc_al, _al_lvl, al_desc = decode_alert(msg)
            if rc_al != TLS13_OK:
                return self._fail(TLS13_ERR_DECODE, TLS13_ALERT_DECODE_ERROR)
            return self._fail(TLS13_ERR_ALERT_RECEIVED, al_desc)
        if ctype != TLS13_CT_HANDSHAKE or len(msg) < TLS13_HS_HDR_LEN:
            return self._fail(TLS13_ERR_UNEXPECTED_MSG, TLS13_ALERT_UNEXPECTED_MESSAGE)
        msg_type = msg[0]

        if self.state == TLS13_ST_C_WAIT_EE:
            if msg_type != TLS13_HS_ENCRYPTED_EXTENSIONS:
                return self._fail(TLS13_ERR_UNEXPECTED_MSG, TLS13_ALERT_UNEXPECTED_MESSAGE)
            if decode_encrypted_extensions(msg) != TLS13_OK:
                return self._fail(TLS13_ERR_DECODE, TLS13_ALERT_DECODE_ERROR)
            self.transcript_buf.extend(msg)
            self.state = TLS13_ST_C_WAIT_CR_OR_CERT
            return TLS13_OK

        if self.state == TLS13_ST_C_WAIT_CR_OR_CERT and msg_type == TLS13_HS_CERTIFICATE_REQUEST:
            rc_cr = decode_certificate_request(msg)
            if rc_cr != TLS13_OK:
                return self._fail(rc_cr, TLS13_ALERT_DECODE_ERROR)
            self.transcript_buf.extend(msg)
            self.cert_requested = 1
            self.state = TLS13_ST_C_WAIT_CERT
            return TLS13_OK

        if self.state in (TLS13_ST_C_WAIT_CR_OR_CERT, TLS13_ST_C_WAIT_CERT):
            if msg_type != TLS13_HS_CERTIFICATE:
                return self._fail(TLS13_ERR_UNEXPECTED_MSG, TLS13_ALERT_UNEXPECTED_MESSAGE)
            rc_cert, pk = decode_certificate(msg)
            if rc_cert != TLS13_OK:
                return self._fail(rc_cert, TLS13_ALERT_DECODE_ERROR)
            if self.peer_pk_pinned == 0 or not hmac.compare_digest(pk, self.expected_peer_pk):
                return self._fail(TLS13_ERR_PEER_PK_MISMATCH, TLS13_ALERT_DECRYPT_ERROR)
            self.peer_pk = pk
            self.peer_cert_received = 1
            self.transcript_buf.extend(msg)
            self.state = TLS13_ST_C_WAIT_CV
            return TLS13_OK

        if self.state == TLS13_ST_C_WAIT_CV:
            if msg_type != TLS13_HS_CERTIFICATE_VERIFY:
                return self._fail(TLS13_ERR_UNEXPECTED_MSG, TLS13_ALERT_UNEXPECTED_MESSAGE)
            rc_cv, sig = decode_certificate_verify(msg)
            if rc_cv != TLS13_OK:
                return self._fail(rc_cv, TLS13_ALERT_DECODE_ERROR)
            cv_input = build_cv_input(True, self.transcript_hash())
            if not Fips204MlDsa87.verify_pure(self.peer_pk, cv_input, b"", sig):
                return self._fail(TLS13_ERR_BAD_SIGNATURE, TLS13_ALERT_DECRYPT_ERROR)
            self.peer_cv_verified = 1
            self.transcript_buf.extend(msg)
            self.state = TLS13_ST_C_WAIT_FIN
            return TLS13_OK

        if self.state == TLS13_ST_C_WAIT_FIN:
            if msg_type != TLS13_HS_FINISHED:
                return self._fail(TLS13_ERR_UNEXPECTED_MSG, TLS13_ALERT_UNEXPECTED_MESSAGE)
            rc_fin, verify_data = decode_finished(msg)
            if rc_fin != TLS13_OK:
                return self._fail(rc_fin, TLS13_ALERT_DECODE_ERROR)
            expected = Tls13HkdfSha384.compute_finished(self.server_hs_traffic_secret, self.transcript_hash())
            if not hmac.compare_digest(verify_data, expected):
                return self._fail(TLS13_ERR_BAD_FINISHED, TLS13_ALERT_DECRYPT_ERROR)
            self.peer_fin_verified = 1
            self.transcript_buf.extend(msg)
            self.sf_transcript_hash = self.transcript_hash()
            app_keys = Tls13HkdfSha384.derive_app_keys(self.handshake_secret, self.sf_transcript_hash)
            self.master_secret = app_keys["master_secret"]
            self.client_app_traffic_secret = app_keys["client_app_traffic_secret_0"]
            self.server_app_traffic_secret = app_keys["server_app_traffic_secret_0"]
            self.app_tx_aead = Tls13AeadCtx(app_keys["client_app_key"], app_keys["client_app_iv"], 0)
            self.app_rx_aead = Tls13AeadCtx(app_keys["server_app_key"], app_keys["server_app_iv"], 0)
            self.app_keys_active = 1
            self.state = TLS13_ST_C_READY_FINISH
            return TLS13_OK

        return TLS13_ERR_STATE

    # --- Client Flight 3 ---
    def client_build_finish_flight(
        self,
        client_pk: bytes | None = None,
        client_sk: bytes | None = None,
        client_sig_rnd: bytes | None = None,
    ) -> tuple[int, dict[str, Any]]:
        if self.role != TLS13_ROLE_CLIENT or self.state != TLS13_ST_C_READY_FINISH:
            return TLS13_ERR_STATE, {}
        out: dict[str, Any] = {}
        if self.cert_requested != 0:
            if client_pk is None or client_sk is None or client_sig_rnd is None:
                return TLS13_ERR_INVALID_ARG, {}
            c_cert_msg = encode_certificate(client_pk)
            self.transcript_buf.extend(c_cert_msg)
            c_cert_rec = self.hs_tx_aead.protect(c_cert_msg, TLS13_CT_HANDSHAKE)
            assert c_cert_rec is not None
            cv_input = build_cv_input(False, self.transcript_hash())
            c_sig = Fips204MlDsa87.sign_pure(client_sk, cv_input, b"", client_sig_rnd)
            c_cv_msg = encode_certificate_verify(c_sig)
            self.transcript_buf.extend(c_cv_msg)
            c_cv_rec = self.hs_tx_aead.protect(c_cv_msg, TLS13_CT_HANDSHAKE)
            assert c_cv_rec is not None
            out["client_cert_msg"] = c_cert_msg
            out["client_cert_rec"] = c_cert_rec
            out["client_cv_msg"] = c_cv_msg
            out["client_cv_rec"] = c_cv_rec

        client_verify_data = Tls13HkdfSha384.compute_finished(self.client_hs_traffic_secret, self.transcript_hash())
        cf_msg = encode_finished(client_verify_data)
        self.transcript_buf.extend(cf_msg)
        cf_rec = self.hs_tx_aead.protect(cf_msg, TLS13_CT_HANDSHAKE)
        assert cf_rec is not None
        out["cf_msg"] = cf_msg
        out["cf_rec"] = cf_rec
        out["client_verify_data"] = client_verify_data

        self._zeroize_hs_keys()
        self.master_secret = b"\x00" * TLS13_SHA384_HASH_LEN
        self.sf_transcript_hash = b"\x00" * TLS13_SHA384_HASH_LEN
        self.pending_key_update_tx = 0
        self.state = TLS13_ST_CONNECTED
        return TLS13_OK, out

    # --- Server processes Client Flight 3 ---
    def server_process_encrypted_hs_record(self, aad: bytes, enc: bytes) -> int:
        if self.role != TLS13_ROLE_SERVER or self.hs_keys_active == 0:
            return TLS13_ERR_STATE
        if self.state not in (
            TLS13_ST_S_WAIT_CLIENT_CERT,
            TLS13_ST_S_WAIT_CLIENT_CV,
            TLS13_ST_S_WAIT_CLIENT_FIN,
        ):
            return TLS13_ERR_STATE
        if len(enc) < GCM_TAG_BYTES + 1:
            return self._fail(TLS13_ERR_BAD_RECORD_MAC, TLS13_ALERT_BAD_RECORD_MAC)
        if len(enc) > TLS13_MAX_HS_RECORD_LEN:
            return self._fail(TLS13_ERR_DECODE, TLS13_ALERT_RECORD_OVERFLOW)
        unp = self.hs_rx_aead.unprotect(aad, enc)
        if unp is None:
            return self._fail(TLS13_ERR_BAD_RECORD_MAC, TLS13_ALERT_BAD_RECORD_MAC)
        msg, ctype = unp
        if ctype == TLS13_CT_ALERT:
            rc_al, _al_lvl, al_desc = decode_alert(msg)
            if rc_al != TLS13_OK:
                return self._fail(TLS13_ERR_DECODE, TLS13_ALERT_DECODE_ERROR)
            return self._fail(TLS13_ERR_ALERT_RECEIVED, al_desc)
        if ctype != TLS13_CT_HANDSHAKE or len(msg) < TLS13_HS_HDR_LEN:
            return self._fail(TLS13_ERR_UNEXPECTED_MSG, TLS13_ALERT_UNEXPECTED_MESSAGE)
        msg_type = msg[0]

        if self.state == TLS13_ST_S_WAIT_CLIENT_CERT:
            if msg_type != TLS13_HS_CERTIFICATE:
                return self._fail(TLS13_ERR_UNEXPECTED_MSG, TLS13_ALERT_UNEXPECTED_MESSAGE)
            rc_cert, pk = decode_certificate(msg)
            if rc_cert != TLS13_OK:
                return self._fail(rc_cert, TLS13_ALERT_DECODE_ERROR)
            if self.peer_pk_pinned == 0 or not hmac.compare_digest(pk, self.expected_peer_pk):
                return self._fail(TLS13_ERR_PEER_PK_MISMATCH, TLS13_ALERT_DECRYPT_ERROR)
            self.peer_pk = pk
            self.peer_cert_received = 1
            self.transcript_buf.extend(msg)
            self.state = TLS13_ST_S_WAIT_CLIENT_CV
            return TLS13_OK

        if self.state == TLS13_ST_S_WAIT_CLIENT_CV:
            if msg_type != TLS13_HS_CERTIFICATE_VERIFY:
                return self._fail(TLS13_ERR_UNEXPECTED_MSG, TLS13_ALERT_UNEXPECTED_MESSAGE)
            rc_cv, sig = decode_certificate_verify(msg)
            if rc_cv != TLS13_OK:
                return self._fail(rc_cv, TLS13_ALERT_DECODE_ERROR)
            cv_input = build_cv_input(False, self.transcript_hash())
            if not Fips204MlDsa87.verify_pure(self.peer_pk, cv_input, b"", sig):
                return self._fail(TLS13_ERR_BAD_SIGNATURE, TLS13_ALERT_DECRYPT_ERROR)
            self.peer_cv_verified = 1
            self.transcript_buf.extend(msg)
            self.state = TLS13_ST_S_WAIT_CLIENT_FIN
            return TLS13_OK

        if self.state == TLS13_ST_S_WAIT_CLIENT_FIN:
            if msg_type != TLS13_HS_FINISHED:
                return self._fail(TLS13_ERR_UNEXPECTED_MSG, TLS13_ALERT_UNEXPECTED_MESSAGE)
            rc_fin, verify_data = decode_finished(msg)
            if rc_fin != TLS13_OK:
                return self._fail(rc_fin, TLS13_ALERT_DECODE_ERROR)
            expected = Tls13HkdfSha384.compute_finished(self.client_hs_traffic_secret, self.transcript_hash())
            if not hmac.compare_digest(verify_data, expected):
                return self._fail(TLS13_ERR_BAD_FINISHED, TLS13_ALERT_DECRYPT_ERROR)
            self.peer_fin_verified = 1
            self.transcript_buf.extend(msg)
            self._zeroize_hs_keys()
            self.master_secret = b"\x00" * TLS13_SHA384_HASH_LEN
            self.sf_transcript_hash = b"\x00" * TLS13_SHA384_HASH_LEN
            self.pending_key_update_tx = 0
            self.state = TLS13_ST_CONNECTED
            return TLS13_OK

        return TLS13_ERR_STATE

    # --- Post-Handshake Application Data, KeyUpdate, CloseNotify ---
    def app_send(self, payload: bytes) -> tuple[int, bytes, bytes]:
        if self.state != TLS13_ST_CONNECTED or self.app_keys_active == 0 or self.pending_key_update_tx != 0:
            return TLS13_ERR_STATE, b"", b""
        if len(payload) > TLS13_MAX_APP_PAYLOAD_LEN:
            return TLS13_ERR_INVALID_ARG, b"", b""
        if self.app_tx_aead.seq >= TLS13_MAX_APP_SEQ:
            return self._fail(TLS13_ERR_CRYPTO, TLS13_ALERT_ILLEGAL_PARAMETER), b"", b""
        res = self.app_tx_aead.protect(payload, TLS13_CT_APPLICATION_DATA)
        if res is None:
            return self._fail(TLS13_ERR_CRYPTO, TLS13_ALERT_ILLEGAL_PARAMETER), b"", b""
        return TLS13_OK, res[0], res[1]

    def _ratchet_tx(self) -> None:
        if self.role == TLS13_ROLE_CLIENT:
            self.client_app_traffic_secret = Tls13HkdfSha384.derive_next_traffic_secret(self.client_app_traffic_secret)
            k, iv = Tls13HkdfSha384.derive_traffic_keys(self.client_app_traffic_secret)
        else:
            self.server_app_traffic_secret = Tls13HkdfSha384.derive_next_traffic_secret(self.server_app_traffic_secret)
            k, iv = Tls13HkdfSha384.derive_traffic_keys(self.server_app_traffic_secret)
        self.app_tx_aead = Tls13AeadCtx(k, iv, 0)
        self.key_updates_tx += 1

    def _ratchet_rx(self) -> None:
        if self.role == TLS13_ROLE_CLIENT:
            self.server_app_traffic_secret = Tls13HkdfSha384.derive_next_traffic_secret(self.server_app_traffic_secret)
            k, iv = Tls13HkdfSha384.derive_traffic_keys(self.server_app_traffic_secret)
        else:
            self.client_app_traffic_secret = Tls13HkdfSha384.derive_next_traffic_secret(self.client_app_traffic_secret)
            k, iv = Tls13HkdfSha384.derive_traffic_keys(self.client_app_traffic_secret)
        self.app_rx_aead = Tls13AeadCtx(k, iv, 0)
        self.key_updates_rx += 1

    def send_key_update(self, request_update: int) -> tuple[int, bytes, bytes]:
        if self.state != TLS13_ST_CONNECTED or self.app_keys_active == 0:
            return TLS13_ERR_STATE, b"", b""
        if self.pending_key_update_tx != 0 and request_update != TLS13_KEY_UPDATE_NOT_REQUESTED:
            return TLS13_ERR_INVALID_ARG, b"", b""
        rc_enc, ku_msg = encode_key_update(request_update)
        if rc_enc != TLS13_OK:
            return rc_enc, b"", b""
        if self.key_updates_tx >= TLS13_MAX_KEY_UPDATES:
            return TLS13_ERR_KEY_UPDATE_LIMIT, b"", b""
        if self.app_tx_aead.seq >= TLS13_MAX_APP_SEQ:
            return self._fail(TLS13_ERR_CRYPTO, TLS13_ALERT_ILLEGAL_PARAMETER), b"", b""
        res = self.app_tx_aead.protect(ku_msg, TLS13_CT_HANDSHAKE)
        if res is None:
            return self._fail(TLS13_ERR_CRYPTO, TLS13_ALERT_ILLEGAL_PARAMETER), b"", b""
        self._ratchet_tx()
        self.pending_key_update_tx = 0
        return TLS13_OK, res[0], res[1]

    def send_close_notify(self) -> tuple[int, bytes, bytes]:
        if self.state != TLS13_ST_CONNECTED or self.app_keys_active == 0:
            return TLS13_ERR_STATE, b"", b""
        if self.app_tx_aead.seq >= TLS13_MAX_APP_SEQ:
            return self._fail(TLS13_ERR_CRYPTO, TLS13_ALERT_ILLEGAL_PARAMETER), b"", b""
        alert_msg = encode_alert(TLS13_ALERT_WARNING, TLS13_ALERT_CLOSE_NOTIFY)
        res = self.app_tx_aead.protect(alert_msg, TLS13_CT_ALERT)
        if res is None:
            return self._fail(TLS13_ERR_CRYPTO, TLS13_ALERT_ILLEGAL_PARAMETER), b"", b""
        self._zeroize_ephem()
        self._zeroize_hs_keys()
        self._zeroize_app_keys()
        self.state = TLS13_ST_CLOSED
        return TLS13_OK, res[0], res[1]

    def app_recv(self, aad: bytes, enc: bytes) -> tuple[int, int, bytes, int]:
        """Returns (rc, inner_content_type, payload, peer_ku_requested)."""
        if self.state != TLS13_ST_CONNECTED or self.app_keys_active == 0:
            return TLS13_ERR_STATE, 0, b"", 0
        if len(enc) < GCM_TAG_BYTES + 1:
            return self._fail(TLS13_ERR_BAD_RECORD_MAC, TLS13_ALERT_BAD_RECORD_MAC), 0, b"", 0
        if len(enc) > TLS13_MAX_APP_PAYLOAD_LEN + 1 + GCM_TAG_BYTES:
            return self._fail(TLS13_ERR_DECODE, TLS13_ALERT_RECORD_OVERFLOW), 0, b"", 0
        if self.app_rx_aead.seq >= TLS13_MAX_APP_SEQ:
            return self._fail(TLS13_ERR_CRYPTO, TLS13_ALERT_ILLEGAL_PARAMETER), 0, b"", 0
        unp = self.app_rx_aead.unprotect(aad, enc)
        if unp is None:
            return self._fail(TLS13_ERR_BAD_RECORD_MAC, TLS13_ALERT_BAD_RECORD_MAC), 0, b"", 0
        content, ctype = unp
        if ctype == TLS13_CT_APPLICATION_DATA:
            if len(content) > TLS13_MAX_APP_PAYLOAD_LEN:
                return self._fail(TLS13_ERR_DECODE, TLS13_ALERT_RECORD_OVERFLOW), 0, b"", 0
            return TLS13_OK, ctype, content, 0
        if ctype == TLS13_CT_HANDSHAKE:
            rc_ku, req = decode_key_update(content)
            if rc_ku != TLS13_OK:
                return self._fail(TLS13_ERR_DECODE, TLS13_ALERT_ILLEGAL_PARAMETER), ctype, b"", 0
            if self.key_updates_rx >= TLS13_MAX_KEY_UPDATES:
                return self._fail(TLS13_ERR_KEY_UPDATE_LIMIT, TLS13_ALERT_ILLEGAL_PARAMETER), ctype, b"", 0
            self._ratchet_rx()
            if req == TLS13_KEY_UPDATE_REQUESTED:
                self.pending_key_update_tx = 1
            return TLS13_OK, ctype, b"", req
        if ctype == TLS13_CT_ALERT:
            rc_a, lvl, desc = decode_alert(content)
            if rc_a != TLS13_OK:
                return self._fail(TLS13_ERR_DECODE, TLS13_ALERT_DECODE_ERROR), ctype, b"", 0
            if lvl == TLS13_ALERT_WARNING and desc == TLS13_ALERT_CLOSE_NOTIFY:
                self.last_alert = desc
                self._zeroize_ephem()
                self._zeroize_hs_keys()
                self._zeroize_app_keys()
                self.state = TLS13_ST_CLOSED
                return TLS13_OK, ctype, content, 0
            return self._fail(TLS13_ERR_ALERT_RECEIVED, desc), ctype, content, 0
        return self._fail(TLS13_ERR_UNEXPECTED_MSG, TLS13_ALERT_UNEXPECTED_MESSAGE), ctype, b"", 0


# ---------------------------------------------------------------------------
# Handshake Helper for Vector Evaluation
# ---------------------------------------------------------------------------


def run_deterministic_handshake(
    params: dict[str, Any],
    *,
    require_client_auth: bool = False,
) -> tuple[Tls13Cnsa2Conn, Tls13Cnsa2Conn, dict[str, Any]]:
    server_pk, server_sk = Fips204MlDsa87.keygen_internal(bytes.fromhex(params["server_mldsa_xi"]))
    client_pk = b""
    client_sk = b""
    if require_client_auth:
        client_pk, client_sk = Fips204MlDsa87.keygen_internal(bytes.fromhex(params["client_mldsa_xi"]))

    client = Tls13Cnsa2Conn(TLS13_ROLE_CLIENT)
    assert client.pin_peer_pk(server_pk) == TLS13_OK
    server = Tls13Cnsa2Conn(TLS13_ROLE_SERVER, require_client_auth=1 if require_client_auth else 0)
    if require_client_auth:
        assert server.pin_peer_pk(client_pk) == TLS13_OK

    rc_ch, ch_msg = client.client_build_hello(
        bytes.fromhex(params["client_random"]),
        bytes.fromhex(params["client_ec_sk"]),
        bytes.fromhex(params["mlkem_d"]),
        bytes.fromhex(params["mlkem_z"]),
    )
    if rc_ch != TLS13_OK:
        raise RuntimeError(f"client_build_hello failed: {rc_ch}")

    rc_s2, s_flight = server.server_process_client_hello_and_build_flight(
        ch_msg,
        bytes.fromhex(params["server_random"]),
        bytes.fromhex(params["server_ec_sk"]),
        bytes.fromhex(params["mlkem_m"]),
        server_pk,
        server_sk,
        bytes.fromhex(params["server_sig_rnd"]),
    )
    if rc_s2 != TLS13_OK:
        raise RuntimeError(f"server flight failed: {rc_s2}")

    if client.client_process_server_hello(s_flight["sh_msg"]) != TLS13_OK:
        raise RuntimeError("client_process_server_hello failed")
    if client.client_process_encrypted_hs_record(*s_flight["ee_rec"]) != TLS13_OK:
        raise RuntimeError("client EE failed")
    if require_client_auth:
        if client.client_process_encrypted_hs_record(*s_flight["cr_rec"]) != TLS13_OK:
            raise RuntimeError("client CR failed")
    if client.client_process_encrypted_hs_record(*s_flight["cert_rec"]) != TLS13_OK:
        raise RuntimeError("client Cert failed")
    if client.client_process_encrypted_hs_record(*s_flight["cv_rec"]) != TLS13_OK:
        raise RuntimeError("client CV failed")
    if client.client_process_encrypted_hs_record(*s_flight["sf_rec"]) != TLS13_OK:
        raise RuntimeError("client SF failed")

    # Capture pre-CONNECTED master_secret and sf_transcript_hash before scrubbing
    if client.master_secret != server.master_secret or client.sf_transcript_hash != server.sf_transcript_hash:
        raise RuntimeError("client/server pre-CONNECTED master_secret or sf_transcript_hash divergence")
    captured_master_secret = client.master_secret
    captured_sf_hash = client.sf_transcript_hash

    rc_c3, c_flight = client.client_build_finish_flight(
        client_pk=client_pk if require_client_auth else None,
        client_sk=client_sk if require_client_auth else None,
        client_sig_rnd=bytes.fromhex(params["client_sig_rnd"]) if require_client_auth else None,
    )
    if rc_c3 != TLS13_OK:
        raise RuntimeError(f"client finish flight failed: {rc_c3}")

    if require_client_auth:
        if server.server_process_encrypted_hs_record(*c_flight["client_cert_rec"]) != TLS13_OK:
            raise RuntimeError("server client Cert failed")
        if server.server_process_encrypted_hs_record(*c_flight["client_cv_rec"]) != TLS13_OK:
            raise RuntimeError("server client CV failed")
    if server.server_process_encrypted_hs_record(*c_flight["cf_rec"]) != TLS13_OK:
        raise RuntimeError("server client Fin failed")

    zero48 = b"\x00" * TLS13_SHA384_HASH_LEN
    if (
        client.master_secret != zero48
        or client.sf_transcript_hash != zero48
        or server.master_secret != zero48
        or server.sf_transcript_hash != zero48
    ):
        raise RuntimeError("master_secret or sf_transcript_hash not scrubbed upon CONNECTED")

    trace = {
        "ch_msg": ch_msg,
        "server_flight": s_flight,
        "client_flight": c_flight,
        "server_pk": server_pk,
        "client_pk": client_pk,
        "master_secret": captured_master_secret,
        "sf_transcript_hash": captured_sf_hash,
    }
    return client, server, trace


# ---------------------------------------------------------------------------
# Curated Manifest Vector Evaluators (6 Protocol Groups, 31 Vectors)
# ---------------------------------------------------------------------------


def _eval_wire_codecs(vecs: list[dict[str, Any]]) -> int:
    passed = 0
    for v in vecs:
        kind = v["kind"]
        if kind == "client_hello":
            cr = bytes.fromhex(v["client_random"])
            kg = SecP384r1MlKem1024Hybrid.client_keygen(
                bytes.fromhex(v["client_ec_sk"]),
                bytes.fromhex(v["mlkem_d"]),
                bytes.fromhex(v["mlkem_z"]),
            )
            if kg is None:
                raise RuntimeError(f"{v['id']}: hybrid client keygen failed")
            share, _ = kg
            msg = encode_client_hello(cr, share)
            if len(msg) != TLS13_CH_MSG_LEN or sha256_bytes(msg) != v["msg_sha256"]:
                raise RuntimeError(f"{v['id']}: ClientHello SHA-256 mismatch")
            if msg[:80].hex() != v["msg_prefix_80_hex"]:
                raise RuntimeError(f"{v['id']}: ClientHello prefix mismatch")
            rc, dec_cr, dec_share = decode_client_hello(msg)
            if rc != TLS13_OK or dec_cr != cr or dec_share != share:
                raise RuntimeError(f"{v['id']}: ClientHello decode round-trip failed")
        elif kind == "server_hello":
            sr = bytes.fromhex(v["server_random"])
            kg = SecP384r1MlKem1024Hybrid.client_keygen(
                bytes.fromhex(v["client_ec_sk"]),
                bytes.fromhex(v["mlkem_d"]),
                bytes.fromhex(v["mlkem_z"]),
            )
            assert kg is not None
            enc = SecP384r1MlKem1024Hybrid.server_encaps(
                bytes.fromhex(v["server_ec_sk"]), bytes.fromhex(v["mlkem_m"]), kg[0]
            )
            assert enc is not None
            share = enc[0]
            msg = encode_server_hello(sr, share)
            if len(msg) != TLS13_SH_MSG_LEN or sha256_bytes(msg) != v["msg_sha256"]:
                raise RuntimeError(f"{v['id']}: ServerHello SHA-256 mismatch")
            if msg[:58].hex() != v["msg_prefix_58_hex"]:
                raise RuntimeError(f"{v['id']}: ServerHello prefix mismatch")
            rc, dec_sr, dec_share = decode_server_hello(msg)
            if rc != TLS13_OK or dec_sr != sr or dec_share != share:
                raise RuntimeError(f"{v['id']}: ServerHello decode round-trip failed")
        elif kind == "small_messages":
            ee = encode_encrypted_extensions()
            cr = encode_certificate_request()
            fin_vd = bytes.fromhex(v["finished_verify_data"])
            fin = encode_finished(fin_vd)
            rc0, ku0 = encode_key_update(TLS13_KEY_UPDATE_NOT_REQUESTED)
            rc1, ku1 = encode_key_update(TLS13_KEY_UPDATE_REQUESTED)
            alert_cn = encode_alert(TLS13_ALERT_WARNING, TLS13_ALERT_CLOSE_NOTIFY)
            if (
                ee.hex() != v["ee_hex"]
                or cr.hex() != v["cr_hex"]
                or fin.hex() != v["finished_hex"]
                or rc0 != TLS13_OK
                or ku0.hex() != v["ku0_hex"]
                or rc1 != TLS13_OK
                or ku1.hex() != v["ku1_hex"]
                or alert_cn.hex() != v["alert_close_notify_hex"]
            ):
                raise RuntimeError(f"{v['id']}: small wire message hex mismatch")
            if (
                decode_encrypted_extensions(ee) != TLS13_OK
                or decode_certificate_request(cr) != TLS13_OK
                or decode_finished(fin) != (TLS13_OK, fin_vd)
                or decode_key_update(ku0) != (TLS13_OK, 0)
                or decode_key_update(ku1) != (TLS13_OK, 1)
                or decode_alert(alert_cn) != (TLS13_OK, TLS13_ALERT_WARNING, TLS13_ALERT_CLOSE_NOTIFY)
            ):
                raise RuntimeError(f"{v['id']}: small wire message decode failed")
        elif kind == "certificate_rpk":
            pk, _ = Fips204MlDsa87.keygen_internal(bytes.fromhex(v["mldsa_xi"]))
            msg = encode_certificate(pk)
            if (
                len(msg) != TLS13_CERT_MSG_LEN
                or sha256_bytes(pk) != v["pk_sha256"]
                or sha256_bytes(msg) != v["msg_sha256"]
                or msg[:11].hex() != v["msg_hdr_11_hex"]
            ):
                raise RuntimeError(f"{v['id']}: Certificate RPK mismatch")
            rc, dec_pk = decode_certificate(msg)
            if rc != TLS13_OK or dec_pk != pk:
                raise RuntimeError(f"{v['id']}: Certificate decode failed")
        elif kind == "certificate_verify":
            pk, sk = Fips204MlDsa87.keygen_internal(bytes.fromhex(v["mldsa_xi"]))
            cv_in = build_cv_input(True, bytes.fromhex(v["transcript_hash"]))
            sig = Fips204MlDsa87.sign_pure(sk, cv_in, b"", bytes.fromhex(v["sig_rnd"]))
            msg = encode_certificate_verify(sig)
            if (
                len(msg) != TLS13_CV_MSG_LEN
                or sha256_bytes(sig) != v["sig_sha256"]
                or sha256_bytes(msg) != v["msg_sha256"]
                or msg[:8].hex() != v["msg_hdr_8_hex"]
            ):
                raise RuntimeError(f"{v['id']}: CertificateVerify mismatch")
            rc, dec_sig = decode_certificate_verify(msg)
            if rc != TLS13_OK or dec_sig != sig or not Fips204MlDsa87.verify_pure(pk, cv_in, b"", dec_sig):
                raise RuntimeError(f"{v['id']}: CertificateVerify decode/verify failed")
        elif kind == "cv_inputs":
            th = bytes.fromhex(v["transcript_hash"])
            srv = build_cv_input(True, th)
            cli = build_cv_input(False, th)
            if srv.hex() != v["server_cv_input_hex"] or cli.hex() != v["client_cv_input_hex"]:
                raise RuntimeError(f"{v['id']}: CV signing input hex mismatch")
            if srv == cli or srv[73:79] != b"server" or cli[73:79] != b"client":
                raise RuntimeError(f"{v['id']}: CV server/client context separation failed")
        else:
            raise RuntimeError(f"Unknown wire_codecs kind: {kind}")
        passed += 1
    return passed


def _eval_downgrade_and_validation(vecs: list[dict[str, Any]]) -> int:
    passed = 0
    zero_share = b"\x04" + (b"\x00" * (HYBRID_CLIENT_SHARE_BYTES - 1))
    valid_rand = bytes(range(32))
    base_ch = encode_client_hello(valid_rand, zero_share)
    base_sh = encode_server_hello(valid_rand, zero_share)

    for v in vecs:
        kind = v["kind"]
        exp_rc = int(v["expected_rc"])
        if kind == "downgrade_tls12":
            sr = bytes.fromhex(v["server_random"])
            rc, _, _ = decode_server_hello(encode_server_hello(sr, zero_share))
            if rc != exp_rc:
                raise RuntimeError(f"{v['id']}: expected {exp_rc}, got {rc}")
        elif kind == "downgrade_tls11":
            sr = bytes.fromhex(v["server_random"])
            rc, _, _ = decode_server_hello(encode_server_hello(sr, zero_share))
            if rc != exp_rc:
                raise RuntimeError(f"{v['id']}: expected {exp_rc}, got {rc}")
        elif kind == "hrr_magic_random":
            sr = bytes.fromhex(v["server_random"])
            rc, _, _ = decode_server_hello(encode_server_hello(sr, zero_share))
            if rc != exp_rc:
                raise RuntimeError(f"{v['id']}: expected {exp_rc}, got {rc}")
        elif kind == "wrong_cipher_suite":
            bad_cs = int(v["bad_cipher_suite"])
            ch_mut = bytearray(base_ch)
            ch_mut[4 + 37 : 4 + 39] = struct.pack(">H", bad_cs)
            sh_mut = bytearray(base_sh)
            sh_mut[4 + 35 : 4 + 37] = struct.pack(">H", bad_cs)
            if decode_client_hello(bytes(ch_mut))[0] != exp_rc or decode_server_hello(bytes(sh_mut))[0] != exp_rc:
                raise RuntimeError(f"{v['id']}: wrong cipher suite not rejected with {exp_rc}")
        elif kind == "wrong_named_group":
            bad_grp = int(v["bad_group"])
            ch_mut1 = bytearray(base_ch)
            ch_mut1[4 + 56 : 4 + 58] = struct.pack(">H", bad_grp)
            ch_mut2 = bytearray(base_ch)
            ch_mut2[4 + 72 : 4 + 74] = struct.pack(">H", bad_grp)
            sh_mut = bytearray(base_sh)
            sh_mut[4 + 50 : 4 + 52] = struct.pack(">H", bad_grp)
            if (
                decode_client_hello(bytes(ch_mut1))[0] != exp_rc
                or decode_client_hello(bytes(ch_mut2))[0] != exp_rc
                or decode_server_hello(bytes(sh_mut))[0] != exp_rc
            ):
                raise RuntimeError(f"{v['id']}: wrong named group not rejected with {exp_rc}")
        elif kind == "wrong_sig_alg":
            bad_alg = int(v["bad_sig_alg"])
            ch_mut = bytearray(base_ch)
            ch_mut[4 + 64 : 4 + 66] = struct.pack(">H", bad_alg)
            cr_mut = bytearray(encode_certificate_request())
            cr_mut[4 + 9 : 4 + 11] = struct.pack(">H", bad_alg)
            cv_mut = bytearray(encode_certificate_verify(b"\x00" * MLDSA_SIG_BYTES))
            cv_mut[4 : 4 + 2] = struct.pack(">H", bad_alg)
            if (
                decode_client_hello(bytes(ch_mut))[0] != exp_rc
                or decode_certificate_request(bytes(cr_mut)) != exp_rc
                or decode_certificate_verify(bytes(cv_mut))[0] != exp_rc
            ):
                raise RuntimeError(f"{v['id']}: wrong sig_alg not rejected with {exp_rc}")
        elif kind == "wrong_tls_version":
            bad_ver = int(v["bad_version"])
            ch_mut = bytearray(base_ch)
            ch_mut[4 + 48 : 4 + 50] = struct.pack(">H", bad_ver)
            sh_mut = bytearray(base_sh)
            sh_mut[4 + 44 : 4 + 46] = struct.pack(">H", bad_ver)
            if decode_client_hello(bytes(ch_mut))[0] != exp_rc or decode_server_hello(bytes(sh_mut))[0] != exp_rc:
                raise RuntimeError(f"{v['id']}: wrong TLS version not rejected with {exp_rc}")
        else:
            raise RuntimeError(f"Unknown downgrade_and_validation kind: {kind}")
        passed += 1
    return passed


def _eval_finished_and_key_update(vecs: list[dict[str, Any]]) -> int:
    passed = 0
    for v in vecs:
        kind = v["kind"]
        if kind == "acvp_tls13_kdf_and_finished":
            psk = bytes.fromhex(v["psk"])
            dhe = bytes.fromhex(v["dhe"])
            ch_sh = bytes.fromhex(v["ch_sh_hash"])
            sf = bytes.fromhex(v["sf_hash"])
            hs = Tls13HkdfSha384.derive_handshake_keys(psk, dhe, ch_sh)
            app = Tls13HkdfSha384.derive_app_keys(hs["handshake_secret"], sf)
            if (
                hs["client_hs_traffic_secret"].hex() != v["client_hs_traffic_secret"]
                or hs["server_hs_traffic_secret"].hex() != v["server_hs_traffic_secret"]
                or app["client_app_traffic_secret_0"].hex() != v["client_app_traffic_secret_0"]
                or app["server_app_traffic_secret_0"].hex() != v["server_app_traffic_secret_0"]
            ):
                raise RuntimeError(f"{v['id']}: ACVP SHA-384 KDF mismatch")
            s_fk = Tls13HkdfSha384.derive_finished_key(hs["server_hs_traffic_secret"])
            s_vd = Tls13HkdfSha384.compute_finished(hs["server_hs_traffic_secret"], ch_sh)
            c_fk = Tls13HkdfSha384.derive_finished_key(hs["client_hs_traffic_secret"])
            c_vd = Tls13HkdfSha384.compute_finished(hs["client_hs_traffic_secret"], sf)
            if (
                s_fk.hex() != v["server_finished_key"]
                or s_vd.hex() != v["server_verify_data_on_ch_sh"]
                or c_fk.hex() != v["client_finished_key"]
                or c_vd.hex() != v["client_verify_data_on_sf"]
            ):
                raise RuntimeError(f"{v['id']}: Finished key/verify_data mismatch")
        elif kind == "traffic_upd_ratchet":
            sec = bytes.fromhex(v["initial_secret"])
            for step in v["steps"]:
                sec = Tls13HkdfSha384.derive_next_traffic_secret(sec)
                k, iv = Tls13HkdfSha384.derive_traffic_keys(sec)
                if sec.hex() != step["secret"] or k.hex() != step["key"] or iv.hex() != step["iv"]:
                    raise RuntimeError(f"{v['id']}: traffic upd mismatch at gen={step['gen']}")
        elif kind == "bad_key_update_request":
            for bad_val in v["bad_values"]:
                msg = _hs_hdr(TLS13_HS_KEY_UPDATE, 1) + bytes([int(bad_val)])
                rc, _ = decode_key_update(msg)
                if rc != int(v["expected_rc"]):
                    raise RuntimeError(f"{v['id']}: bad request_update={bad_val} not rejected")
                rc_enc, _ = encode_key_update(int(bad_val))
                if rc_enc != TLS13_ERR_INVALID_ARG:
                    raise RuntimeError(f"{v['id']}: encode_key_update accepted {bad_val}")
        elif kind == "key_update_cap":
            conn = Tls13Cnsa2Conn(TLS13_ROLE_CLIENT)
            conn.state = TLS13_ST_CONNECTED
            conn.app_keys_active = 1
            conn.client_app_traffic_secret = bytes.fromhex(v["initial_secret"])
            k0, iv0 = Tls13HkdfSha384.derive_traffic_keys(conn.client_app_traffic_secret)
            conn.app_tx_aead = Tls13AeadCtx(k0, iv0, 0)
            for idx in range(TLS13_MAX_KEY_UPDATES):
                rc, _, _ = conn.send_key_update(TLS13_KEY_UPDATE_NOT_REQUESTED)
                if rc != TLS13_OK or conn.key_updates_tx != idx + 1 or conn.app_tx_aead.seq != 0:
                    raise RuntimeError(f"{v['id']}: key update #{idx + 1} failed")
            final_sec = conn.client_app_traffic_secret
            if final_sec.hex() != v["gen16_secret"]:
                raise RuntimeError(f"{v['id']}: gen16 secret mismatch")
            rc17, _, _ = conn.send_key_update(TLS13_KEY_UPDATE_NOT_REQUESTED)
            if rc17 != int(v["expected_17th_rc"]) or conn.client_app_traffic_secret != final_sec:
                raise RuntimeError(f"{v['id']}: 17th key update was not rejected with {v['expected_17th_rc']}")
        else:
            raise RuntimeError(f"Unknown finished_and_key_update kind: {kind}")
        passed += 1
    return passed


def _eval_server_auth_handshake(vecs: list[dict[str, Any]]) -> int:
    passed = 0
    cached_pair: tuple[Tls13Cnsa2Conn, Tls13Cnsa2Conn, dict[str, Any]] | None = None
    for v in vecs:
        kind = v["kind"]
        if kind == "full_1rtt_server_auth":
            client, server, trace = run_deterministic_handshake(v["inputs"], require_client_auth=False)
            cached_pair = (client, server, trace)
            if (
                client.state != TLS13_ST_CONNECTED
                or server.state != TLS13_ST_CONNECTED
                or client.ephem_active != 0
                or client.hs_keys_active != 0
                or server.hs_keys_active != 0
                or client.app_keys_active != 1
                or server.app_keys_active != 1
                or client.peer_cert_received != 1
                or client.peer_cv_verified != 1
                or client.peer_fin_verified != 1
                or server.peer_fin_verified != 1
            ):
                raise RuntimeError(f"{v['id']}: final handshake state/flags mismatch")
            exp = v["expected"]
            sf = trace["server_flight"]
            cf = trace["client_flight"]
            checks = {
                "ch_sha256": sha256_bytes(trace["ch_msg"]),
                "sh_sha256": sha256_bytes(sf["sh_msg"]),
                "ee_rec_sha256": sha256_bytes(sf["ee_rec"][0] + sf["ee_rec"][1]),
                "cert_rec_sha256": sha256_bytes(sf["cert_rec"][0] + sf["cert_rec"][1]),
                "cv_rec_sha256": sha256_bytes(sf["cv_rec"][0] + sf["cv_rec"][1]),
                "sf_rec_sha256": sha256_bytes(sf["sf_rec"][0] + sf["sf_rec"][1]),
                "cf_rec_sha256": sha256_bytes(cf["cf_rec"][0] + cf["cf_rec"][1]),
                "ch_sh_hash": sf["ch_sh_hash"].hex(),
                "sf_transcript_hash": trace["sf_transcript_hash"].hex(),
                "server_verify_data": sf["server_verify_data"].hex(),
                "client_verify_data": cf["client_verify_data"].hex(),
                "master_secret": trace["master_secret"].hex(),
                "client_app_key": client.app_tx_aead.key.hex(),
                "client_app_iv": client.app_tx_aead.iv.hex(),
                "server_app_key": server.app_tx_aead.key.hex(),
                "server_app_iv": server.app_tx_aead.iv.hex(),
            }
            for k, got in checks.items():
                if got != exp[k]:
                    raise RuntimeError(f"{v['id']}: mismatch on {k}: got {got}, expected {exp[k]}")
            if client.app_tx_aead.key != server.app_rx_aead.key:
                raise RuntimeError(f"{v['id']}: client/server app key divergence")
        elif kind == "bidirectional_app_data":
            assert cached_pair is not None
            client = cached_pair[0].clone()
            server = cached_pair[1].clone()
            for step in v["exchanges"]:
                pt = bytes.fromhex(step["plaintext_hex"])
                sender = client if step["dir"] == "c2s" else server
                receiver = server if step["dir"] == "c2s" else client
                rc_tx, aad, enc = sender.app_send(pt)
                if rc_tx != TLS13_OK or aad.hex() != step["aad_hex"] or enc.hex() != step["enc_hex"]:
                    raise RuntimeError(f"{v['id']}/{step['name']}: app_send mismatch")
                rc_rx, ctype, got_pt, _ = receiver.app_recv(aad, enc)
                if rc_rx != TLS13_OK or ctype != TLS13_CT_APPLICATION_DATA or got_pt != pt:
                    raise RuntimeError(f"{v['id']}/{step['name']}: app_recv mismatch")
                if sender.app_tx_aead.seq != int(step["expected_seq"]) or receiver.app_rx_aead.seq != int(
                    step["expected_seq"]
                ):
                    raise RuntimeError(f"{v['id']}/{step['name']}: seq progression mismatch")
        elif kind == "key_update_and_post_app":
            assert cached_pair is not None
            client = cached_pair[0].clone()
            server = cached_pair[1].clone()
            # Pre-update message
            pt0 = bytes.fromhex(v["pre_update_c2s_pt_hex"])
            rc0, aad0, enc0 = client.app_send(pt0)
            if rc0 != TLS13_OK or server.app_recv(aad0, enc0)[2] != pt0:
                raise RuntimeError(f"{v['id']}: pre-update exchange failed")
            # Client initiates KeyUpdate(request_update=1)
            rc_ku1, aad_ku1, enc_ku1 = client.send_key_update(TLS13_KEY_UPDATE_REQUESTED)
            if (
                rc_ku1 != TLS13_OK
                or aad_ku1.hex() != v["c2s_ku_aad_hex"]
                or enc_ku1.hex() != v["c2s_ku_enc_hex"]
                or client.app_tx_aead.seq != 0
                or client.key_updates_tx != 1
            ):
                raise RuntimeError(f"{v['id']}: client send_key_update mismatch")
            rc_rx1, ct1, _, req1 = server.app_recv(aad_ku1, enc_ku1)
            if (
                rc_rx1 != TLS13_OK
                or ct1 != TLS13_CT_HANDSHAKE
                or req1 != TLS13_KEY_UPDATE_REQUESTED
                or server.app_rx_aead.seq != 0
                or server.key_updates_rx != 1
            ):
                raise RuntimeError(f"{v['id']}: server recv key_update mismatch")
            # Server replies KeyUpdate(request_update=0)
            rc_ku2, aad_ku2, enc_ku2 = server.send_key_update(TLS13_KEY_UPDATE_NOT_REQUESTED)
            if rc_ku2 != TLS13_OK or aad_ku2.hex() != v["s2c_ku_aad_hex"] or enc_ku2.hex() != v["s2c_ku_enc_hex"]:
                raise RuntimeError(f"{v['id']}: server send_key_update mismatch")
            rc_rx2, ct2, _, req2 = client.app_recv(aad_ku2, enc_ku2)
            if rc_rx2 != TLS13_OK or ct2 != TLS13_CT_HANDSHAKE or req2 != TLS13_KEY_UPDATE_NOT_REQUESTED:
                raise RuntimeError(f"{v['id']}: client recv key_update mismatch")
            # Post-update bidirectional app data under gen-1 keys (seq 0 -> 1)
            pt_c = bytes.fromhex(v["post_c2s_pt_hex"])
            rc_pc, aad_pc, enc_pc = client.app_send(pt_c)
            if rc_pc != TLS13_OK or enc_pc.hex() != v["post_c2s_enc_hex"]:
                raise RuntimeError(f"{v['id']}: post-update c2s mismatch")
            if server.app_recv(aad_pc, enc_pc) != (TLS13_OK, TLS13_CT_APPLICATION_DATA, pt_c, 0):
                raise RuntimeError(f"{v['id']}: post-update c2s recv mismatch")
            pt_s = bytes.fromhex(v["post_s2c_pt_hex"])
            rc_ps, aad_ps, enc_ps = server.app_send(pt_s)
            if rc_ps != TLS13_OK or enc_ps.hex() != v["post_s2c_enc_hex"]:
                raise RuntimeError(f"{v['id']}: post-update s2c mismatch")
            if client.app_recv(aad_ps, enc_ps) != (TLS13_OK, TLS13_CT_APPLICATION_DATA, pt_s, 0):
                raise RuntimeError(f"{v['id']}: post-update s2c recv mismatch")
        elif kind == "close_notify_shutdown":
            assert cached_pair is not None
            client = cached_pair[0].clone()
            server = cached_pair[1].clone()
            rc_cn, aad_cn, enc_cn = client.send_close_notify()
            if (
                rc_cn != TLS13_OK
                or aad_cn.hex() != v["close_notify_aad_hex"]
                or enc_cn.hex() != v["close_notify_enc_hex"]
                or client.state != TLS13_ST_CLOSED
                or client.app_keys_active != 0
            ):
                raise RuntimeError(f"{v['id']}: client send_close_notify mismatch")
            rc_rx, ct_rx, payload_rx, _ = server.app_recv(aad_cn, enc_cn)
            if (
                rc_rx != TLS13_OK
                or ct_rx != TLS13_CT_ALERT
                or payload_rx != b"\x01\x00"
                or server.state != TLS13_ST_CLOSED
                or server.app_keys_active != 0
                or server.last_alert != TLS13_ALERT_CLOSE_NOTIFY
            ):
                raise RuntimeError(f"{v['id']}: server close_notify recv mismatch")
            if client.app_send(b"after-close")[0] != TLS13_ERR_STATE:
                raise RuntimeError(f"{v['id']}: closed client allowed app_send")
            if server.app_send(b"after-close")[0] != TLS13_ERR_STATE:
                raise RuntimeError(f"{v['id']}: closed server allowed app_send")
        else:
            raise RuntimeError(f"Unknown server_auth_handshake kind: {kind}")
        passed += 1
    return passed


def _eval_mtls_handshake(vecs: list[dict[str, Any]]) -> int:
    passed = 0
    for v in vecs:
        kind = v["kind"]
        if kind == "full_1rtt_mtls":
            client, server, trace = run_deterministic_handshake(v["inputs"], require_client_auth=True)
            if (
                client.state != TLS13_ST_CONNECTED
                or server.state != TLS13_ST_CONNECTED
                or client.cert_requested != 1
                or server.cert_requested != 1
                or server.peer_cert_received != 1
                or server.peer_cv_verified != 1
                or server.peer_fin_verified != 1
            ):
                raise RuntimeError(f"{v['id']}: mTLS final state/flags mismatch")
            exp = v["expected"]
            sf = trace["server_flight"]
            cf = trace["client_flight"]
            checks = {
                "cr_rec_sha256": sha256_bytes(sf["cr_rec"][0] + sf["cr_rec"][1]),
                "client_cert_rec_sha256": sha256_bytes(cf["client_cert_rec"][0] + cf["client_cert_rec"][1]),
                "client_cv_rec_sha256": sha256_bytes(cf["client_cv_rec"][0] + cf["client_cv_rec"][1]),
                "cf_rec_sha256": sha256_bytes(cf["cf_rec"][0] + cf["cf_rec"][1]),
                "sf_transcript_hash": trace["sf_transcript_hash"].hex(),
                "server_verify_data": sf["server_verify_data"].hex(),
                "client_verify_data": cf["client_verify_data"].hex(),
                "master_secret": trace["master_secret"].hex(),
            }
            for k, got in checks.items():
                if got != exp[k]:
                    raise RuntimeError(f"{v['id']}: mismatch on {k}: got {got}, expected {exp[k]}")
            pt = bytes.fromhex(v["app_pt_hex"])
            rc_tx, aad, enc = client.app_send(pt)
            if rc_tx != TLS13_OK or enc.hex() != exp["app_enc_hex"]:
                raise RuntimeError(f"{v['id']}: mTLS app_send mismatch")
            if server.app_recv(aad, enc) != (TLS13_OK, TLS13_CT_APPLICATION_DATA, pt, 0):
                raise RuntimeError(f"{v['id']}: mTLS app_recv mismatch")
        elif kind == "cv_context_disjointness":
            pk, sk = Fips204MlDsa87.keygen_internal(bytes.fromhex(v["mldsa_xi"]))
            th = bytes.fromhex(v["transcript_hash"])
            rnd = bytes.fromhex(v["sig_rnd"])
            srv_in = build_cv_input(True, th)
            cli_in = build_cv_input(False, th)
            sig_srv = Fips204MlDsa87.sign_pure(sk, srv_in, b"", rnd)
            sig_cli = Fips204MlDsa87.sign_pure(sk, cli_in, b"", rnd)
            if (
                not Fips204MlDsa87.verify_pure(pk, srv_in, b"", sig_srv)
                or not Fips204MlDsa87.verify_pure(pk, cli_in, b"", sig_cli)
                or Fips204MlDsa87.verify_pure(pk, cli_in, b"", sig_srv)
                or Fips204MlDsa87.verify_pure(pk, srv_in, b"", sig_cli)
            ):
                raise RuntimeError(f"{v['id']}: CV server/client context cross-verification failure")
            if sha256_bytes(sig_srv) != v["sig_srv_sha256"] or sha256_bytes(sig_cli) != v["sig_cli_sha256"]:
                raise RuntimeError(f"{v['id']}: CV disjointness sig SHA-256 mismatch")
        elif kind == "pinned_client_pk_mismatch":
            inp = v["inputs"]
            srv_pk, srv_sk = Fips204MlDsa87.keygen_internal(bytes.fromhex(inp["server_mldsa_xi"]))
            exp_cli_pk, _ = Fips204MlDsa87.keygen_internal(bytes.fromhex(inp["expected_client_mldsa_xi"]))
            wrong_cli_pk, wrong_cli_sk = Fips204MlDsa87.keygen_internal(bytes.fromhex(inp["wrong_client_mldsa_xi"]))
            client = Tls13Cnsa2Conn(TLS13_ROLE_CLIENT)
            assert client.pin_peer_pk(srv_pk) == TLS13_OK
            server = Tls13Cnsa2Conn(TLS13_ROLE_SERVER, require_client_auth=1)
            assert server.pin_peer_pk(exp_cli_pk) == TLS13_OK
            _, ch_msg = client.client_build_hello(
                bytes.fromhex(inp["client_random"]),
                bytes.fromhex(inp["client_ec_sk"]),
                bytes.fromhex(inp["mlkem_d"]),
                bytes.fromhex(inp["mlkem_z"]),
            )
            _, sf = server.server_process_client_hello_and_build_flight(
                ch_msg,
                bytes.fromhex(inp["server_random"]),
                bytes.fromhex(inp["server_ec_sk"]),
                bytes.fromhex(inp["mlkem_m"]),
                srv_pk,
                srv_sk,
                bytes.fromhex(inp["server_sig_rnd"]),
            )
            assert client.client_process_server_hello(sf["sh_msg"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["ee_rec"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["cr_rec"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["cert_rec"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["cv_rec"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["sf_rec"]) == TLS13_OK
            _, cf = client.client_build_finish_flight(
                client_pk=wrong_cli_pk,
                client_sk=wrong_cli_sk,
                client_sig_rnd=bytes.fromhex(inp["client_sig_rnd"]),
            )
            rc = server.server_process_encrypted_hs_record(*cf["client_cert_rec"])
            if rc != int(v["expected_rc"]) or server.state != TLS13_ST_ERROR:
                raise RuntimeError(f"{v['id']}: expected {v['expected_rc']}, got {rc}")
        else:
            raise RuntimeError(f"Unknown mtls_handshake kind: {kind}")
        passed += 1
    return passed


def _eval_state_machine_attacks(vecs: list[dict[str, Any]]) -> int:
    passed = 0
    for v in vecs:
        kind = v["kind"]
        inp = v["inputs"]
        exp_rc = int(v["expected_rc"])
        if kind == "client_skip_cv_finished_early":
            srv_pk, srv_sk = Fips204MlDsa87.keygen_internal(bytes.fromhex(inp["server_mldsa_xi"]))
            client = Tls13Cnsa2Conn(TLS13_ROLE_CLIENT)
            assert client.pin_peer_pk(srv_pk) == TLS13_OK
            server = Tls13Cnsa2Conn(TLS13_ROLE_SERVER, require_client_auth=0)
            _, ch_msg = client.client_build_hello(
                bytes.fromhex(inp["client_random"]),
                bytes.fromhex(inp["client_ec_sk"]),
                bytes.fromhex(inp["mlkem_d"]),
                bytes.fromhex(inp["mlkem_z"]),
            )
            _, sf = server.server_process_client_hello_and_build_flight(
                ch_msg,
                bytes.fromhex(inp["server_random"]),
                bytes.fromhex(inp["server_ec_sk"]),
                bytes.fromhex(inp["mlkem_m"]),
                srv_pk,
                srv_sk,
                bytes.fromhex(inp["server_sig_rnd"]),
            )
            assert client.client_process_server_hello(sf["sh_msg"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["ee_rec"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["cert_rec"]) == TLS13_OK
            assert client.state == TLS13_ST_C_WAIT_CV
            # Encrypt a valid Finished record at the current server hs_tx seq (seq=2) to bypass MAC check
            rogue_tx = Tls13AeadCtx(client.hs_rx_aead.key, client.hs_rx_aead.iv, client.hs_rx_aead.seq)
            rogue_fin = encode_finished(b"\xaa" * 48)
            rec = rogue_tx.protect(rogue_fin, TLS13_CT_HANDSHAKE)
            assert rec is not None
            rc = client.client_process_encrypted_hs_record(*rec)
            if rc != exp_rc or client.state != TLS13_ST_ERROR or client.app_keys_active != 0:
                raise RuntimeError(f"{v['id']}: skip-CV attack not rejected with {exp_rc} (got {rc})")
        elif kind == "client_finished_before_cert":
            srv_pk, srv_sk = Fips204MlDsa87.keygen_internal(bytes.fromhex(inp["server_mldsa_xi"]))
            client = Tls13Cnsa2Conn(TLS13_ROLE_CLIENT)
            assert client.pin_peer_pk(srv_pk) == TLS13_OK
            server = Tls13Cnsa2Conn(TLS13_ROLE_SERVER, require_client_auth=0)
            _, ch_msg = client.client_build_hello(
                bytes.fromhex(inp["client_random"]),
                bytes.fromhex(inp["client_ec_sk"]),
                bytes.fromhex(inp["mlkem_d"]),
                bytes.fromhex(inp["mlkem_z"]),
            )
            _, sf = server.server_process_client_hello_and_build_flight(
                ch_msg,
                bytes.fromhex(inp["server_random"]),
                bytes.fromhex(inp["server_ec_sk"]),
                bytes.fromhex(inp["mlkem_m"]),
                srv_pk,
                srv_sk,
                bytes.fromhex(inp["server_sig_rnd"]),
            )
            assert client.client_process_server_hello(sf["sh_msg"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["ee_rec"]) == TLS13_OK
            assert client.state == TLS13_ST_C_WAIT_CR_OR_CERT
            rogue_tx = Tls13AeadCtx(client.hs_rx_aead.key, client.hs_rx_aead.iv, client.hs_rx_aead.seq)
            rec = rogue_tx.protect(encode_finished(b"\xbb" * 48), TLS13_CT_HANDSHAKE)
            assert rec is not None
            rc = client.client_process_encrypted_hs_record(*rec)
            if rc != exp_rc or client.state != TLS13_ST_ERROR:
                raise RuntimeError(f"{v['id']}: Finished-before-Cert not rejected with {exp_rc} (got {rc})")
        elif kind == "forged_server_cv_sig":
            srv_pk, srv_sk = Fips204MlDsa87.keygen_internal(bytes.fromhex(inp["server_mldsa_xi"]))
            client = Tls13Cnsa2Conn(TLS13_ROLE_CLIENT)
            assert client.pin_peer_pk(srv_pk) == TLS13_OK
            server = Tls13Cnsa2Conn(TLS13_ROLE_SERVER, require_client_auth=0)
            _, ch_msg = client.client_build_hello(
                bytes.fromhex(inp["client_random"]),
                bytes.fromhex(inp["client_ec_sk"]),
                bytes.fromhex(inp["mlkem_d"]),
                bytes.fromhex(inp["mlkem_z"]),
            )
            _, sf = server.server_process_client_hello_and_build_flight(
                ch_msg,
                bytes.fromhex(inp["server_random"]),
                bytes.fromhex(inp["server_ec_sk"]),
                bytes.fromhex(inp["mlkem_m"]),
                srv_pk,
                srv_sk,
                bytes.fromhex(inp["server_sig_rnd"]),
            )
            assert client.client_process_server_hello(sf["sh_msg"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["ee_rec"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["cert_rec"]) == TLS13_OK
            bad_cv = bytearray(sf["cv_msg"])
            bad_cv[8] ^= 0x01
            rogue_tx = Tls13AeadCtx(client.hs_rx_aead.key, client.hs_rx_aead.iv, client.hs_rx_aead.seq)
            rec = rogue_tx.protect(bytes(bad_cv), TLS13_CT_HANDSHAKE)
            assert rec is not None
            rc = client.client_process_encrypted_hs_record(*rec)
            if rc != exp_rc or client.state != TLS13_ST_ERROR or client.peer_cv_verified != 0:
                raise RuntimeError(f"{v['id']}: forged CV not rejected with {exp_rc} (got {rc})")
        elif kind == "forged_server_finished_mac":
            srv_pk, srv_sk = Fips204MlDsa87.keygen_internal(bytes.fromhex(inp["server_mldsa_xi"]))
            client = Tls13Cnsa2Conn(TLS13_ROLE_CLIENT)
            assert client.pin_peer_pk(srv_pk) == TLS13_OK
            server = Tls13Cnsa2Conn(TLS13_ROLE_SERVER, require_client_auth=0)
            _, ch_msg = client.client_build_hello(
                bytes.fromhex(inp["client_random"]),
                bytes.fromhex(inp["client_ec_sk"]),
                bytes.fromhex(inp["mlkem_d"]),
                bytes.fromhex(inp["mlkem_z"]),
            )
            _, sf = server.server_process_client_hello_and_build_flight(
                ch_msg,
                bytes.fromhex(inp["server_random"]),
                bytes.fromhex(inp["server_ec_sk"]),
                bytes.fromhex(inp["mlkem_m"]),
                srv_pk,
                srv_sk,
                bytes.fromhex(inp["server_sig_rnd"]),
            )
            assert client.client_process_server_hello(sf["sh_msg"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["ee_rec"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["cert_rec"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["cv_rec"]) == TLS13_OK
            bad_sf = bytearray(sf["sf_msg"])
            bad_sf[4] ^= 0x01
            rogue_tx = Tls13AeadCtx(client.hs_rx_aead.key, client.hs_rx_aead.iv, client.hs_rx_aead.seq)
            rec = rogue_tx.protect(bytes(bad_sf), TLS13_CT_HANDSHAKE)
            assert rec is not None
            rc = client.client_process_encrypted_hs_record(*rec)
            if rc != exp_rc or client.state != TLS13_ST_ERROR or client.app_keys_active != 0:
                raise RuntimeError(f"{v['id']}: forged Finished not rejected with {exp_rc} (got {rc})")
        elif kind == "app_io_before_connected":
            dummy_aad = b"\x17\x03\x03\x00\x12"
            dummy_enc = b"\x00" * 18
            for role, st in (
                (TLS13_ROLE_CLIENT, TLS13_ST_INIT),
                (TLS13_ROLE_CLIENT, TLS13_ST_C_WAIT_SH),
                (TLS13_ROLE_CLIENT, TLS13_ST_C_WAIT_FIN),
                (TLS13_ROLE_SERVER, TLS13_ST_S_WAIT_CLIENT_FIN),
            ):
                c = Tls13Cnsa2Conn(role)
                c.state = st
                if c.app_send(b"early")[0] != exp_rc or c.app_recv(dummy_aad, dummy_enc)[0] != exp_rc:
                    raise RuntimeError(f"{v['id']}: app I/O allowed in state {st}")
        elif kind == "mtls_skip_client_cv_and_forged_app_tag":
            # (a) mTLS server in S_WAIT_CLIENT_CV receives client Finished without client CV
            srv_pk, srv_sk = Fips204MlDsa87.keygen_internal(bytes.fromhex(inp["server_mldsa_xi"]))
            cli_pk, cli_sk = Fips204MlDsa87.keygen_internal(bytes.fromhex(inp["client_mldsa_xi"]))
            client = Tls13Cnsa2Conn(TLS13_ROLE_CLIENT)
            assert client.pin_peer_pk(srv_pk) == TLS13_OK
            server = Tls13Cnsa2Conn(TLS13_ROLE_SERVER, require_client_auth=1)
            assert server.pin_peer_pk(cli_pk) == TLS13_OK
            _, ch_msg = client.client_build_hello(
                bytes.fromhex(inp["client_random"]),
                bytes.fromhex(inp["client_ec_sk"]),
                bytes.fromhex(inp["mlkem_d"]),
                bytes.fromhex(inp["mlkem_z"]),
            )
            _, sf = server.server_process_client_hello_and_build_flight(
                ch_msg,
                bytes.fromhex(inp["server_random"]),
                bytes.fromhex(inp["server_ec_sk"]),
                bytes.fromhex(inp["mlkem_m"]),
                srv_pk,
                srv_sk,
                bytes.fromhex(inp["server_sig_rnd"]),
            )
            assert client.client_process_server_hello(sf["sh_msg"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["ee_rec"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["cr_rec"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["cert_rec"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["cv_rec"]) == TLS13_OK
            assert client.client_process_encrypted_hs_record(*sf["sf_rec"]) == TLS13_OK
            _, cf = client.client_build_finish_flight(
                client_pk=cli_pk,
                client_sk=cli_sk,
                client_sig_rnd=bytes.fromhex(inp["client_sig_rnd"]),
            )
            srv_skip = server.clone()
            assert srv_skip.server_process_encrypted_hs_record(*cf["client_cert_rec"]) == TLS13_OK
            assert srv_skip.state == TLS13_ST_S_WAIT_CLIENT_CV
            rogue_cli = Tls13AeadCtx(srv_skip.hs_rx_aead.key, srv_skip.hs_rx_aead.iv, srv_skip.hs_rx_aead.seq)
            rec_fin = rogue_cli.protect(encode_finished(b"\xcc" * 48), TLS13_CT_HANDSHAKE)
            assert rec_fin is not None
            rc_skip = srv_skip.server_process_encrypted_hs_record(*rec_fin)
            if rc_skip != exp_rc or srv_skip.state != TLS13_ST_ERROR:
                raise RuntimeError(f"{v['id']}: mTLS skip-client-CV not rejected with {exp_rc} (got {rc_skip})")
            # (b) Forged application record GCM tag on connected session
            assert server.server_process_encrypted_hs_record(*cf["client_cert_rec"]) == TLS13_OK
            assert server.server_process_encrypted_hs_record(*cf["client_cv_rec"]) == TLS13_OK
            assert server.server_process_encrypted_hs_record(*cf["cf_rec"]) == TLS13_OK
            rc_tx, aad, enc = client.app_send(b"classified-telemetry")
            assert rc_tx == TLS13_OK
            bad_enc = bytearray(enc)
            bad_enc[-1] ^= 0x01
            seq_before = server.app_rx_aead.seq
            rc_tag, _, pt_out, _ = server.app_recv(aad, bytes(bad_enc))
            if (
                rc_tag != int(v["expected_tag_rc"])
                or pt_out != b""
                or server.app_rx_aead.seq != seq_before
                or server.state != TLS13_ST_ERROR
            ):
                raise RuntimeError(f"{v['id']}: forged app tag not rejected (got {rc_tag})")
        else:
            raise RuntimeError(f"Unknown state_machine_attacks kind: {kind}")
        passed += 1
    return passed


# ---------------------------------------------------------------------------
# Manifest Provenance & Linked Sibling Pins Verification
# ---------------------------------------------------------------------------


def verify_manifest_and_vectors(case_dir: pathlib.Path) -> dict[str, Any]:
    repo_root = case_dir.parent
    manifest_path = case_dir / "reference" / "RFC8446_CNSA2_MANIFEST.json"
    if not manifest_path.is_file():
        raise RuntimeError(f"Missing {manifest_path}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    # 1. Verify linked sibling manifests
    sib_manifests: dict[str, Any] = manifest.get("linked_sibling_manifests", {})
    if len(sib_manifests) < 6:
        raise RuntimeError(f"Expected >= 6 linked sibling manifests, got {len(sib_manifests)}")
    for rel, meta in sib_manifests.items():
        target = repo_root / rel
        if not target.is_file():
            raise RuntimeError(f"Missing linked sibling manifest: {rel}")
        if sha256_file(target) != meta["sha256"] or target.stat().st_size != meta["bytes"]:
            raise RuntimeError(f"Sibling manifest pin mismatch for {rel}")

    # 2. Verify all 69 linked read-only C & Rocq sibling files across 6 case studies
    linked: dict[str, Any] = manifest.get("linked_sibling_files", {})
    if len(linked) != EXPECTED_LINKED_SIBLING_FILES or manifest.get("linked_sibling_files_count") != len(linked):
        raise RuntimeError(f"Expected {EXPECTED_LINKED_SIBLING_FILES} linked sibling files, got {len(linked)}")
    for rel, meta in linked.items():
        target = repo_root / rel
        if not target.is_file():
            raise RuntimeError(f"Missing linked sibling file on disk: {rel}")
        actual_sha = sha256_file(target)
        actual_bytes = target.stat().st_size
        if actual_sha != meta["sha256"]:
            raise RuntimeError(f"Linked sibling SHA-256 mismatch for {rel}: {actual_sha} != {meta['sha256']}")
        if actual_bytes != meta["bytes"]:
            raise RuntimeError(f"Linked sibling byte-size mismatch for {rel}: {actual_bytes} != {meta['bytes']}")

    # 3. Cross-check upstream ACVP TLS 1.3 SHA-384 vectors verbatim against Case Study #6 manifest
    cs6_manifest = json.loads(
        (repo_root / "secp384r1-mlkem1024-case-study" / "reference" / "PROVENANCE_MANIFEST.json").read_text(
            encoding="utf-8"
        )
    )
    cs6_acvp = {v["id"]: v for v in cs6_manifest["golden_vectors"]["acvp_tls13_rfc8446_sha384"]}
    for vec in manifest["vectors"]["finished_and_key_update"]:
        if vec.get("kind") == "acvp_tls13_kdf_and_finished":
            ref = cs6_acvp.get(vec["upstream_vector_id"])
            if ref is None:
                raise RuntimeError(f"Missing upstream ACVP reference {vec['upstream_vector_id']} in Case Study #6")
            for fld in (
                "psk",
                "dhe",
                "ch_sh_hash",
                "sf_hash",
                "client_hs_traffic_secret",
                "server_hs_traffic_secret",
                "client_app_traffic_secret_0",
                "server_app_traffic_secret_0",
            ):
                if vec[fld] != ref[fld]:
                    raise RuntimeError(f"Upstream ACVP vector {vec['id']} field {fld} diverges from Case Study #6")

    # 4. Evaluate all 31 curated vectors across all 6 groups
    vectors = manifest["vectors"]
    evaluators = (
        ("wire_codecs", _eval_wire_codecs),
        ("downgrade_and_validation", _eval_downgrade_and_validation),
        ("finished_and_key_update", _eval_finished_and_key_update),
        ("server_auth_handshake", _eval_server_auth_handshake),
        ("mtls_handshake", _eval_mtls_handshake),
        ("state_machine_attacks", _eval_state_machine_attacks),
    )
    per_group: dict[str, int] = {}
    total_passed = 0
    for grp, fn in evaluators:
        items = vectors.get(grp, [])
        exp_cnt = EXPECTED_VECTOR_COUNTS[grp]
        if len(items) != exp_cnt:
            raise RuntimeError(f"Vector group {grp}: expected {exp_cnt} vectors, got {len(items)}")
        cnt = fn(items)
        per_group[grp] = cnt
        total_passed += cnt
    if total_passed != EXPECTED_TOTAL_VECTORS:
        raise RuntimeError(f"Expected {EXPECTED_TOTAL_VECTORS} passed vectors, got {total_passed}")

    return {
        "manifest_sha256": sha256_file(manifest_path),
        "sibling_manifests_verified": len(sib_manifests),
        "linked_sibling_files_verified": len(linked),
        "vector_counts": per_group,
        "vectors_passed": total_passed,
    }


# ---------------------------------------------------------------------------
# 4-Way Constant, Header, and Hygiene Synchronization
# ---------------------------------------------------------------------------


def _strip_c_comments(text: str) -> str:
    no_block = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", "", no_block)


def _parse_c_define_int(text: str, macro: str) -> int:
    m = re.search(
        rf"^\s*#define\s+{re.escape(macro)}\s+\(?(-?(?:0x[0-9a-fA-F]+|\d+))(?:ULL|UL|U)?\)?(?=\s|$)",
        text,
        re.MULTILINE,
    )
    if not m:
        raise RuntimeError(f"Could not locate C macro #define {macro}")
    return int(m.group(1), 0)


def _parse_c_byte_init_macro(text: str, macro: str) -> bytes:
    m = re.search(rf"#define\s+{re.escape(macro)}\b(.*?)(?=\n\s*(?:#define|#endif|typedef|$))", text, re.DOTALL)
    if not m:
        raise RuntimeError(f"Could not locate byte initializer macro {macro}")
    body = m.group(1).replace("\\\n", " ")
    vals = [int(tok, 0) for tok in re.findall(r"0x[0-9a-fA-F]+", body)]
    return bytes(vals)


def verify_types_header_sync(case_dir: pathlib.Path) -> dict[str, Any]:
    hdr_path = case_dir / "c" / "tls13_cnsa2_types.h"
    if not hdr_path.is_file():
        raise RuntimeError(f"Missing {hdr_path}")
    raw = hdr_path.read_bytes()
    if b"\r\n" in raw:
        raise RuntimeError("CRLF line endings found in c/tls13_cnsa2_types.h")
    text = raw.decode("utf-8")
    code_only = _strip_c_comments(text)

    for inc in ('"tls13_hkdf_sha384_spec.h"', '"tls13_record_aead_spec.h"', '"mldsa87_sign_spec.h"'):
        if inc not in code_only:
            raise RuntimeError(f"c/tls13_cnsa2_types.h must include {inc}")

    for macro, exp in LOCKED_C_MACROS.items():
        got = _parse_c_define_int(code_only, macro)
        if got != exp:
            raise RuntimeError(f"c/tls13_cnsa2_types.h {macro}: got {got}, expected {exp}")

    for macro, exp_bytes in LOCKED_BYTE_INIT_MACROS.items():
        got_bytes = _parse_c_byte_init_macro(code_only, macro)
        if got_bytes != exp_bytes:
            raise RuntimeError(f"c/tls13_cnsa2_types.h {macro}: got {got_bytes.hex()}, expected {exp_bytes.hex()}")

    if not re.search(r"typedef\s+uint8_t\s+tls13_state_t\s*;", code_only):
        raise RuntimeError("c/tls13_cnsa2_types.h missing typedef uint8_t tls13_state_t;")

    conn_m = re.search(r"typedef\s+struct\s*\{(.*?)\}\s*tls13_conn_t\s*;", code_only, re.DOTALL)
    if not conn_m:
        raise RuntimeError("c/tls13_cnsa2_types.h missing typedef struct { ... } tls13_conn_t;")
    conn_body = conn_m.group(1)
    for fld in REQUIRED_CONN_FIELDS:
        if not re.search(rf"\b{re.escape(fld)}\b", conn_body):
            raise RuntimeError(f"tls13_conn_t missing required field {fld}")
    if "*" in conn_body:
        raise RuntimeError("Pointer field detected inside tls13_conn_t (must be pointer-free)")

    if "__uint128_t" in code_only or "__attribute__" in code_only:
        raise RuntimeError("Forbidden non-ISO C99 construct in c/tls13_cnsa2_types.h")
    for blk in re.findall(r"typedef\s+struct\s*\{(.*?)\}", code_only, re.DOTALL):
        if re.search(r"\b(?:uint|int)\d+_t\s+\w+\s*:\s*\d+\s*;", blk):
            raise RuntimeError("Bitfield detected in c/tls13_cnsa2_types.h")

    # Verify zero macro redefinitions against all 6 sibling header directories
    repo_root = case_dir.parent
    own_macros = set(re.findall(r"^\s*#define\s+([A-Za-z_]\w*)", code_only, re.MULTILINE))
    own_macros.discard("TLS13_CNSA2_TYPES_H")
    sibling_hdr_dirs = (
        "p384-case-study/c",
        "sha3-kdf-case-study/c",
        "mlkem1024-case-study/c",
        "secp384r1-mlkem1024-case-study/c",
        "aes256-gcm-case-study/c",
        "mldsa87-case-study/c",
    )
    for rel_dir in sibling_hdr_dirs:
        for sib_h in sorted((repo_root / rel_dir).glob("*.h")):
            sib_code = _strip_c_comments(sib_h.read_text(encoding="utf-8"))
            sib_macros = set(re.findall(r"^\s*#define\s+([A-Za-z_]\w*)", sib_code, re.MULTILINE))
            overlap = own_macros & sib_macros
            if overlap:
                raise RuntimeError(f"Macro collision between tls13_cnsa2_types.h and {sib_h.name}: {sorted(overlap)}")

    return {
        "macros_verified": len(LOCKED_C_MACROS),
        "byte_init_macros_verified": len(LOCKED_BYTE_INIT_MACROS),
        "conn_fields_verified": len(REQUIRED_CONN_FIELDS),
        "macro_collisions": 0,
    }


def _parse_rocq_const(text: str, name: str) -> int | None:
    m = re.search(rf"Definition\s+{re.escape(name)}\s*(?::\s*Z\s*)?:=\s*\(?(-?(?:0x[0-9a-fA-F]+|\d+))\)?%Z?\.", text)
    if not m:
        m = re.search(rf"Definition\s+{re.escape(name)}\s*(?::\s*Z\s*)?:=\s*\(?(-?(?:0x[0-9a-fA-F]+|\d+))\)?\.", text)
    return int(m.group(1), 0) if m else None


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


def audit_four_way_sync(case_dir: pathlib.Path) -> dict[str, Any]:
    """Audit Phase 2 C99, closed ACSL (*_spec.h & *.[ch]), and Rocq 9.2 (*.v) sync and hygiene."""
    c_dir = case_dir / "c"
    rocq_dir = case_dir / "rocq"
    spec_headers = sorted(c_dir.glob("*_spec.h"))
    c_sources = sorted(c_dir.glob("*.c"))
    all_c_files = sorted(c_dir.glob("*.[ch]"))
    v_files = sorted(rocq_dir.glob("*.v"))

    if not spec_headers:
        raise RuntimeError("No ACSL *_spec.h files found in c/")
    if not c_sources:
        raise RuntimeError("No C implementation *.c files found in c/")
    if not v_files:
        raise RuntimeError("No Rocq *.v files found in rocq/")

    for cache_ext in ("*.lia.cache", "*.nia.cache", "*.nra.cache"):
        found = list(case_dir.rglob(cache_ext))
        if found:
            raise RuntimeError(f"Solver cache file found: {found[0]}")

    for cf in all_c_files:
        txt = cf.read_text(encoding="utf-8")
        acsl_blocks = re.findall(r"/\*@(.*?)\*/", txt, flags=re.DOTALL)
        for blk in acsl_blocks:
            blk_no_comments = re.sub(r"//[^\n]*", "", blk)
            if re.search(r"\b(?:axiom|axiomatic)\b", blk_no_comments):
                raise RuntimeError(f"Forbidden ACSL axiom/axiomatic block in {cf.name}")
        for line_annot in re.findall(r"^\s*//@([^\n]*)", txt, flags=re.MULTILINE):
            if re.search(r"\b(?:axiom|axiomatic)\b", line_annot):
                raise RuntimeError(f"Forbidden ACSL axiom/axiomatic annotation in {cf.name}")
        code_only = _strip_c_comments(txt)
        if "__uint128_t" in code_only or "__int128" in code_only:
            raise RuntimeError(f"Forbidden 128-bit extension in {cf.name}")
        if cf.suffix == ".c" and re.search(r"\b(?:malloc|calloc|realloc|free)\s*\(", code_only):
            raise RuntimeError(f"Forbidden dynamic allocation in {cf.name}")

    always_forbidden_rocq = re.compile(
        r"\b(Admitted|admit|Give_up|Unsafe|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures)\b"
        r"|Type\s+in\s+Type|Declare\s+ML\s+Module"
    )
    sec_stmt_rocq = re.compile(r"\b(Section|End|Variable|Variables|Hypothesis|Hypotheses)\b")

    rocq_blob = ""
    for vf in v_files:
        txt = vf.read_text(encoding="utf-8")
        stripped = _strip_rocq_comments(txt)
        rocq_blob += "\n" + stripped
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
            else:
                if sec_depth <= 0:
                    raise RuntimeError(f"Top-level axiom-like '{word}' outside Section in {vf.name}")
        if sec_depth != 0:
            raise RuntimeError(f"Unclosed Section in {vf.name}")

    matched_rocq = 0
    for cname, exp in LOCKED_ROCQ_CONSTANTS.items():
        val = _parse_rocq_const(rocq_blob, cname)
        if val is None:
            val = _parse_rocq_const(rocq_blob, cname.lower())
        if val is None:
            raise RuntimeError(f"Missing Rocq constant definition for {cname}")
        if val != exp:
            raise RuntimeError(f"Rocq constant mismatch for {cname}: got {val}, expected {exp}")
        matched_rocq += 1

    return {
        "acsl_spec_headers_checked": len(spec_headers),
        "c_files_scanned_for_axioms": len(all_c_files),
        "c_sources_checked": len(c_sources),
        "rocq_files_checked": len(v_files),
        "rocq_constants_matched": matched_rocq,
        "zero_axioms_verified": True,
        "zero_admitted_verified": True,
    }


def collect_pin_files(case_dir: pathlib.Path) -> dict[str, dict[str, Any]]:
    entries: dict[str, dict[str, Any]] = {}
    patterns = [
        "reference/RFC8446_CNSA2_MANIFEST.json",
        "c/*.h",
        "c/*.c",
        "rocq/dune-project",
        "rocq/dune",
        "rocq/*.v",
        "rocq/verify.sh",
        "wp_scripts/**/*",
        "scripts/*.sh",
        "scripts/*.py",
        "tests/test_tls13_cnsa2_case_study.py",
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
    pinned_keys = set(files.keys())
    expected_keys = set(expected_files.keys())
    if pinned_keys != expected_keys:
        missing_in_sums = sorted(expected_keys - pinned_keys)
        extra_in_sums = sorted(pinned_keys - expected_keys)
        raise RuntimeError(
            f"SHA256SUMS keyset mismatch: missing_in_sums={missing_in_sums[:10]}, extra_in_sums={extra_in_sums[:10]}"
        )
    mismatches: list[str] = []
    for rel, meta in files.items():
        p = case_dir / rel
        if not p.is_file():
            mismatches.append(f"missing:{rel}")
            continue
        if p.stat().st_size != meta.get("bytes"):
            mismatches.append(f"bytes_mismatch:{rel}")
        if sha256_file(p) != meta["sha256"]:
            mismatches.append(f"sha_mismatch:{rel}")
    if mismatches:
        raise RuntimeError(f"SHA256SUMS verification failed: {mismatches[:10]}")
    return {"verified_files": len(files), "status": "passed"}


def verify_primitives_selftest() -> dict[str, Any]:
    # 1. SHA-384("") golden check
    if TLS13_EMPTY_SHA384.hex() != (
        "38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da274edebfe76f65fbd51ad2f14898b95b"
    ):
        raise RuntimeError("SHA-384 empty digest mismatch")
    # 2. RFC 8446 Section 4.1.3 SHA-256("HelloRetryRequest") magic random check
    if hashlib.sha256(b"HelloRetryRequest").digest() != TLS13_HRR_RANDOM:
        raise RuntimeError("HRR magic random mismatch")
    # 3. NIST SP 800-38D AES-256-GCM TC13 check
    ct, tag = gcm_seal(b"\x00" * 32, b"\x00" * 12, b"", b"")
    if ct != b"" or tag.hex() != "530f8afbc74536b9a963b4f1c4cb738b":
        raise RuntimeError(f"AES-256-GCM TC13 mismatch: {tag.hex()}")
    return {
        "sha384_empty": "ok",
        "hrr_magic_sha256": "ok",
        "aes256_gcm_tc13": "ok",
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="4-way TLS 1.3 CNSA 2.0 sync auditor and independent pure-Python evaluator."
    )
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Output JSON report path")
    parser.add_argument("--write-sums", action="store_true", help="Write reports/SHA256SUMS.json")
    parser.add_argument("--verify-sums", action="store_true", help="Verify reports/SHA256SUMS.json")
    parser.add_argument(
        "--eval-only",
        action="store_true",
        help="Run primitive checks, types header sync, sibling pins, and curated vector evaluation without Phase 2 C/ACSL/Rocq sync",
    )
    args = parser.parse_args(argv)

    case_dir = pathlib.Path(__file__).resolve().parent.parent
    prim_info = verify_primitives_selftest()
    types_info = verify_types_header_sync(case_dir)
    manifest_info = verify_manifest_and_vectors(case_dir)

    sync_info: dict[str, Any] | None = None
    if not args.eval_only:
        sync_info = audit_four_way_sync(case_dir)

    sums_info: dict[str, Any] | None = None
    if args.verify_sums:
        sums_info = verify_sha256sums(case_dir)

    report = {
        "status": "passed",
        "eval_only": args.eval_only,
        "primitives_selftest": prim_info,
        "types_header_sync": types_info,
        "manifest_evaluation": manifest_info,
        "four_way_sync": sync_info,
        "sha256sums_verified": sums_info,
    }
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

    if args.write_sums:
        sums_path = write_sha256sums(case_dir)
        print(f"[spec-sync] Wrote {sums_path.name}.")

    mode_str = "eval-only" if args.eval_only else "4-way-sync"
    print(
        f"[spec-sync] PASSED ({mode_str}): "
        f"sibling_pins={manifest_info['linked_sibling_files_verified']}/{EXPECTED_LINKED_SIBLING_FILES}, "
        f"macros={types_info['macros_verified']}, "
        f"vectors={manifest_info['vectors_passed']}/{EXPECTED_TOTAL_VECTORS}."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
