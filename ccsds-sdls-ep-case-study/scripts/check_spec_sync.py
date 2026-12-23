#!/usr/bin/env python3
"""Independent 4-way specification-sync auditor and pure-Python evaluator for
CCSDS 355.0-B-2 Space Data Link Security (SDLS), CCSDS 355.1-B-1 Extended
Procedures (SDLS-EP), AES-256-GCM (SP 800-38D), and CCSDS 131/132/133
RS(255,223) Dual-Basis + PRNG + ASM CADU links.

Audits:
  1. Offline provenance manifest (reference/CCSDS_355_CRYPTOLIB_MANIFEST.json):
     - Pinned nasa/CryptoLib commit SHA, SHA-256 + byte sizes of upstream
       reference files, and byte-exact cross-checks against upstream OTAR and
       Key-Verification test fixtures.
     - SHA-256 + byte-size pins for all 40 linked read-only sibling files in
       aes256-gcm-case-study/{c,rocq} and ccsds-rs255-case-study/{c,rocq}.
  2. Zero-dependency pure-Python evaluator (stdlib only):
     - FIPS 197 AES-256 + NIST SP 800-38D AES-256-GCM
     - CCSDS 131.0-B-5 GF(2^8) mod 0x187, Dual-Basis RS(255,223), Section 10
       PRNG, CRC-16-CCITT, ASM CADU TX/RX
     - CCSDS 133.0-B-2 SPP, CCSDS 132.0-B-3 TM, CCSDS 232.0-B-4 TC framing
     - CCSDS 355.0-B-2 TC/TM ApplySecurity & ProcessSecurity + anti-replay
     - CCSDS 355.1-B-1 SDLS-EP (OTAR, Key Mgmt, SA Mgmt, Monitoring & Control)
     - Direct evaluation of all 37 curated manifest vectors (6 protocol groups).
  3. 4-way synchronization across Manifest/Python, C99 (c/sdls_ep_types.h &
     c/*.c), ACSL (c/*_spec.h), and Rocq 9.2 (rocq/*.v) (Phase 2 C/ACSL/Rocq
     checks skipped when --eval-only is passed).
  4. Computation and verification of reports/SHA256SUMS.json.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import pathlib
import re
import struct
from typing import Any

# ---------------------------------------------------------------------------
# Locked Protocol, Framing, Crypto, and Table Constants
# ---------------------------------------------------------------------------

EXPECTED_CRYPTOLIB_COMMIT = "32a1f536267adff22cf107b346f2b8a87c6bd06c"
EXPECTED_LINKED_SIBLING_FILES = 40
EXPECTED_VECTOR_COUNTS: dict[str, int] = {
    "tc_apply_process": 7,
    "tm_apply_process": 7,
    "cve_regressions": 6,
    "sdls_ep_key_mgmt": 8,
    "sdls_ep_sa_mc": 5,
    "e2e_protected_link": 4,
}
EXPECTED_TOTAL_VECTORS = sum(EXPECTED_VECTOR_COUNTS.values())

# Bounded table capacities & buffer sizes
SDLS_MAX_SAS = 16
SDLS_MAX_KEYS = 32
SDLS_MASTER_KEY_COUNT = 4
SDLS_MAX_LOG_ENTRIES = 16
SDLS_OTAR_MAX_KEYS = 4
SDLS_KEYV_MAX_KEYS = 4
SDLS_ARSNW_MAX = 255

SDLS_TC_HDR_BYTES = 5
SDLS_TC_MAX_FRAME_BYTES = 1024
SDLS_TM_HDR_BYTES = 6
SDLS_TM_FRAME_BYTES = 223
SDLS_TM_FECF_BYTES = 2
SDLS_TM_SEC_HDR_MAX_BYTES = 64
SDLS_SPI_BYTES = 2
SDLS_GCM_IV_BYTES = 12
SDLS_IV_PREFIX_BYTES = 8
SDLS_GCM_TAG_BYTES = 16
SDLS_ARSN_BYTES = 4
SDLS_SEC_HDR_BYTES = 6
SDLS_TC_AAD_BYTES = 11
SDLS_EP_HDR_BYTES = 4
SDLS_EP_MAX_PDU_BYTES = 256
SDLS_OTAR_KEY_BLOCK_BYTES = 34
SDLS_KEYV_CHALLENGE_BYTES = 16
SDLS_KEYV_REPLY_BLK_BYTES = 46

# Primary Header AAD Bitmasks
SDLS_TC_ABM = (0xFF, 0xFF, 0xFF, 0xFF, 0xFF)
SDLS_TM_ABM = (0xFF, 0xFE, 0x00, 0xFF, 0xFF, 0xFF)

# Reserved KeyVerification 8-byte IV prefix (fffe000000000000)
SDLS_KEYV_IV_PREFIX = (0xFF, 0xFE, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00)
SDLS_KEYV_IV_PREFIX_BYTES = bytes(SDLS_KEYV_IV_PREFIX)

# Channel Directions
SDLS_DIR_TC = 0
SDLS_DIR_TM = 2

# Service Types
SDLS_SVC_CLEAR = 0
SDLS_SVC_AUTH = 1
SDLS_SVC_ENC = 2
SDLS_SVC_AEAD = 3

# SA Lifecycle States
SA_NONE = 0
SA_UNKEYED = 1
SA_KEYED = 2
SA_OPERATIONAL = 3
SA_EXPIRED = 4

# Key Lifecycle States
KEY_PREACTIVE = 0
KEY_ACTIVE = 1
KEY_DEACTIVATED = 2
KEY_DESTROYED = 3
KEY_CORRUPTED = 4
KEY_EMPTY = 5

# Key Types
KEY_TYPE_MASTER = 0
KEY_TYPE_SESSION = 1

# EP-PDU Header Flags
SDLS_PDU_TYPE_CMD = 0
SDLS_PDU_TYPE_REPLY = 1
SDLS_PDU_USER_CCSDS = 0
SDLS_PDU_USER_CUSTOM = 1

# Service Groups
SG_KEY_MGMT = 0x00
SG_SA_MGMT = 0x01
SG_SEC_MON_CTRL = 0x03

# Procedure IDs -- Key Management
PID_OTAR = 0x01
PID_KEY_ACTIVATION = 0x02
PID_KEY_DEACTIVATION = 0x03
PID_KEY_VERIFICATION = 0x04
PID_KEY_DESTRUCTION = 0x06
PID_KEY_INVENTORY = 0x07

# Procedure IDs -- SA Management
PID_READ_ARSN = 0x00
PID_CREATE_SA = 0x01
PID_DELETE_SA = 0x04
PID_SET_ARSNW = 0x05
PID_REKEY_SA = 0x06
PID_EXPIRE_SA = 0x09
PID_SET_ARSN = 0x0A
PID_START_SA = 0x0B
PID_STOP_SA = 0x0E
PID_SA_STATUS = 0x0F

# Procedure IDs -- Monitoring & Control
PID_PING = 0x01
PID_LOG_STATUS = 0x02
PID_DUMP_LOG = 0x03
PID_ERASE_LOG = 0x04
PID_SELF_TEST = 0x05
PID_ALARM_FLAG = 0x07

# Monitoring & Control Self-Test & Event IDs
SDLS_ST_OK = 0x00
SDLS_ST_NOK = 0xFF

SDLS_EID_FECF_ERR = 0
SDLS_EID_MKID_INVALID = 1
SDLS_EID_MKID_STATE_ERR = 2
SDLS_EID_KEY_TRANSITION_ERR = 3
SDLS_EID_SPI_INVALID = 4
SDLS_EID_REPLAY_ERR = 6
SDLS_EID_OTAR_MK_ERR = 7
SDLS_EID_AUTH_ERR = 8
SDLS_EID_SA_STATE_ERR = 9

# Error / Return Codes
SDLS_OK = 0
SDLS_ERR_INVALID_ARG = -1
SDLS_ERR_FRAME_TOO_SHORT = -2
SDLS_ERR_FRAME_TOO_LONG = -3
SDLS_ERR_FRAME_LEN_MISMATCH = -4
SDLS_ERR_UNDERFLOW = -5
SDLS_ERR_INVALID_HEADER = -6
SDLS_ERR_CTRL_CMD_FRAME = -7
SDLS_ERR_BAD_FECF = -8
SDLS_ERR_BAD_SEC_HDR = -9
SDLS_ERR_SA_NOT_FOUND = -10
SDLS_ERR_SA_STATE = -11
SDLS_ERR_SA_GVCID_MISMATCH = -12
SDLS_ERR_DUPLICATE_GVCID = -13
SDLS_ERR_KEY_NOT_FOUND = -14
SDLS_ERR_KEY_STATE = -15
SDLS_ERR_KEY_TYPE = -16
SDLS_ERR_AUTH_FAILED = -17
SDLS_ERR_REPLAY = -18
SDLS_ERR_BAD_EP_PDU = -19
SDLS_ERR_CONTROL_SA_LOCKED = -20
SDLS_ERR_RS_DECODE = -21
SDLS_ERR_ARSN_EXHAUSTED = -22
SDLS_ERR_KEYV_EXHAUSTED = -23
SDLS_ERR_DUPLICATE_IV = -24

LOCKED_C_MACROS: dict[str, int] = {
    "SDLS_MAX_SAS": SDLS_MAX_SAS,
    "SDLS_MAX_KEYS": SDLS_MAX_KEYS,
    "SDLS_MASTER_KEY_COUNT": SDLS_MASTER_KEY_COUNT,
    "SDLS_MAX_LOG_ENTRIES": SDLS_MAX_LOG_ENTRIES,
    "SDLS_OTAR_MAX_KEYS": SDLS_OTAR_MAX_KEYS,
    "SDLS_KEYV_MAX_KEYS": SDLS_KEYV_MAX_KEYS,
    "SDLS_ARSNW_MAX": SDLS_ARSNW_MAX,
    "SDLS_TC_HDR_BYTES": SDLS_TC_HDR_BYTES,
    "SDLS_TC_MAX_FRAME_BYTES": SDLS_TC_MAX_FRAME_BYTES,
    "SDLS_TM_HDR_BYTES": SDLS_TM_HDR_BYTES,
    "SDLS_TM_FRAME_BYTES": SDLS_TM_FRAME_BYTES,
    "SDLS_TM_FECF_BYTES": SDLS_TM_FECF_BYTES,
    "SDLS_TM_SEC_HDR_MAX_BYTES": SDLS_TM_SEC_HDR_MAX_BYTES,
    "SDLS_SPI_BYTES": SDLS_SPI_BYTES,
    "SDLS_GCM_IV_BYTES": SDLS_GCM_IV_BYTES,
    "SDLS_IV_PREFIX_BYTES": SDLS_IV_PREFIX_BYTES,
    "SDLS_GCM_TAG_BYTES": SDLS_GCM_TAG_BYTES,
    "SDLS_ARSN_BYTES": SDLS_ARSN_BYTES,
    "SDLS_SEC_HDR_BYTES": SDLS_SEC_HDR_BYTES,
    "SDLS_TC_AAD_BYTES": SDLS_TC_AAD_BYTES,
    "SDLS_EP_HDR_BYTES": SDLS_EP_HDR_BYTES,
    "SDLS_EP_MAX_PDU_BYTES": SDLS_EP_MAX_PDU_BYTES,
    "SDLS_OTAR_KEY_BLOCK_BYTES": SDLS_OTAR_KEY_BLOCK_BYTES,
    "SDLS_KEYV_CHALLENGE_BYTES": SDLS_KEYV_CHALLENGE_BYTES,
    "SDLS_KEYV_REPLY_BLK_BYTES": SDLS_KEYV_REPLY_BLK_BYTES,
    "SDLS_TC_ABM_B0": SDLS_TC_ABM[0],
    "SDLS_TC_ABM_B1": SDLS_TC_ABM[1],
    "SDLS_TC_ABM_B2": SDLS_TC_ABM[2],
    "SDLS_TC_ABM_B3": SDLS_TC_ABM[3],
    "SDLS_TC_ABM_B4": SDLS_TC_ABM[4],
    "SDLS_TM_ABM_B0": SDLS_TM_ABM[0],
    "SDLS_TM_ABM_B1": SDLS_TM_ABM[1],
    "SDLS_TM_ABM_B2": SDLS_TM_ABM[2],
    "SDLS_TM_ABM_B3": SDLS_TM_ABM[3],
    "SDLS_TM_ABM_B4": SDLS_TM_ABM[4],
    "SDLS_TM_ABM_B5": SDLS_TM_ABM[5],
    "SDLS_KEYV_IV_PREFIX_B0": SDLS_KEYV_IV_PREFIX[0],
    "SDLS_KEYV_IV_PREFIX_B1": SDLS_KEYV_IV_PREFIX[1],
    "SDLS_KEYV_IV_PREFIX_B2": SDLS_KEYV_IV_PREFIX[2],
    "SDLS_KEYV_IV_PREFIX_B3": SDLS_KEYV_IV_PREFIX[3],
    "SDLS_KEYV_IV_PREFIX_B4": SDLS_KEYV_IV_PREFIX[4],
    "SDLS_KEYV_IV_PREFIX_B5": SDLS_KEYV_IV_PREFIX[5],
    "SDLS_KEYV_IV_PREFIX_B6": SDLS_KEYV_IV_PREFIX[6],
    "SDLS_KEYV_IV_PREFIX_B7": SDLS_KEYV_IV_PREFIX[7],
    "SDLS_DIR_TC": SDLS_DIR_TC,
    "SDLS_DIR_TM": SDLS_DIR_TM,
    "SDLS_SVC_CLEAR": SDLS_SVC_CLEAR,
    "SDLS_SVC_AUTH": SDLS_SVC_AUTH,
    "SDLS_SVC_ENC": SDLS_SVC_ENC,
    "SDLS_SVC_AEAD": SDLS_SVC_AEAD,
    "SA_NONE": SA_NONE,
    "SA_UNKEYED": SA_UNKEYED,
    "SA_KEYED": SA_KEYED,
    "SA_OPERATIONAL": SA_OPERATIONAL,
    "SA_EXPIRED": SA_EXPIRED,
    "KEY_PREACTIVE": KEY_PREACTIVE,
    "KEY_ACTIVE": KEY_ACTIVE,
    "KEY_DEACTIVATED": KEY_DEACTIVATED,
    "KEY_DESTROYED": KEY_DESTROYED,
    "KEY_CORRUPTED": KEY_CORRUPTED,
    "KEY_EMPTY": KEY_EMPTY,
    "KEY_TYPE_MASTER": KEY_TYPE_MASTER,
    "KEY_TYPE_SESSION": KEY_TYPE_SESSION,
    "SDLS_PDU_TYPE_CMD": SDLS_PDU_TYPE_CMD,
    "SDLS_PDU_TYPE_REPLY": SDLS_PDU_TYPE_REPLY,
    "SDLS_PDU_USER_CCSDS": SDLS_PDU_USER_CCSDS,
    "SDLS_PDU_USER_CUSTOM": SDLS_PDU_USER_CUSTOM,
    "SG_KEY_MGMT": SG_KEY_MGMT,
    "SG_SA_MGMT": SG_SA_MGMT,
    "SG_SEC_MON_CTRL": SG_SEC_MON_CTRL,
    "PID_OTAR": PID_OTAR,
    "PID_KEY_ACTIVATION": PID_KEY_ACTIVATION,
    "PID_KEY_DEACTIVATION": PID_KEY_DEACTIVATION,
    "PID_KEY_VERIFICATION": PID_KEY_VERIFICATION,
    "PID_KEY_DESTRUCTION": PID_KEY_DESTRUCTION,
    "PID_KEY_INVENTORY": PID_KEY_INVENTORY,
    "PID_READ_ARSN": PID_READ_ARSN,
    "PID_CREATE_SA": PID_CREATE_SA,
    "PID_DELETE_SA": PID_DELETE_SA,
    "PID_SET_ARSNW": PID_SET_ARSNW,
    "PID_REKEY_SA": PID_REKEY_SA,
    "PID_EXPIRE_SA": PID_EXPIRE_SA,
    "PID_SET_ARSN": PID_SET_ARSN,
    "PID_START_SA": PID_START_SA,
    "PID_STOP_SA": PID_STOP_SA,
    "PID_SA_STATUS": PID_SA_STATUS,
    "PID_PING": PID_PING,
    "PID_LOG_STATUS": PID_LOG_STATUS,
    "PID_DUMP_LOG": PID_DUMP_LOG,
    "PID_ERASE_LOG": PID_ERASE_LOG,
    "PID_SELF_TEST": PID_SELF_TEST,
    "PID_ALARM_FLAG": PID_ALARM_FLAG,
    "SDLS_ST_OK": SDLS_ST_OK,
    "SDLS_ST_NOK": SDLS_ST_NOK,
    "SDLS_EID_FECF_ERR": SDLS_EID_FECF_ERR,
    "SDLS_EID_MKID_INVALID": SDLS_EID_MKID_INVALID,
    "SDLS_EID_MKID_STATE_ERR": SDLS_EID_MKID_STATE_ERR,
    "SDLS_EID_KEY_TRANSITION_ERR": SDLS_EID_KEY_TRANSITION_ERR,
    "SDLS_EID_SPI_INVALID": SDLS_EID_SPI_INVALID,
    "SDLS_EID_REPLAY_ERR": SDLS_EID_REPLAY_ERR,
    "SDLS_EID_OTAR_MK_ERR": SDLS_EID_OTAR_MK_ERR,
    "SDLS_EID_AUTH_ERR": SDLS_EID_AUTH_ERR,
    "SDLS_EID_SA_STATE_ERR": SDLS_EID_SA_STATE_ERR,
    "SDLS_OK": SDLS_OK,
    "SDLS_ERR_INVALID_ARG": SDLS_ERR_INVALID_ARG,
    "SDLS_ERR_FRAME_TOO_SHORT": SDLS_ERR_FRAME_TOO_SHORT,
    "SDLS_ERR_FRAME_TOO_LONG": SDLS_ERR_FRAME_TOO_LONG,
    "SDLS_ERR_FRAME_LEN_MISMATCH": SDLS_ERR_FRAME_LEN_MISMATCH,
    "SDLS_ERR_UNDERFLOW": SDLS_ERR_UNDERFLOW,
    "SDLS_ERR_INVALID_HEADER": SDLS_ERR_INVALID_HEADER,
    "SDLS_ERR_CTRL_CMD_FRAME": SDLS_ERR_CTRL_CMD_FRAME,
    "SDLS_ERR_BAD_FECF": SDLS_ERR_BAD_FECF,
    "SDLS_ERR_BAD_SEC_HDR": SDLS_ERR_BAD_SEC_HDR,
    "SDLS_ERR_SA_NOT_FOUND": SDLS_ERR_SA_NOT_FOUND,
    "SDLS_ERR_SA_STATE": SDLS_ERR_SA_STATE,
    "SDLS_ERR_SA_GVCID_MISMATCH": SDLS_ERR_SA_GVCID_MISMATCH,
    "SDLS_ERR_DUPLICATE_GVCID": SDLS_ERR_DUPLICATE_GVCID,
    "SDLS_ERR_KEY_NOT_FOUND": SDLS_ERR_KEY_NOT_FOUND,
    "SDLS_ERR_KEY_STATE": SDLS_ERR_KEY_STATE,
    "SDLS_ERR_KEY_TYPE": SDLS_ERR_KEY_TYPE,
    "SDLS_ERR_AUTH_FAILED": SDLS_ERR_AUTH_FAILED,
    "SDLS_ERR_REPLAY": SDLS_ERR_REPLAY,
    "SDLS_ERR_BAD_EP_PDU": SDLS_ERR_BAD_EP_PDU,
    "SDLS_ERR_CONTROL_SA_LOCKED": SDLS_ERR_CONTROL_SA_LOCKED,
    "SDLS_ERR_RS_DECODE": SDLS_ERR_RS_DECODE,
    "SDLS_ERR_ARSN_EXHAUSTED": SDLS_ERR_ARSN_EXHAUSTED,
    "SDLS_ERR_KEYV_EXHAUSTED": SDLS_ERR_KEYV_EXHAUSTED,
    "SDLS_ERR_DUPLICATE_IV": SDLS_ERR_DUPLICATE_IV,
}

# All protocol constants synchronized across Python, c/sdls_ep_types.h, and rocq/SdlsSaSpec.v
LOCKED_ROCQ_CONSTANTS: dict[str, int] = {
    k: v
    for k, v in LOCKED_C_MACROS.items()
    if not k.startswith(("SDLS_TC_ABM_B", "SDLS_TM_ABM_B", "SDLS_KEYV_IV_PREFIX_B"))
}

REQUIRED_C_TYPEDEFS: tuple[str, ...] = (
    "sdls_tc_hdr_t",
    "sdls_gvcid_t",
    "sdls_sa_t",
    "sdls_key_entry_t",
    "sdls_ep_hdr_t",
    "sdls_log_entry_t",
    "sdls_ctx_t",
)


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Pure-Python FIPS 197 AES-256 + NIST SP 800-38D AES-256-GCM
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
    if len(key) != 32:
        raise ValueError("AES-256 requires a 32-byte key")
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


def aes256_encrypt_block(key: bytes, pt: bytes) -> bytes:
    rks = aes256_expand_key(key)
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
            y_hi ^ ((b_int >> 64) & 0xFFFFFFFFFFFFFFFF), y_lo ^ (b_int & 0xFFFFFFFFFFFFFFFF), h_hi, h_lo
        )
    return (((y_hi << 64) | y_lo) & ((1 << 128) - 1)).to_bytes(16, "big")


def _gcm_inc32(cb: bytes) -> bytes:
    ctr = (int.from_bytes(cb[12:16], "big") + 1) & 0xFFFFFFFF
    return cb[:12] + ctr.to_bytes(4, "big")


def _gcm_gctr(key: bytes, icb: bytes, data: bytes) -> bytes:
    if not data:
        return b""
    cb = icb
    out = bytearray()
    for off in range(0, len(data), 16):
        chunk = data[off : off + 16]
        ks = aes256_encrypt_block(key, cb)
        out.extend(a ^ b for a, b in zip(chunk, ks[: len(chunk)], strict=True))
        cb = _gcm_inc32(cb)
    return bytes(out)


def gcm_seal(key: bytes, iv: bytes, aad: bytes, pt: bytes) -> tuple[bytes, bytes]:
    if len(iv) != SDLS_GCM_IV_BYTES:
        raise ValueError("SDLS AES-256-GCM uses 12-byte IVs")
    h = aes256_encrypt_block(key, b"\x00" * 16)
    j0 = iv + b"\x00\x00\x00\x01"
    ct = _gcm_gctr(key, _gcm_inc32(j0), pt)
    v = (-len(aad)) % 16
    u = (-len(ct)) % 16
    s_in = aad + b"\x00" * v + ct + b"\x00" * u + (len(aad) * 8).to_bytes(8, "big") + (len(ct) * 8).to_bytes(8, "big")
    tag = _gcm_gctr(key, j0, _ghash(h, s_in))
    return ct, tag


def gcm_open(key: bytes, iv: bytes, aad: bytes, ct: bytes, tag: bytes) -> bytes | None:
    if len(iv) != SDLS_GCM_IV_BYTES or len(tag) != SDLS_GCM_TAG_BYTES:
        return None
    h = aes256_encrypt_block(key, b"\x00" * 16)
    j0 = iv + b"\x00\x00\x00\x01"
    v = (-len(aad)) % 16
    u = (-len(ct)) % 16
    s_in = aad + b"\x00" * v + ct + b"\x00" * u + (len(aad) * 8).to_bytes(8, "big") + (len(ct) * 8).to_bytes(8, "big")
    expected_tag = _gcm_gctr(key, j0, _ghash(h, s_in))
    diff = 0
    for a, b in zip(expected_tag, tag, strict=True):
        diff |= a ^ b
    if diff != 0:
        return None
    return _gcm_gctr(key, _gcm_inc32(j0), ct)


# ---------------------------------------------------------------------------
# Pure-Python CCSDS 131.0-B-5 RS(255,223) Dual-Basis + PRNG + CRC-16 + CADU
# ---------------------------------------------------------------------------

_CCSDS_GF_POLY = 0x87
_CCSDS_RS_N = 255
_CCSDS_RS_K = 223
_CCSDS_RS_PARITY = 32
_CCSDS_RS_T = 16
_CCSDS_RS_FCR = 112
_CCSDS_RS_PRIM = 11
_CCSDS_ASM = b"\x1a\xcf\xfc\x1d"
_TAL_CONV_TO_DUAL = (0x8D, 0xEF, 0xEC, 0x86, 0xFA, 0x99, 0xAF, 0x7B)
_TAL1_DUAL_TO_CONV = (0xC5, 0x42, 0x2E, 0xFD, 0xF0, 0x79, 0xAC, 0xCC)
_RS_GEN_LEAVES = (0x01, 0x5B, 0x7F, 0x56, 0x10, 0x1E, 0x0D, 0xEB, 0x61, 0xA5, 0x08, 0x2A, 0x36, 0x56, 0xAB, 0x20, 0x71)
_RS_GEN_POLY = list(_RS_GEN_LEAVES) + list(_RS_GEN_LEAVES[-2::-1])


def _ccsds_gf_xtime(x: int) -> int:
    return ((x << 1) & 0xFF) ^ (_CCSDS_GF_POLY if (x & 0x80) != 0 else 0)


def _ccsds_gf_mul(a: int, b: int) -> int:
    acc = a if ((b >> 7) & 1) != 0 else 0
    for bit in range(6, -1, -1):
        acc = _ccsds_gf_xtime(acc) ^ (a if ((b >> bit) & 1) != 0 else 0)
    return acc


def _ccsds_gf_pow(a: int, e: int) -> int:
    res = 1
    base = a & 0xFF
    exp = e
    while exp > 0:
        if exp & 1:
            res = _ccsds_gf_mul(res, base)
        base = _ccsds_gf_mul(base, base)
        exp >>= 1
    return res


def _ccsds_gf_inv(x: int) -> int:
    return 0 if x == 0 else _ccsds_gf_pow(x, 254)


def _init_ccsds_tables() -> tuple[list[int], list[int], list[int]]:
    alpha_to = [0] * 256
    sr = 1
    for i in range(255):
        alpha_to[i] = sr
        sr = _ccsds_gf_xtime(sr)
    taltab: list[int] = []
    tal1tab: list[int] = []
    for u in range(256):
        d = 0
        c = 0
        for j in range(8):
            if (u >> (7 - j)) & 1:
                d ^= _TAL_CONV_TO_DUAL[j]
                c ^= _TAL1_DUAL_TO_CONV[j]
        taltab.append(d)
        tal1tab.append(c)
    return alpha_to, taltab, tal1tab


_GF_ALPHA_TO, _TALTAB, _TAL1TAB = _init_ccsds_tables()


def crc16_ccitt(data: bytes) -> int:
    crc = 0xFFFF
    for b in data:
        crc ^= (b & 0xFF) << 8
        for _ in range(8):
            if crc & 0x8000:
                crc = ((crc << 1) ^ 0x1021) & 0xFFFF
            else:
                crc = (crc << 1) & 0xFFFF
    return crc


def ccsds_prng_xor(data: bytes) -> bytes:
    state = 0xFF
    out = bytearray(len(data))
    for i, b in enumerate(data):
        pval = 0
        for _ in range(8):
            pval = (pval << 1) | (state & 1)
            fb = ((state >> 0) ^ (state >> 3) ^ (state >> 5) ^ (state >> 7)) & 1
            state = (state >> 1) | (fb << 7)
        out[i] = b ^ pval
    return bytes(out)


def rs_encode_dual_255_223(msg: bytes) -> bytes:
    if len(msg) != _CCSDS_RS_K:
        raise ValueError("RS(255,223) requires 223-byte message")
    conv_msg = [_TAL1TAB[b] for b in msg]
    parity = [0] * _CCSDS_RS_PARITY
    for sym in conv_msg:
        fb = sym ^ parity[0]
        for j in range(_CCSDS_RS_PARITY - 1):
            parity[j] = parity[j + 1] ^ _ccsds_gf_mul(fb, _RS_GEN_POLY[_CCSDS_RS_PARITY - 1 - j])
        parity[_CCSDS_RS_PARITY - 1] = _ccsds_gf_mul(fb, _RS_GEN_POLY[0])
    return msg + bytes(_TALTAB[p] for p in parity)


def _rs_syndromes_conv(cw: list[int]) -> list[int]:
    synd = [0] * _CCSDS_RS_PARITY
    for i in range(_CCSDS_RS_PARITY):
        root = _GF_ALPHA_TO[(_CCSDS_RS_PRIM * (_CCSDS_RS_FCR + i)) % 255]
        acc = 0
        for sym in cw:
            acc = _ccsds_gf_mul(acc, root) ^ sym
        synd[i] = acc
    return synd


def rs_decode_dual_255_223(cw_dual: bytes) -> tuple[int, bytes]:
    if len(cw_dual) != _CCSDS_RS_N:
        return -1, b""
    cw = [_TAL1TAB[b] for b in cw_dual]
    synd = _rs_syndromes_conv(cw)
    if all(s == 0 for s in synd):
        return 0, cw_dual[:_CCSDS_RS_K]

    lam = [1] + [0] * _CCSDS_RS_PARITY
    b_poly = [1] + [0] * _CCSDS_RS_PARITY
    el = 0
    for r in range(1, _CCSDS_RS_PARITY + 1):
        discr = 0
        for i in range(r):
            if lam[i] != 0 and synd[r - 1 - i] != 0:
                discr ^= _ccsds_gf_mul(lam[i], synd[r - 1 - i])
        if discr == 0:
            b_poly = [0] + b_poly[:_CCSDS_RS_PARITY]
        else:
            t_poly = [lam[0]] + [lam[i + 1] ^ _ccsds_gf_mul(discr, b_poly[i]) for i in range(_CCSDS_RS_PARITY)]
            if 2 * el <= r - 1:
                el = r - el
                inv_d = _ccsds_gf_inv(discr)
                b_poly = [_ccsds_gf_mul(c, inv_d) for c in lam]
            else:
                b_poly = [0] + b_poly[:_CCSDS_RS_PARITY]
            lam = t_poly

    deg_lam = 0
    for i in range(_CCSDS_RS_PARITY + 1):
        if lam[i] != 0:
            deg_lam = i
    if el > _CCSDS_RS_T or deg_lam == 0 or deg_lam > _CCSDS_RS_T:
        return -1, b""

    roots: list[tuple[int, int]] = []
    for pos in range(_CCSDS_RS_N):
        power = _CCSDS_RS_N - 1 - pos
        x_inv = _GF_ALPHA_TO[(255 - ((_CCSDS_RS_PRIM * power) % 255)) % 255]
        val = 0
        x_pow = 1
        for j in range(deg_lam + 1):
            val ^= _ccsds_gf_mul(lam[j], x_pow)
            x_pow = _ccsds_gf_mul(x_pow, x_inv)
        if val == 0:
            roots.append((pos, x_inv))
    if len(roots) != deg_lam:
        return -1, b""

    omega = [0] * deg_lam
    for i in range(deg_lam):
        acc = 0
        for j in range(i + 1):
            acc ^= _ccsds_gf_mul(synd[i - j], lam[j])
        omega[i] = acc

    out = list(cw)
    for pos, x_inv in roots:
        num1 = 0
        x_pow = 1
        for i in range(deg_lam):
            num1 ^= _ccsds_gf_mul(omega[i], x_pow)
            x_pow = _ccsds_gf_mul(x_pow, x_inv)
        num2 = _ccsds_gf_pow(x_inv, _CCSDS_RS_FCR - 1)
        den = 0
        x_sq = _ccsds_gf_mul(x_inv, x_inv)
        x_even = 1
        for i in range(0, deg_lam, 2):
            den ^= _ccsds_gf_mul(lam[i + 1], x_even)
            x_even = _ccsds_gf_mul(x_even, x_sq)
        if den == 0:
            return -1, b""
        out[pos] ^= _ccsds_gf_mul(_ccsds_gf_mul(num1, num2), _ccsds_gf_inv(den))

    if any(s != 0 for s in _rs_syndromes_conv(out)):
        return -1, b""
    return deg_lam, bytes(_TALTAB[b] for b in out[:_CCSDS_RS_K])


def cadu_tx_tm223(tm_frame: bytes) -> bytes:
    if len(tm_frame) != SDLS_TM_FRAME_BYTES:
        raise ValueError("CADU TX requires a 223-byte TM frame")
    cw = rs_encode_dual_255_223(tm_frame)
    return _CCSDS_ASM + ccsds_prng_xor(cw)


def cadu_rx_tm223(cadu: bytes) -> tuple[int, bytes]:
    if len(cadu) != 4 + _CCSDS_RS_N or cadu[:4] != _CCSDS_ASM:
        return -1, b""
    cw = ccsds_prng_xor(cadu[4:])
    err_cnt, frame = rs_decode_dual_255_223(cw)
    if err_cnt < 0:
        return -1, b""
    if crc16_ccitt(frame[:221]) != ((frame[221] << 8) | frame[222]):
        return -1, b""
    if (frame[0] >> 6) != 0:
        return -1, b""
    return err_cnt, frame


# ---------------------------------------------------------------------------
# Pure-Python CCSDS 133/132/232 Header Codecs & CCSDS 355.0/355.1 SDLS-EP
# ---------------------------------------------------------------------------


def spp_pack_hdr(hdr: dict[str, int]) -> bytes:
    w0 = (
        ((hdr["version"] & 7) << 13)
        | ((hdr["type"] & 1) << 12)
        | ((hdr["sec_hdr_flag"] & 1) << 11)
        | (hdr["apid"] & 0x7FF)
    )
    w1 = ((hdr["seq_flags"] & 3) << 14) | (hdr["seq_count"] & 0x3FFF)
    w2 = hdr["data_len"] & 0xFFFF
    return struct.pack(">HHH", w0, w1, w2)


def spp_unpack_hdr(buf: bytes) -> dict[str, int]:
    w0, w1, w2 = struct.unpack(">HHH", buf[:6])
    return {
        "version": (w0 >> 13) & 7,
        "type": (w0 >> 12) & 1,
        "sec_hdr_flag": (w0 >> 11) & 1,
        "apid": w0 & 0x7FF,
        "seq_flags": (w1 >> 14) & 3,
        "seq_count": w1 & 0x3FFF,
        "data_len": w2,
    }


def tc_pack_hdr(hdr: dict[str, int]) -> bytes:
    b0 = (
        ((hdr["tfvn"] & 3) << 6)
        | ((hdr["bypass"] & 1) << 5)
        | ((hdr["ctrl_cmd"] & 1) << 4)
        | ((hdr["spare"] & 3) << 2)
        | ((hdr["scid"] >> 8) & 3)
    )
    b1 = hdr["scid"] & 0xFF
    b2 = ((hdr["vcid"] & 0x3F) << 2) | ((hdr["frame_len"] >> 8) & 3)
    b3 = hdr["frame_len"] & 0xFF
    b4 = hdr["frame_seq_num"] & 0xFF
    return bytes([b0, b1, b2, b3, b4])


def tc_unpack_hdr(buf: bytes) -> dict[str, int]:
    b0, b1, b2, b3, b4 = buf[:5]
    return {
        "tfvn": (b0 >> 6) & 3,
        "bypass": (b0 >> 5) & 1,
        "ctrl_cmd": (b0 >> 4) & 1,
        "spare": (b0 >> 2) & 3,
        "scid": ((b0 & 3) << 8) | b1,
        "vcid": (b2 >> 2) & 0x3F,
        "frame_len": ((b2 & 3) << 8) | b3,
        "frame_seq_num": b4,
    }


def tm_pack_hdr(hdr: dict[str, int]) -> bytes:
    w0 = (
        ((hdr["tf_version"] & 3) << 14)
        | ((hdr["scid"] & 0x3FF) << 4)
        | ((hdr["vcid"] & 7) << 1)
        | (hdr["ocf_flag"] & 1)
    )
    w2 = (
        ((hdr["sec_hdr_flag"] & 1) << 15)
        | ((hdr["sync_flag"] & 1) << 14)
        | ((hdr["pkt_order_flag"] & 1) << 13)
        | ((hdr["seg_len_id"] & 3) << 11)
        | (hdr["fhp"] & 0x7FF)
    )
    return struct.pack(">HBBH", w0, hdr["mc_frame_cnt"] & 0xFF, hdr["vc_frame_cnt"] & 0xFF, w2)


def tm_unpack_hdr(buf: bytes) -> dict[str, int]:
    w0, mc, vc, w2 = struct.unpack(">HBBH", buf[:6])
    return {
        "tf_version": (w0 >> 14) & 3,
        "scid": (w0 >> 4) & 0x3FF,
        "vcid": (w0 >> 1) & 7,
        "ocf_flag": w0 & 1,
        "mc_frame_cnt": mc,
        "vc_frame_cnt": vc,
        "sec_hdr_flag": (w2 >> 15) & 1,
        "sync_flag": (w2 >> 14) & 1,
        "pkt_order_flag": (w2 >> 13) & 1,
        "seg_len_id": (w2 >> 11) & 3,
        "fhp": w2 & 0x7FF,
    }


def ep_pack_hdr(pdu_type: int, user_flag: int, sg: int, pid: int, data_len_bytes: int, reserved: int = 0) -> bytes:
    tag = ((pdu_type & 1) << 7) | ((user_flag & 1) << 6) | ((sg & 3) << 4) | (pid & 0x0F)
    return struct.pack(">BBH", tag, reserved & 0xFF, (data_len_bytes * 8) & 0xFFFF)


def ep_unpack_hdr(buf: bytes) -> dict[str, int]:
    tag, rsvd, bits = struct.unpack(">BBH", buf[:4])
    return {
        "pdu_type": (tag >> 7) & 1,
        "user_flag": (tag >> 6) & 1,
        "sg": (tag >> 4) & 3,
        "pid": tag & 0x0F,
        "reserved": rsvd,
        "pdu_len_bits": bits,
        "tag_byte": tag,
    }


class SdlsContext:
    """Clean-room pure-Python reference model of sdls_ctx_t."""

    def __init__(self) -> None:
        self.sas: list[dict[str, Any]] = [
            {
                "spi": spi,
                "sa_state": SA_NONE,
                "service_type": SDLS_SVC_CLEAR,
                "lpid": 0,
                "ekid": 0,
                "gvcid": {"dir": SDLS_DIR_TC, "tfvn": 0, "scid": 0, "vcid": 0},
                "iv_prefix": b"\x00" * SDLS_IV_PREFIX_BYTES,
                "arsn": 0,
                "arsnw": 0,
            }
            for spi in range(SDLS_MAX_SAS)
        ]
        self.keys: list[dict[str, Any]] = [
            {
                "kid": kid,
                "key_state": KEY_EMPTY,
                "key_type": KEY_TYPE_MASTER if kid < SDLS_MASTER_KEY_COUNT else KEY_TYPE_SESSION,
                "key": b"\x00" * 32,
            }
            for kid in range(SDLS_MAX_KEYS)
        ]
        self.log: list[dict[str, int]] = []
        self.total_events: int = 0
        self.alarm_flag: int = 0
        self.self_test_ok: int = SDLS_ST_OK
        self.verify_ctr: int = 0

    def clone(self) -> SdlsContext:
        return copy.deepcopy(self)

    def _key_in_use(self, kid: int) -> bool:
        return any(
            sa["sa_state"] in (SA_KEYED, SA_OPERATIONAL) and sa["service_type"] != SDLS_SVC_CLEAR and sa["ekid"] == kid
            for sa in self.sas
        )

    def log_event(self, event_id: int, spi_or_kid: int, error_code: int, raise_alarm: bool = False) -> None:
        self.total_events = (self.total_events + 1) & 0xFFFF
        if len(self.log) < SDLS_MAX_LOG_ENTRIES:
            self.log.append({"event_id": event_id, "spi_or_kid": spi_or_kid & 0xFFFF, "error_code": error_code})
        if raise_alarm:
            self.alarm_flag = 1

    def install_key(self, kid: int, key_bytes: bytes, key_type: int, key_state: int) -> None:
        if not (0 <= kid < SDLS_MAX_KEYS) or len(key_bytes) != 32:
            raise ValueError("Invalid key slot or length")
        self.keys[kid] = {"kid": kid, "key_state": key_state, "key_type": key_type, "key": bytes(key_bytes)}

    def find_operational_sa(self, direction: int, tfvn: int, scid: int, vcid: int) -> dict[str, Any] | None:
        for sa in self.sas:
            g = sa["gvcid"]
            if (
                sa["sa_state"] == SA_OPERATIONAL
                and g["dir"] == direction
                and g["tfvn"] == tfvn
                and g["scid"] == scid
                and g["vcid"] == vcid
            ):
                return sa
        return None

    @staticmethod
    def _tag_len(svc: int) -> int:
        return SDLS_GCM_TAG_BYTES if svc in (SDLS_SVC_AEAD, SDLS_SVC_AUTH) else 0

    @staticmethod
    def _make_nonce(iv_prefix: bytes, arsn: int) -> bytes:
        return iv_prefix + struct.pack(">I", arsn & 0xFFFFFFFF)

    def _get_active_sa_key(self, sa: dict[str, Any]) -> tuple[int, bytes]:
        if sa["service_type"] == SDLS_SVC_CLEAR:
            return SDLS_OK, b"\x00" * 32
        ekid = sa["ekid"]
        if not (0 <= ekid < SDLS_MAX_KEYS):
            return SDLS_ERR_KEY_NOT_FOUND, b""
        entry = self.keys[ekid]
        if entry["key_type"] != KEY_TYPE_SESSION:
            return SDLS_ERR_KEY_TYPE, b""
        if entry["key_state"] != KEY_ACTIVE:
            return SDLS_ERR_KEY_STATE, b""
        return SDLS_OK, entry["key"]

    # ---- CCSDS 355.0-B-2 TC ApplySecurity & ProcessSecurity ----

    def tc_apply_security(self, plain_frame: bytes) -> tuple[int, bytes]:
        if len(plain_frame) < SDLS_TC_HDR_BYTES:
            return SDLS_ERR_FRAME_TOO_SHORT, b""
        if len(plain_frame) > SDLS_TC_MAX_FRAME_BYTES:
            return SDLS_ERR_FRAME_TOO_LONG, b""
        hdr = tc_unpack_hdr(plain_frame)
        if hdr["tfvn"] != 0 or hdr["spare"] != 0:
            return SDLS_ERR_INVALID_HEADER, b""
        if hdr["ctrl_cmd"] != 0:
            return SDLS_ERR_CTRL_CMD_FRAME, b""
        if hdr["frame_len"] + 1 != len(plain_frame):
            return SDLS_ERR_FRAME_LEN_MISMATCH, b""
        sa = self.find_operational_sa(SDLS_DIR_TC, hdr["tfvn"], hdr["scid"], hdr["vcid"])
        if sa is None:
            self.log_event(SDLS_EID_SPI_INVALID, 0, SDLS_ERR_SA_NOT_FOUND)
            return SDLS_ERR_SA_NOT_FOUND, b""

        svc = sa["service_type"]
        tag_len = self._tag_len(svc)
        pt = plain_frame[SDLS_TC_HDR_BYTES:]
        out_len = SDLS_TC_HDR_BYTES + SDLS_SEC_HDR_BYTES + len(pt) + tag_len
        if out_len > SDLS_TC_MAX_FRAME_BYTES:
            return SDLS_ERR_FRAME_TOO_LONG, b""

        k_rc, key = self._get_active_sa_key(sa)
        if k_rc != SDLS_OK:
            return k_rc, b""
        if sa["arsn"] == 0xFFFFFFFF:
            return SDLS_ERR_ARSN_EXHAUSTED, b""

        next_arsn = sa["arsn"] + 1
        new_hdr = dict(hdr)
        new_hdr["frame_len"] = out_len - 1
        hdr_bytes = tc_pack_hdr(new_hdr)
        sec_hdr = struct.pack(">HI", sa["spi"], next_arsn)
        prefix = hdr_bytes + sec_hdr

        if svc == SDLS_SVC_CLEAR:
            out = prefix + pt
        elif svc == SDLS_SVC_ENC:
            nonce = self._make_nonce(sa["iv_prefix"], next_arsn)
            ct, _ = gcm_seal(key, nonce, b"", pt)
            out = prefix + ct
        elif svc == SDLS_SVC_AUTH:
            nonce = self._make_nonce(sa["iv_prefix"], next_arsn)
            aad = bytes(b & SDLS_TC_ABM[i] if i < 5 else b for i, b in enumerate(prefix + pt))
            _, tag = gcm_seal(key, nonce, aad, b"")
            out = prefix + pt + tag
        elif svc == SDLS_SVC_AEAD:
            nonce = self._make_nonce(sa["iv_prefix"], next_arsn)
            aad = bytes(b & SDLS_TC_ABM[i] if i < 5 else b for i, b in enumerate(prefix))
            ct, tag = gcm_seal(key, nonce, aad, pt)
            out = prefix + ct + tag
        else:
            return SDLS_ERR_INVALID_ARG, b""

        sa["arsn"] = next_arsn
        return SDLS_OK, out

    def tc_process_security(self, sec_frame: bytes) -> tuple[int, dict[str, int] | None, int, bytes]:
        if len(sec_frame) < SDLS_TC_HDR_BYTES:
            return SDLS_ERR_FRAME_TOO_SHORT, None, 0, b""
        if len(sec_frame) > SDLS_TC_MAX_FRAME_BYTES:
            return SDLS_ERR_FRAME_TOO_LONG, None, 0, b""
        hdr = tc_unpack_hdr(sec_frame)
        if hdr["tfvn"] != 0 or hdr["spare"] != 0:
            return SDLS_ERR_INVALID_HEADER, None, 0, b""
        if hdr["ctrl_cmd"] != 0:
            return SDLS_ERR_CTRL_CMD_FRAME, None, 0, b""
        if hdr["frame_len"] + 1 != len(sec_frame):
            return SDLS_ERR_FRAME_LEN_MISMATCH, None, 0, b""
        if len(sec_frame) < SDLS_TC_HDR_BYTES + SDLS_SEC_HDR_BYTES:
            return SDLS_ERR_UNDERFLOW, None, 0, b""

        spi, rx_arsn = struct.unpack(">HI", sec_frame[5:11])
        if not (0 <= spi < SDLS_MAX_SAS):
            self.log_event(SDLS_EID_SPI_INVALID, spi, SDLS_ERR_SA_NOT_FOUND)
            return SDLS_ERR_SA_NOT_FOUND, None, 0, b""
        sa = self.sas[spi]
        if sa["sa_state"] != SA_OPERATIONAL:
            self.log_event(SDLS_EID_SA_STATE_ERR, spi, SDLS_ERR_SA_STATE)
            return SDLS_ERR_SA_STATE, None, 0, b""
        g = sa["gvcid"]
        if g["dir"] != SDLS_DIR_TC or g["tfvn"] != hdr["tfvn"] or g["scid"] != hdr["scid"] or g["vcid"] != hdr["vcid"]:
            return SDLS_ERR_SA_GVCID_MISMATCH, None, 0, b""

        svc = sa["service_type"]
        tag_len = self._tag_len(svc)
        min_len = SDLS_TC_HDR_BYTES + SDLS_SEC_HDR_BYTES + tag_len
        if len(sec_frame) < min_len:
            return SDLS_ERR_UNDERFLOW, None, 0, b""

        k_rc, key = self._get_active_sa_key(sa)
        if k_rc != SDLS_OK:
            return k_rc, None, 0, b""

        prefix = sec_frame[:11]
        payload = sec_frame[11 : len(sec_frame) - tag_len]
        tag = sec_frame[len(sec_frame) - tag_len :] if tag_len else b""

        # Verify cryptographic authenticity FIRST (fail-closed before mutating ARSN)
        if svc == SDLS_SVC_CLEAR:
            pt = payload
        elif svc == SDLS_SVC_ENC:
            nonce = self._make_nonce(sa["iv_prefix"], rx_arsn)
            pt, _ = gcm_seal(key, nonce, b"", payload)
        elif svc == SDLS_SVC_AUTH:
            nonce = self._make_nonce(sa["iv_prefix"], rx_arsn)
            aad = bytes(b & SDLS_TC_ABM[i] if i < 5 else b for i, b in enumerate(prefix + payload))
            if gcm_open(key, nonce, aad, b"", tag) is None:
                self.log_event(SDLS_EID_AUTH_ERR, spi, SDLS_ERR_AUTH_FAILED, raise_alarm=True)
                return SDLS_ERR_AUTH_FAILED, None, 0, b""
            pt = payload
        elif svc == SDLS_SVC_AEAD:
            nonce = self._make_nonce(sa["iv_prefix"], rx_arsn)
            aad = bytes(b & SDLS_TC_ABM[i] if i < 5 else b for i, b in enumerate(prefix))
            opened = gcm_open(key, nonce, aad, payload, tag)
            if opened is None:
                self.log_event(SDLS_EID_AUTH_ERR, spi, SDLS_ERR_AUTH_FAILED, raise_alarm=True)
                return SDLS_ERR_AUTH_FAILED, None, 0, b""
            pt = opened
        else:
            return SDLS_ERR_INVALID_ARG, None, 0, b""

        # Anti-replay window check (exact mod-2^32 delta in [1 .. arsnw])
        if sa["arsnw"] > 0:
            delta = (rx_arsn - sa["arsn"]) & 0xFFFFFFFF
            if delta == 0 or delta > sa["arsnw"]:
                self.log_event(SDLS_EID_REPLAY_ERR, spi, SDLS_ERR_REPLAY, raise_alarm=True)
                return SDLS_ERR_REPLAY, None, 0, b""
        sa["arsn"] = rx_arsn
        return SDLS_OK, hdr, spi, pt

    # ---- CCSDS 355.0-B-2 TM ApplySecurity & ProcessSecurity ----

    @staticmethod
    def _parse_tm_sec_hdr_len(frame: bytes, hdr: dict[str, int]) -> tuple[int, int]:
        if hdr["sec_hdr_flag"] == 0:
            return SDLS_OK, 0
        if len(frame) <= SDLS_TM_HDR_BYTES:
            return SDLS_ERR_BAD_SEC_HDR, 0
        sh_id = frame[SDLS_TM_HDR_BYTES]
        shvn = (sh_id >> 6) & 3
        if shvn != 0:
            return SDLS_ERR_BAD_SEC_HDR, 0
        sh_len = (sh_id & 0x3F) + 1
        if sh_len > SDLS_TM_SEC_HDR_MAX_BYTES:
            return SDLS_ERR_BAD_SEC_HDR, 0
        return SDLS_OK, sh_len

    def tm_apply_security(self, hdr: dict[str, int], sec_hdr: bytes, payload: bytes) -> tuple[int, bytes]:
        if hdr["tf_version"] != 0 or hdr["scid"] > 0x3FF or hdr["vcid"] > 7:
            return SDLS_ERR_INVALID_HEADER, b""
        if hdr["sec_hdr_flag"] == 0 and len(sec_hdr) != 0:
            return SDLS_ERR_BAD_SEC_HDR, b""
        if hdr["sec_hdr_flag"] == 1:
            if len(sec_hdr) == 0 or len(sec_hdr) > SDLS_TM_SEC_HDR_MAX_BYTES:
                return SDLS_ERR_BAD_SEC_HDR, b""
            if ((sec_hdr[0] >> 6) & 3) != 0 or ((sec_hdr[0] & 0x3F) + 1) != len(sec_hdr):
                return SDLS_ERR_BAD_SEC_HDR, b""

        sa = self.find_operational_sa(SDLS_DIR_TM, hdr["tf_version"], hdr["scid"], hdr["vcid"])
        if sa is None:
            self.log_event(SDLS_EID_SPI_INVALID, 0, SDLS_ERR_SA_NOT_FOUND)
            return SDLS_ERR_SA_NOT_FOUND, b""

        svc = sa["service_type"]
        tag_len = self._tag_len(svc)
        data_off = SDLS_TM_HDR_BYTES + len(sec_hdr) + SDLS_SEC_HDR_BYTES
        if data_off + tag_len + SDLS_TM_FECF_BYTES > SDLS_TM_FRAME_BYTES:
            return SDLS_ERR_BAD_SEC_HDR, b""
        expected_pt_len = SDLS_TM_FRAME_BYTES - data_off - tag_len - SDLS_TM_FECF_BYTES
        if len(payload) != expected_pt_len:
            return SDLS_ERR_FRAME_LEN_MISMATCH, b""

        k_rc, key = self._get_active_sa_key(sa)
        if k_rc != SDLS_OK:
            return k_rc, b""
        if sa["arsn"] == 0xFFFFFFFF:
            return SDLS_ERR_ARSN_EXHAUSTED, b""

        next_arsn = sa["arsn"] + 1
        pri_bytes = tm_pack_hdr(hdr)
        sec_hdr_sdls = struct.pack(">HI", sa["spi"], next_arsn)
        prefix = pri_bytes + sec_hdr + sec_hdr_sdls

        if svc == SDLS_SVC_CLEAR:
            body = prefix + payload
        elif svc == SDLS_SVC_ENC:
            nonce = self._make_nonce(sa["iv_prefix"], next_arsn)
            ct, _ = gcm_seal(key, nonce, b"", payload)
            body = prefix + ct
        elif svc == SDLS_SVC_AUTH:
            nonce = self._make_nonce(sa["iv_prefix"], next_arsn)
            aad = bytes(b & SDLS_TM_ABM[i] if i < 6 else b for i, b in enumerate(prefix + payload))
            _, tag = gcm_seal(key, nonce, aad, b"")
            body = prefix + payload + tag
        elif svc == SDLS_SVC_AEAD:
            nonce = self._make_nonce(sa["iv_prefix"], next_arsn)
            aad = bytes(b & SDLS_TM_ABM[i] if i < 6 else b for i, b in enumerate(prefix))
            ct, tag = gcm_seal(key, nonce, aad, payload)
            body = prefix + ct + tag
        else:
            return SDLS_ERR_INVALID_ARG, b""

        fecf = crc16_ccitt(body)
        out = body + struct.pack(">H", fecf)
        sa["arsn"] = next_arsn
        return SDLS_OK, out

    def tm_process_security(self, frame: bytes) -> tuple[int, dict[str, int] | None, int, bytes]:
        if len(frame) < SDLS_TM_HDR_BYTES:
            return SDLS_ERR_FRAME_TOO_SHORT, None, 0, b""
        hdr = tm_unpack_hdr(frame)
        if hdr["tf_version"] != 0:
            return SDLS_ERR_INVALID_HEADER, None, 0, b""

        sh_rc, sh_len = self._parse_tm_sec_hdr_len(frame, hdr)
        if sh_rc != SDLS_OK:
            return sh_rc, None, 0, b""
        if SDLS_TM_HDR_BYTES + sh_len + SDLS_SEC_HDR_BYTES + SDLS_TM_FECF_BYTES > len(frame):
            return SDLS_ERR_BAD_SEC_HDR, None, 0, b""
        if len(frame) != SDLS_TM_FRAME_BYTES:
            return SDLS_ERR_FRAME_LEN_MISMATCH, None, 0, b""

        # Validate CRC-16 FECF first
        expected_fecf = crc16_ccitt(frame[:-SDLS_TM_FECF_BYTES])
        got_fecf = (frame[-2] << 8) | frame[-1]
        if expected_fecf != got_fecf:
            self.log_event(SDLS_EID_FECF_ERR, 0, SDLS_ERR_BAD_FECF)
            return SDLS_ERR_BAD_FECF, None, 0, b""

        sec_off = SDLS_TM_HDR_BYTES + sh_len
        spi, rx_arsn = struct.unpack(">HI", frame[sec_off : sec_off + SDLS_SEC_HDR_BYTES])
        if not (0 <= spi < SDLS_MAX_SAS):
            self.log_event(SDLS_EID_SPI_INVALID, spi, SDLS_ERR_SA_NOT_FOUND)
            return SDLS_ERR_SA_NOT_FOUND, None, 0, b""
        sa = self.sas[spi]
        if sa["sa_state"] != SA_OPERATIONAL:
            self.log_event(SDLS_EID_SA_STATE_ERR, spi, SDLS_ERR_SA_STATE)
            return SDLS_ERR_SA_STATE, None, 0, b""
        g = sa["gvcid"]
        if (
            g["dir"] != SDLS_DIR_TM
            or g["tfvn"] != hdr["tf_version"]
            or g["scid"] != hdr["scid"]
            or g["vcid"] != hdr["vcid"]
        ):
            return SDLS_ERR_SA_GVCID_MISMATCH, None, 0, b""

        svc = sa["service_type"]
        tag_len = self._tag_len(svc)
        data_off = sec_off + SDLS_SEC_HDR_BYTES
        if data_off + tag_len + SDLS_TM_FECF_BYTES > len(frame):
            return SDLS_ERR_BAD_SEC_HDR, None, 0, b""

        k_rc, key = self._get_active_sa_key(sa)
        if k_rc != SDLS_OK:
            return k_rc, None, 0, b""

        mac_off = len(frame) - SDLS_TM_FECF_BYTES - tag_len
        prefix = frame[:data_off]
        payload = frame[data_off:mac_off]
        tag = frame[mac_off : mac_off + tag_len]

        if svc == SDLS_SVC_CLEAR:
            pt = payload
        elif svc == SDLS_SVC_ENC:
            nonce = self._make_nonce(sa["iv_prefix"], rx_arsn)
            pt, _ = gcm_seal(key, nonce, b"", payload)
        elif svc == SDLS_SVC_AUTH:
            nonce = self._make_nonce(sa["iv_prefix"], rx_arsn)
            aad = bytes(b & SDLS_TM_ABM[i] if i < 6 else b for i, b in enumerate(prefix + payload))
            if gcm_open(key, nonce, aad, b"", tag) is None:
                self.log_event(SDLS_EID_AUTH_ERR, spi, SDLS_ERR_AUTH_FAILED, raise_alarm=True)
                return SDLS_ERR_AUTH_FAILED, None, 0, b""
            pt = payload
        elif svc == SDLS_SVC_AEAD:
            nonce = self._make_nonce(sa["iv_prefix"], rx_arsn)
            aad = bytes(b & SDLS_TM_ABM[i] if i < 6 else b for i, b in enumerate(prefix))
            opened = gcm_open(key, nonce, aad, payload, tag)
            if opened is None:
                self.log_event(SDLS_EID_AUTH_ERR, spi, SDLS_ERR_AUTH_FAILED, raise_alarm=True)
                return SDLS_ERR_AUTH_FAILED, None, 0, b""
            pt = opened
        else:
            return SDLS_ERR_INVALID_ARG, None, 0, b""

        if sa["arsnw"] > 0:
            delta = (rx_arsn - sa["arsn"]) & 0xFFFFFFFF
            if delta == 0 or delta > sa["arsnw"]:
                self.log_event(SDLS_EID_REPLAY_ERR, spi, SDLS_ERR_REPLAY, raise_alarm=True)
                return SDLS_ERR_REPLAY, None, 0, b""
        sa["arsn"] = rx_arsn
        return SDLS_OK, hdr, spi, pt

    # ---- CCSDS 355.1-B-1 Extended Procedures Dispatcher ----

    def ep_dispatch(self, pdu: bytes, control_spi: int) -> tuple[int, bytes]:
        if len(pdu) < SDLS_EP_HDR_BYTES or len(pdu) > SDLS_EP_MAX_PDU_BYTES:
            return SDLS_ERR_BAD_EP_PDU, b""
        hdr = ep_unpack_hdr(pdu)
        if hdr["pdu_type"] != SDLS_PDU_TYPE_CMD or hdr["user_flag"] != SDLS_PDU_USER_CCSDS or hdr["reserved"] != 0:
            return SDLS_ERR_BAD_EP_PDU, b""
        if (hdr["pdu_len_bits"] & 7) != 0:
            return SDLS_ERR_BAD_EP_PDU, b""
        data_len = hdr["pdu_len_bits"] // 8
        if SDLS_EP_HDR_BYTES + data_len != len(pdu):
            return SDLS_ERR_BAD_EP_PDU, b""
        data = pdu[SDLS_EP_HDR_BYTES:]
        sg, pid, tag_byte = hdr["sg"], hdr["pid"], hdr["tag_byte"]

        if sg == SG_KEY_MGMT:
            return self._ep_key_mgmt(pid, data)
        if sg == SG_SA_MGMT:
            return self._ep_sa_mgmt(pid, tag_byte, data, control_spi)
        if sg == SG_SEC_MON_CTRL:
            return self._ep_mc(pid, data)
        return SDLS_ERR_BAD_EP_PDU, b""

    def _ep_key_mgmt(self, pid: int, data: bytes) -> tuple[int, bytes]:
        if pid == PID_OTAR:
            if len(data) < 30 + SDLS_OTAR_KEY_BLOCK_BYTES:
                return SDLS_ERR_BAD_EP_PDU, b""
            ct_len = len(data) - 30
            if ct_len % SDLS_OTAR_KEY_BLOCK_BYTES != 0:
                return SDLS_ERR_BAD_EP_PDU, b""
            k_cnt = ct_len // SDLS_OTAR_KEY_BLOCK_BYTES
            if not (1 <= k_cnt <= SDLS_OTAR_MAX_KEYS):
                return SDLS_ERR_BAD_EP_PDU, b""
            mkid = (data[0] << 8) | data[1]
            iv = data[2:14]
            ct = data[14 : 14 + ct_len]
            tag = data[14 + ct_len :]
            if not (0 <= mkid < SDLS_MAX_KEYS):
                self.log_event(SDLS_EID_MKID_INVALID, mkid, SDLS_ERR_KEY_NOT_FOUND, raise_alarm=True)
                return SDLS_ERR_KEY_NOT_FOUND, b""
            mk = self.keys[mkid]
            if mk["key_type"] != KEY_TYPE_MASTER:
                self.log_event(SDLS_EID_MKID_INVALID, mkid, SDLS_ERR_KEY_TYPE, raise_alarm=True)
                return SDLS_ERR_KEY_TYPE, b""
            if mk["key_state"] != KEY_ACTIVE:
                self.log_event(SDLS_EID_MKID_STATE_ERR, mkid, SDLS_ERR_KEY_STATE, raise_alarm=True)
                return SDLS_ERR_KEY_STATE, b""
            pt = gcm_open(mk["key"], iv, b"", ct, tag)
            if pt is None:
                self.log_event(SDLS_EID_AUTH_ERR, mkid, SDLS_ERR_AUTH_FAILED, raise_alarm=True)
                return SDLS_ERR_AUTH_FAILED, b""
            parsed: list[tuple[int, bytes]] = []
            seen: set[int] = set()
            for j in range(k_cnt):
                off = j * SDLS_OTAR_KEY_BLOCK_BYTES
                ekid = (pt[off] << 8) | pt[off + 1]
                kval = pt[off + 2 : off + 34]
                if not (0 <= ekid < SDLS_MAX_KEYS) or ekid in seen:
                    self.log_event(SDLS_EID_OTAR_MK_ERR, ekid, SDLS_ERR_KEY_NOT_FOUND, raise_alarm=True)
                    return SDLS_ERR_KEY_NOT_FOUND, b""
                if self.keys[ekid]["key_type"] != KEY_TYPE_SESSION:
                    self.log_event(SDLS_EID_OTAR_MK_ERR, ekid, SDLS_ERR_KEY_TYPE, raise_alarm=True)
                    return SDLS_ERR_KEY_TYPE, b""
                if self.keys[ekid]["key_state"] == KEY_ACTIVE or self._key_in_use(ekid):
                    self.log_event(SDLS_EID_KEY_TRANSITION_ERR, ekid, SDLS_ERR_KEY_STATE, raise_alarm=True)
                    return SDLS_ERR_KEY_STATE, b""
                seen.add(ekid)
                parsed.append((ekid, kval))
            for ekid, kval in parsed:
                self.keys[ekid]["key"] = kval
                self.keys[ekid]["key_state"] = KEY_PREACTIVE
            return SDLS_OK, b""

        if pid in (PID_KEY_ACTIVATION, PID_KEY_DEACTIVATION, PID_KEY_DESTRUCTION):
            if len(data) == 0 or (len(data) % 2) != 0:
                return SDLS_ERR_BAD_EP_PDU, b""
            k_cnt = len(data) // 2
            if not (1 <= k_cnt <= SDLS_OTAR_MAX_KEYS):
                return SDLS_ERR_BAD_EP_PDU, b""
            kids = [struct.unpack(">H", data[2 * i : 2 * i + 2])[0] for i in range(k_cnt)]
            seen_kids: set[int] = set()
            for kid in kids:
                if not (0 <= kid < SDLS_MAX_KEYS):
                    return SDLS_ERR_KEY_NOT_FOUND, b""
                if kid in seen_kids:
                    return SDLS_ERR_INVALID_ARG, b""
                seen_kids.add(kid)
                entry = self.keys[kid]
                if entry["key_type"] != KEY_TYPE_SESSION:
                    self.log_event(SDLS_EID_MKID_STATE_ERR, kid, SDLS_ERR_KEY_TYPE, raise_alarm=True)
                    return SDLS_ERR_KEY_TYPE, b""
                if pid == PID_KEY_ACTIVATION and entry["key_state"] != KEY_PREACTIVE:
                    self.log_event(SDLS_EID_KEY_TRANSITION_ERR, kid, SDLS_ERR_KEY_STATE)
                    return SDLS_ERR_KEY_STATE, b""
                if pid == PID_KEY_DEACTIVATION:
                    if entry["key_state"] != KEY_ACTIVE or self._key_in_use(kid):
                        self.log_event(SDLS_EID_KEY_TRANSITION_ERR, kid, SDLS_ERR_KEY_STATE)
                        return SDLS_ERR_KEY_STATE, b""
                if pid == PID_KEY_DESTRUCTION:
                    if entry["key_state"] not in (KEY_PREACTIVE, KEY_DEACTIVATED) or self._key_in_use(kid):
                        self.log_event(SDLS_EID_KEY_TRANSITION_ERR, kid, SDLS_ERR_KEY_STATE)
                        return SDLS_ERR_KEY_STATE, b""
            for kid in kids:
                if pid == PID_KEY_ACTIVATION:
                    self.keys[kid]["key_state"] = KEY_ACTIVE
                elif pid == PID_KEY_DEACTIVATION:
                    self.keys[kid]["key_state"] = KEY_DEACTIVATED
                else:
                    self.keys[kid]["key_state"] = KEY_DESTROYED
                    self.keys[kid]["key"] = b"\x00" * 32
            return SDLS_OK, b""

        if pid == PID_KEY_VERIFICATION:
            blk_sz = 2 + SDLS_KEYV_CHALLENGE_BYTES
            if len(data) == 0 or (len(data) % blk_sz) != 0:
                return SDLS_ERR_BAD_EP_PDU, b""
            k_cnt = len(data) // blk_sz
            if not (1 <= k_cnt <= SDLS_KEYV_MAX_KEYS):
                return SDLS_ERR_BAD_EP_PDU, b""
            blocks: list[tuple[int, bytes]] = []
            for idx in range(k_cnt):
                off = idx * blk_sz
                kid = (data[off] << 8) | data[off + 1]
                chal = data[off + 2 : off + blk_sz]
                if not (0 <= kid < SDLS_MAX_KEYS):
                    return SDLS_ERR_KEY_NOT_FOUND, b""
                if self.keys[kid]["key_state"] != KEY_PREACTIVE:
                    return SDLS_ERR_KEY_STATE, b""
                blocks.append((kid, chal))
            if 0xFFFFFFFF - self.verify_ctr < k_cnt:
                return SDLS_ERR_KEYV_EXHAUSTED, b""
            reply_body = bytearray()
            for kid, chal in blocks:
                self.verify_ctr += 1
                iv = SDLS_KEYV_IV_PREFIX_BYTES + struct.pack(">I", self.verify_ctr)
                ct, tag = gcm_seal(self.keys[kid]["key"], iv, b"", chal)
                reply_body.extend(struct.pack(">H", kid) + iv + ct + tag)
            return SDLS_OK, ep_pack_hdr(
                SDLS_PDU_TYPE_REPLY, SDLS_PDU_USER_CCSDS, SG_KEY_MGMT, PID_KEY_VERIFICATION, len(reply_body)
            ) + bytes(reply_body)

        if pid == PID_KEY_INVENTORY:
            if len(data) != 4:
                return SDLS_ERR_BAD_EP_PDU, b""
            k_first, k_last = struct.unpack(">HH", data)
            if k_first > k_last or k_last >= SDLS_MAX_KEYS:
                return SDLS_ERR_KEY_NOT_FOUND, b""
            cnt = k_last - k_first + 1
            body = bytearray(struct.pack(">H", cnt))
            for kid in range(k_first, k_last + 1):
                body.extend(struct.pack(">HB", kid, self.keys[kid]["key_state"]))
            return SDLS_OK, ep_pack_hdr(
                SDLS_PDU_TYPE_REPLY, SDLS_PDU_USER_CCSDS, SG_KEY_MGMT, PID_KEY_INVENTORY, len(body)
            ) + bytes(body)

        return SDLS_ERR_BAD_EP_PDU, b""

    def _ep_sa_mgmt(self, pid: int, tag_byte: int, data: bytes, control_spi: int) -> tuple[int, bytes]:
        if len(data) < 2:
            return SDLS_ERR_BAD_EP_PDU, b""
        spi = (data[0] << 8) | data[1]
        if not (0 <= spi < SDLS_MAX_SAS):
            self.log_event(SDLS_EID_SPI_INVALID, spi, SDLS_ERR_SA_NOT_FOUND)
            return SDLS_ERR_SA_NOT_FOUND, b""
        sa = self.sas[spi]

        if pid == PID_CREATE_SA:
            if len(data) != 11:
                return SDLS_ERR_BAD_EP_PDU, b""
            if spi == control_spi:
                return SDLS_ERR_CONTROL_SA_LOCKED, b""
            if sa["sa_state"] != SA_NONE:
                return SDLS_ERR_SA_STATE, b""
            _, svc, direction, tfvn, scid, vcid, arsnw, rsvd = struct.unpack(">HBBBHBHB", data)
            if (
                svc > SDLS_SVC_AEAD
                or direction not in (SDLS_DIR_TC, SDLS_DIR_TM)
                or tfvn != 0
                or scid > 0x3FF
                or rsvd != 0
            ):
                return SDLS_ERR_INVALID_ARG, b""
            if (
                (direction == SDLS_DIR_TC and vcid > 63)
                or (direction == SDLS_DIR_TM and vcid > 7)
                or arsnw > SDLS_ARSNW_MAX
            ):
                return SDLS_ERR_INVALID_ARG, b""
            sa.update(
                {
                    "sa_state": SA_UNKEYED,
                    "service_type": svc,
                    "lpid": tag_byte,
                    "ekid": 0,
                    "gvcid": {"dir": direction, "tfvn": tfvn, "scid": scid, "vcid": vcid},
                    "iv_prefix": b"\x00" * SDLS_IV_PREFIX_BYTES,
                    "arsn": 0,
                    "arsnw": arsnw,
                }
            )
            return SDLS_OK, b""

        if pid == PID_REKEY_SA:
            if len(data) != 16:
                return SDLS_ERR_BAD_EP_PDU, b""
            if spi == control_spi:
                return SDLS_ERR_CONTROL_SA_LOCKED, b""
            if sa["sa_state"] != SA_UNKEYED:
                return SDLS_ERR_SA_STATE, b""
            ekid = (data[2] << 8) | data[3]
            iv_prefix = data[4:12]
            init_arsn = struct.unpack(">I", data[12:16])[0]
            if sa["service_type"] == SDLS_SVC_CLEAR:
                sa["ekid"] = 0
                sa["iv_prefix"] = b"\x00" * SDLS_IV_PREFIX_BYTES
                sa["arsn"] = init_arsn
                sa["sa_state"] = SA_KEYED
                sa["lpid"] = tag_byte
                return SDLS_OK, b""
            if not (0 <= ekid < SDLS_MAX_KEYS):
                return SDLS_ERR_KEY_NOT_FOUND, b""
            k = self.keys[ekid]
            if k["key_type"] != KEY_TYPE_SESSION:
                return SDLS_ERR_KEY_TYPE, b""
            if k["key_state"] not in (KEY_PREACTIVE, KEY_ACTIVE):
                return SDLS_ERR_KEY_STATE, b""
            if iv_prefix == SDLS_KEYV_IV_PREFIX_BYTES:
                return SDLS_ERR_DUPLICATE_IV, b""
            for other in self.sas:
                if (
                    other["spi"] != spi
                    and other["sa_state"] in (SA_KEYED, SA_OPERATIONAL)
                    and other["service_type"] != SDLS_SVC_CLEAR
                    and other["ekid"] == ekid
                    and other["iv_prefix"] == iv_prefix
                ):
                    return SDLS_ERR_DUPLICATE_IV, b""
            sa["ekid"] = ekid
            sa["iv_prefix"] = iv_prefix
            sa["arsn"] = init_arsn
            sa["sa_state"] = SA_KEYED
            sa["lpid"] = tag_byte
            return SDLS_OK, b""

        if pid == PID_START_SA:
            if len(data) != 6:
                return SDLS_ERR_BAD_EP_PDU, b""
            if spi == control_spi:
                return SDLS_ERR_CONTROL_SA_LOCKED, b""
            if sa["sa_state"] != SA_KEYED:
                self.log_event(SDLS_EID_SA_STATE_ERR, spi, SDLS_ERR_SA_STATE)
                return SDLS_ERR_SA_STATE, b""
            direction = data[2]
            tfvn = data[3]
            packed = (data[4] << 8) | data[5]
            scid = (packed >> 6) & 0x3FF
            vcid = packed & 0x3F
            if direction not in (SDLS_DIR_TC, SDLS_DIR_TM) or tfvn != 0:
                return SDLS_ERR_INVALID_ARG, b""
            if direction == SDLS_DIR_TM and vcid > 7:
                return SDLS_ERR_INVALID_ARG, b""
            if direction != sa["gvcid"]["dir"]:
                return SDLS_ERR_SA_GVCID_MISMATCH, b""
            if sa["service_type"] != SDLS_SVC_CLEAR:
                ekid = sa["ekid"]
                if not (0 <= ekid < SDLS_MAX_KEYS):
                    return SDLS_ERR_KEY_NOT_FOUND, b""
                if self.keys[ekid]["key_type"] != KEY_TYPE_SESSION:
                    return SDLS_ERR_KEY_TYPE, b""
                if self.keys[ekid]["key_state"] != KEY_ACTIVE:
                    return SDLS_ERR_KEY_STATE, b""
            for other in self.sas:
                og = other["gvcid"]
                if (
                    other["spi"] != spi
                    and other["sa_state"] == SA_OPERATIONAL
                    and og["dir"] == direction
                    and og["tfvn"] == tfvn
                    and og["scid"] == scid
                    and og["vcid"] == vcid
                ):
                    self.log_event(SDLS_EID_SA_STATE_ERR, spi, SDLS_ERR_DUPLICATE_GVCID)
                    return SDLS_ERR_DUPLICATE_GVCID, b""
            sa["gvcid"] = {"dir": direction, "tfvn": tfvn, "scid": scid, "vcid": vcid}
            sa["sa_state"] = SA_OPERATIONAL
            sa["lpid"] = tag_byte
            return SDLS_OK, b""

        if pid == PID_STOP_SA:
            if len(data) != 2:
                return SDLS_ERR_BAD_EP_PDU, b""
            if spi == control_spi:
                return SDLS_ERR_CONTROL_SA_LOCKED, b""
            if sa["sa_state"] != SA_OPERATIONAL:
                return SDLS_ERR_SA_STATE, b""
            sa["sa_state"] = SA_KEYED
            sa["lpid"] = tag_byte
            return SDLS_OK, b""

        if pid == PID_EXPIRE_SA:
            if len(data) != 2:
                return SDLS_ERR_BAD_EP_PDU, b""
            if spi == control_spi:
                return SDLS_ERR_CONTROL_SA_LOCKED, b""
            if sa["sa_state"] != SA_KEYED:
                return SDLS_ERR_SA_STATE, b""
            sa["sa_state"] = SA_EXPIRED
            sa["ekid"] = 0
            sa["iv_prefix"] = b"\x00" * SDLS_IV_PREFIX_BYTES
            sa["lpid"] = tag_byte
            return SDLS_OK, b""

        if pid == PID_DELETE_SA:
            if len(data) != 2:
                return SDLS_ERR_BAD_EP_PDU, b""
            if spi == control_spi:
                return SDLS_ERR_CONTROL_SA_LOCKED, b""
            if sa["sa_state"] not in (SA_UNKEYED, SA_EXPIRED):
                return SDLS_ERR_SA_STATE, b""
            sa.update(
                {
                    "sa_state": SA_NONE,
                    "service_type": SDLS_SVC_CLEAR,
                    "lpid": tag_byte,
                    "ekid": 0,
                    "gvcid": {"dir": SDLS_DIR_TC, "tfvn": 0, "scid": 0, "vcid": 0},
                    "iv_prefix": b"\x00" * SDLS_IV_PREFIX_BYTES,
                    "arsn": 0,
                    "arsnw": 0,
                }
            )
            return SDLS_OK, b""

        if pid == PID_SET_ARSN:
            if len(data) != 6:
                return SDLS_ERR_BAD_EP_PDU, b""
            if spi == control_spi:
                return SDLS_ERR_CONTROL_SA_LOCKED, b""
            if sa["sa_state"] != SA_KEYED:
                return SDLS_ERR_SA_STATE, b""
            new_arsn = struct.unpack(">I", data[2:6])[0]
            if new_arsn <= sa["arsn"]:
                return SDLS_ERR_INVALID_ARG, b""
            sa["arsn"] = new_arsn
            sa["lpid"] = tag_byte
            return SDLS_OK, b""

        if pid == PID_SET_ARSNW:
            if len(data) != 4:
                return SDLS_ERR_BAD_EP_PDU, b""
            if spi == control_spi:
                return SDLS_ERR_CONTROL_SA_LOCKED, b""
            if sa["sa_state"] == SA_NONE:
                return SDLS_ERR_SA_STATE, b""
            new_w = (data[2] << 8) | data[3]
            if new_w > SDLS_ARSNW_MAX:
                return SDLS_ERR_INVALID_ARG, b""
            sa["arsnw"] = new_w
            sa["lpid"] = tag_byte
            return SDLS_OK, b""

        if pid == PID_READ_ARSN:
            if len(data) != 2:
                return SDLS_ERR_BAD_EP_PDU, b""
            if sa["sa_state"] == SA_NONE:
                return SDLS_ERR_SA_STATE, b""
            body = struct.pack(">HI", spi, sa["arsn"])
            return SDLS_OK, ep_pack_hdr(
                SDLS_PDU_TYPE_REPLY, SDLS_PDU_USER_CCSDS, SG_SA_MGMT, PID_READ_ARSN, len(body)
            ) + body

        if pid == PID_SA_STATUS:
            if len(data) != 2:
                return SDLS_ERR_BAD_EP_PDU, b""
            body = struct.pack(">HBB", spi, sa["sa_state"], sa["lpid"])
            return SDLS_OK, ep_pack_hdr(
                SDLS_PDU_TYPE_REPLY, SDLS_PDU_USER_CCSDS, SG_SA_MGMT, PID_SA_STATUS, len(body)
            ) + body

        return SDLS_ERR_BAD_EP_PDU, b""

    def _ep_mc(self, pid: int, data: bytes) -> tuple[int, bytes]:
        if len(data) != 0:
            return SDLS_ERR_BAD_EP_PDU, b""
        if pid == PID_PING:
            return SDLS_OK, ep_pack_hdr(SDLS_PDU_TYPE_REPLY, SDLS_PDU_USER_CCSDS, SG_SEC_MON_CTRL, PID_PING, 0)
        if pid == PID_LOG_STATUS:
            rem = SDLS_MAX_LOG_ENTRIES - len(self.log)
            body = struct.pack(">HH", self.total_events, rem)
            return SDLS_OK, ep_pack_hdr(
                SDLS_PDU_TYPE_REPLY, SDLS_PDU_USER_CCSDS, SG_SEC_MON_CTRL, PID_LOG_STATUS, len(body)
            ) + body
        if pid == PID_DUMP_LOG:
            dump_body = bytearray()
            for entry in self.log:
                dump_body.extend(struct.pack(">BHi", entry["event_id"], entry["spi_or_kid"], entry["error_code"]))
            return SDLS_OK, ep_pack_hdr(
                SDLS_PDU_TYPE_REPLY, SDLS_PDU_USER_CCSDS, SG_SEC_MON_CTRL, PID_DUMP_LOG, len(dump_body)
            ) + bytes(dump_body)
        if pid == PID_ERASE_LOG:
            self.log.clear()
            self.total_events = 0
            body = struct.pack(">HH", 0, SDLS_MAX_LOG_ENTRIES)
            return SDLS_OK, ep_pack_hdr(
                SDLS_PDU_TYPE_REPLY, SDLS_PDU_USER_CCSDS, SG_SEC_MON_CTRL, PID_ERASE_LOG, len(body)
            ) + body
        if pid == PID_SELF_TEST:
            # Deterministic AES-256-GCM known-answer self-test (all-zero key, IV, empty PT)
            _, tag = gcm_seal(b"\x00" * 32, b"\x00" * 12, b"", b"")
            ok = tag.hex() == "530f8afbc74536b9a963b4f1c4cb738b"
            self.self_test_ok = SDLS_ST_OK if ok else SDLS_ST_NOK
            body = bytes([self.self_test_ok])
            return SDLS_OK, ep_pack_hdr(
                SDLS_PDU_TYPE_REPLY, SDLS_PDU_USER_CCSDS, SG_SEC_MON_CTRL, PID_SELF_TEST, 1
            ) + body
        if pid == PID_ALARM_FLAG:
            self.alarm_flag = 0
            return SDLS_OK, b""
        return SDLS_ERR_BAD_EP_PDU, b""


# ---------------------------------------------------------------------------
# Manifest Provenance, Sibling Pinning, Upstream Oracle & 24-Vector Evaluator
# ---------------------------------------------------------------------------


def verify_cryptolib_fixtures(manifest: dict[str, Any]) -> dict[str, Any]:
    """Verify verbatim upstream nasa/CryptoLib unit-test vectors with pure-Python AES-256-GCM."""
    fixtures = manifest["upstream_sources"]["nasa_cryptolib"]["verified_test_fixtures"]

    # 1. OTAR_0_140_142
    otar = fixtures["OTAR_0_140_142"]
    mk = bytes.fromhex(otar["master_key_hex"])
    iv = bytes.fromhex(otar["iv_hex"])
    ct = bytes.fromhex(otar["ciphertext_hex"])
    tag = bytes.fromhex(otar["tag_hex"])
    pt = gcm_open(mk, iv, b"", ct, tag)
    if pt is None:
        raise RuntimeError("Upstream CryptoLib OTAR_0_140_142 GCM decryption failed")
    for idx, exp in enumerate(otar["decrypted_keys"]):
        off = idx * 34
        got_kid = (pt[off] << 8) | pt[off + 1]
        got_val = pt[off + 2 : off + 34].hex()
        if got_kid != exp["kid"] or got_val != exp["key_hex"]:
            raise RuntimeError(f"Upstream CryptoLib OTAR_0_140_142 key[{idx}] mismatch")

    # 2. VERIFY_132_134
    keyv = fixtures["VERIFY_132_134"]
    for idx, blk in enumerate(keyv["challenges"]):
        k = bytes.fromhex(blk["key_hex"])
        iv_b = bytes.fromhex(blk["iv_hex"])
        chal = bytes.fromhex(blk["challenge_hex"])
        ct_b, tag_b = gcm_seal(k, iv_b, b"", chal)
        if (ct_b + tag_b).hex() != blk["expected_ct_plus_tag_hex"]:
            raise RuntimeError(f"Upstream CryptoLib VERIFY_132_134 block {idx} mismatch")

    return {"otar_keys_verified": len(otar["decrypted_keys"]), "keyv_blocks_verified": len(keyv["challenges"])}


def _setup_ctx_from_spec(spec: dict[str, Any]) -> SdlsContext:
    ctx = SdlsContext()
    ctx.verify_ctr = int(spec.get("verify_ctr", 0))
    for k in spec.get("keys", []):
        ctx.install_key(int(k["kid"]), bytes.fromhex(k["key_hex"]), int(k["key_type"]), int(k["key_state"]))
    for s in spec.get("sas", []):
        spi = int(s["spi"])
        ctx.sas[spi] = {
            "spi": spi,
            "sa_state": int(s["sa_state"]),
            "service_type": int(s["service_type"]),
            "lpid": int(s.get("lpid", 0)),
            "ekid": int(s.get("ekid", 0)),
            "gvcid": dict(s["gvcid"]),
            "iv_prefix": bytes.fromhex(s["iv_prefix_hex"]),
            "arsn": int(s["arsn"]),
            "arsnw": int(s["arsnw"]),
        }
    return ctx


def _eval_tc_vectors(vecs: list[dict[str, Any]]) -> int:
    passed = 0
    for v in vecs:
        tx = _setup_ctx_from_spec(v["setup"])
        rx = tx.clone()
        kind = v["kind"]
        if kind in ("aead_roundtrip", "clear_roundtrip", "enc_roundtrip"):
            plain = bytes.fromhex(v["plain_frame_hex"])
            rc, prot = tx.tc_apply_security(plain)
            if rc != SDLS_OK or prot.hex() != v["protected_frame_hex"]:
                raise RuntimeError(f"{v['id']}: TC ApplySecurity mismatch (rc={rc})")
            rc2, hdr, spi, pt = rx.tc_process_security(prot)
            if rc2 != SDLS_OK or spi != v["expected_spi"] or pt != plain[5:]:
                raise RuntimeError(f"{v['id']}: TC ProcessSecurity mismatch (rc={rc2})")
            if hdr is None or hdr["frame_len"] + 1 != len(prot):
                raise RuntimeError(f"{v['id']}: TC header mismatch")
            if tx.sas[spi]["arsn"] != v["expected_arsn_after"] or rx.sas[spi]["arsn"] != v["expected_arsn_after"]:
                raise RuntimeError(f"{v['id']}: TC ARSN update mismatch")
        elif kind == "auth_roundtrip_and_forged_tag":
            plain = bytes.fromhex(v["plain_frame_hex"])
            rx_tamper = rx.clone()
            rc, prot = tx.tc_apply_security(plain)
            if rc != SDLS_OK or prot.hex() != v["protected_frame_hex"]:
                raise RuntimeError(f"{v['id']}: TC AUTH ApplySecurity mismatch (rc={rc})")
            rc2, hdr, spi, pt = rx.tc_process_security(prot)
            if rc2 != SDLS_OK or spi != v["expected_spi"] or pt != plain[5:]:
                raise RuntimeError(f"{v['id']}: TC AUTH ProcessSecurity mismatch (rc={rc2})")
            if hdr is None or hdr["frame_len"] + 1 != len(prot):
                raise RuntimeError(f"{v['id']}: TC AUTH header mismatch")
            if tx.sas[spi]["arsn"] != v["expected_arsn_after"] or rx.sas[spi]["arsn"] != v["expected_arsn_after"]:
                raise RuntimeError(f"{v['id']}: TC AUTH ARSN update mismatch")
            tampered = bytes.fromhex(v["tampered_frame_hex"])
            arsn_before = rx_tamper.sas[spi]["arsn"]
            rc_t, _, _, pt_t = rx_tamper.tc_process_security(tampered)
            if rc_t != int(v["expected_tampered_rc"]) or pt_t != b"" or rx_tamper.sas[spi]["arsn"] != arsn_before:
                raise RuntimeError(f"{v['id']}: TC AUTH forged-tag check failed (rc={rc_t})")
        elif kind == "ctrl_cmd_reject":
            plain = bytes.fromhex(v["plain_frame_hex"])
            sec = bytes.fromhex(v["sec_frame_hex"])
            exp_rc = int(v["expected_rc"])
            rc1, out1 = tx.tc_apply_security(plain)
            if rc1 != exp_rc or out1 != b"":
                raise RuntimeError(f"{v['id']}: TC Type-C ApplySecurity expected rc={exp_rc}, got {rc1}")
            rc2, _, _, pt2 = rx.tc_process_security(sec)
            if rc2 != exp_rc or pt2 != b"":
                raise RuntimeError(f"{v['id']}: TC Type-C ProcessSecurity expected rc={exp_rc}, got {rc2}")
        elif kind == "forged_tag":
            prot = bytes.fromhex(v["tampered_frame_hex"])
            spi = v["spi"]
            arsn_before = rx.sas[spi]["arsn"]
            rc, _, _, pt = rx.tc_process_security(prot)
            if rc != v["expected_rc"] or pt != b"" or rx.sas[spi]["arsn"] != arsn_before:
                raise RuntimeError(f"{v['id']}: TC forged-tag check failed (rc={rc})")
        elif kind == "replay_and_stale":
            prot = bytes.fromhex(v["valid_frame_hex"])
            spi = v["spi"]
            rc1, _, _, _ = rx.tc_process_security(prot)
            if rc1 != SDLS_OK:
                raise RuntimeError(f"{v['id']}: first valid frame rejected ({rc1})")
            arsn_after_1 = rx.sas[spi]["arsn"]
            rc2, _, _, pt2 = rx.tc_process_security(prot)
            if rc2 != SDLS_ERR_REPLAY or pt2 != b"" or rx.sas[spi]["arsn"] != arsn_after_1:
                raise RuntimeError(f"{v['id']}: replayed frame not rejected ({rc2})")
            stale = bytes.fromhex(v["stale_frame_hex"])
            rc3, _, _, pt3 = rx.tc_process_security(stale)
            if rc3 != SDLS_ERR_REPLAY or pt3 != b"" or rx.sas[spi]["arsn"] != arsn_after_1:
                raise RuntimeError(f"{v['id']}: stale frame not rejected ({rc3})")
        else:
            raise RuntimeError(f"Unknown tc_apply_process kind: {kind}")
        passed += 1
    return passed


def _eval_tm_vectors(vecs: list[dict[str, Any]]) -> int:
    passed = 0
    for v in vecs:
        tx = _setup_ctx_from_spec(v["setup"])
        rx = tx.clone()
        kind = v["kind"]
        if kind == "aead_roundtrip_mcfc_mutable":
            payload = bytes.fromhex(v["payload_hex"])
            rc, frame = tx.tm_apply_security(v["tm_hdr"], b"", payload)
            if rc != SDLS_OK or frame.hex() != v["protected_frame_hex"]:
                raise RuntimeError(f"{v['id']}: TM ApplySecurity mismatch (rc={rc})")
            # Mutate MCFC (byte 2) and recompute FECF; TM AAD mask byte 2 == 0x00 must still authenticate!
            mut = bytearray(frame)
            mut[2] = (mut[2] + 7) & 0xFF
            new_fecf = crc16_ccitt(bytes(mut[:-2]))
            mut[-2] = (new_fecf >> 8) & 0xFF
            mut[-1] = new_fecf & 0xFF
            if bytes(mut).hex() != v["mcfc_mutated_frame_hex"]:
                raise RuntimeError(f"{v['id']}: TM MCFC-mutated frame mismatch")
            rc2, _, spi, pt = rx.tm_process_security(bytes(mut))
            if rc2 != SDLS_OK or spi != v["expected_spi"] or pt != payload:
                raise RuntimeError(f"{v['id']}: TM ProcessSecurity failed on MCFC-mutated frame (rc={rc2})")
        elif kind in ("forged_tag", "bad_fecf"):
            frame = bytes.fromhex(v["tampered_frame_hex"])
            spi = v["spi"]
            arsn_before = rx.sas[spi]["arsn"]
            rc, _, _, pt = rx.tm_process_security(frame)
            if rc != v["expected_rc"] or pt != b"" or rx.sas[spi]["arsn"] != arsn_before:
                raise RuntimeError(f"{v['id']}: TM negative vector failed (rc={rc}, exp={v['expected_rc']})")
        elif kind == "arsn_wraparound":
            spi = int(v["spi"])
            prev_frame = b""
            for step in v["tx_steps"]:
                payload = bytes.fromhex(step["payload_hex"])
                rc, frame = tx.tm_apply_security(step["tm_hdr"], b"", payload)
                if rc != SDLS_OK or frame.hex() != step["protected_frame_hex"]:
                    raise RuntimeError(f"{v['id']}: wraparound TX mismatch at arsn={step['expected_arsn']:#x}")
                rc2, _, got_spi, pt = rx.tm_process_security(frame)
                if rc2 != SDLS_OK or got_spi != spi or pt != payload or rx.sas[spi]["arsn"] != step["expected_arsn"]:
                    raise RuntimeError(f"{v['id']}: wraparound RX mismatch at arsn={step['expected_arsn']:#x}")
                prev_frame = frame
            # TX at UINT32_MAX must fail closed with SDLS_ERR_ARSN_EXHAUSTED (F-02)
            exh = v["exhausted_step"]
            rc_exh, frame_exh = tx.tm_apply_security(exh["tm_hdr"], b"", bytes.fromhex(exh["payload_hex"]))
            if rc_exh != int(exh["expected_tx_rc"]) or frame_exh != b"" or tx.sas[spi]["arsn"] != 0xFFFFFFFF:
                raise RuntimeError(f"{v['id']}: TX ARSN exhaustion not rejected (rc={rc_exh})")
            # RX retains wrap-safe mod-2^32 acceptance (0xFFFFFFFF -> 0x00000000)
            wrap = v["rx_wrap_step"]
            wrap_frame = bytes.fromhex(wrap["protected_frame_hex"])
            wrap_payload = bytes.fromhex(wrap["payload_hex"])
            rc_w, _, got_spi, pt_w = rx.tm_process_security(wrap_frame)
            if (
                rc_w != SDLS_OK
                or got_spi != spi
                or pt_w != wrap_payload
                or rx.sas[spi]["arsn"] != wrap["expected_arsn"]
            ):
                raise RuntimeError(f"{v['id']}: RX wraparound acceptance failed (rc={rc_w})")
            # Replay 0x00000000 and stale 0xFFFFFFFF must both fail closed
            if rx.tm_process_security(wrap_frame)[0] != SDLS_ERR_REPLAY:
                raise RuntimeError(f"{v['id']}: replay of wrapped ARSN 0x00000000 not rejected")
            if rx.tm_process_security(prev_frame)[0] != SDLS_ERR_REPLAY:
                raise RuntimeError(f"{v['id']}: stale ARSN 0xFFFFFFFF after wraparound not rejected")
        elif kind == "auth_roundtrip_and_forged_tag":
            payload = bytes.fromhex(v["payload_hex"])
            rx_tamper = rx.clone()
            rc, frame = tx.tm_apply_security(v["tm_hdr"], b"", payload)
            if rc != SDLS_OK or frame.hex() != v["protected_frame_hex"]:
                raise RuntimeError(f"{v['id']}: TM AUTH ApplySecurity mismatch (rc={rc})")
            rc2, _, spi, pt = rx.tm_process_security(frame)
            if rc2 != SDLS_OK or spi != int(v["expected_spi"]) or pt != payload:
                raise RuntimeError(f"{v['id']}: TM AUTH ProcessSecurity mismatch (rc={rc2})")
            tampered = bytes.fromhex(v["tampered_frame_hex"])
            arsn_before = rx_tamper.sas[spi]["arsn"]
            rc_t, _, _, pt_t = rx_tamper.tm_process_security(tampered)
            if rc_t != int(v["expected_tampered_rc"]) or pt_t != b"" or rx_tamper.sas[spi]["arsn"] != arsn_before:
                raise RuntimeError(f"{v['id']}: TM AUTH forged-tag check failed (rc={rc_t})")
        elif kind == "enc_roundtrip":
            payload = bytes.fromhex(v["payload_hex"])
            rc, frame = tx.tm_apply_security(v["tm_hdr"], b"", payload)
            if rc != SDLS_OK or frame.hex() != v["protected_frame_hex"]:
                raise RuntimeError(f"{v['id']}: TM ENC ApplySecurity mismatch (rc={rc})")
            rc2, _, spi, pt = rx.tm_process_security(frame)
            if rc2 != SDLS_OK or spi != int(v["expected_spi"]) or pt != payload:
                raise RuntimeError(f"{v['id']}: TM ENC ProcessSecurity mismatch (rc={rc2})")
        elif kind == "valid_sec_hdr_roundtrip":
            sec_hdr = bytes.fromhex(v["sec_hdr_hex"])
            payload = bytes.fromhex(v["payload_hex"])
            rc, frame = tx.tm_apply_security(v["tm_hdr"], sec_hdr, payload)
            if rc != SDLS_OK or frame.hex() != v["protected_frame_hex"]:
                raise RuntimeError(f"{v['id']}: TM SecHdr ApplySecurity mismatch (rc={rc})")
            rc2, hdr_out, spi, pt = rx.tm_process_security(frame)
            if (
                rc2 != SDLS_OK
                or hdr_out is None
                or hdr_out["sec_hdr_flag"] != 1
                or spi != int(v["expected_spi"])
                or pt != payload
            ):
                raise RuntimeError(f"{v['id']}: TM SecHdr ProcessSecurity mismatch (rc={rc2})")
        else:
            raise RuntimeError(f"Unknown tm_apply_process kind: {kind}")
        passed += 1
    return passed


def _eval_cve_vectors(vecs: list[dict[str, Any]]) -> int:
    passed = 0
    for v in vecs:
        ctx = _setup_ctx_from_spec(v["setup"])
        kind = v["kind"]
        if kind == "tc_underflow":
            rc, _, _, pt = ctx.tc_process_security(bytes.fromhex(v["frame_hex"]))
            if rc != v["expected_rc"] or pt != b"":
                raise RuntimeError(f"{v['id']}: expected rc={v['expected_rc']}, got {rc}")
        elif kind == "tm_oversized_sec_hdr":
            for case in v["subcases"]:
                rc, _, _, pt = ctx.tm_process_security(bytes.fromhex(case["frame_hex"]))
                if rc != case["expected_rc"] or pt != b"":
                    raise RuntimeError(f"{v['id']}/{case['name']}: expected rc={case['expected_rc']}, got {rc}")
        elif kind in ("duplicate_gvcid_sa_start", "sa_start_unkeyed"):
            spi = v["target_spi"]
            before_state = ctx.sas[spi]["sa_state"]
            rc, reply = ctx.ep_dispatch(bytes.fromhex(v["ep_pdu_hex"]), control_spi=int(v["control_spi"]))
            if rc != v["expected_rc"] or reply != b"" or ctx.sas[spi]["sa_state"] != before_state:
                raise RuntimeError(f"{v['id']}: expected rc={v['expected_rc']}, got {rc}")
        elif kind == "arsn_exhaustion_and_set_arsn":
            tc_spi = int(v["tc_spi"])
            rc_tc, out_tc = ctx.tc_apply_security(bytes.fromhex(v["tc_plain_frame_hex"]))
            if rc_tc != int(v["expected_tc_rc"]) or out_tc != b"" or ctx.sas[tc_spi]["arsn"] != 0xFFFFFFFF:
                raise RuntimeError(f"{v['id']}: TC ARSN exhaustion mismatch (rc={rc_tc})")
            tm_spi = int(v["tm_spi"])
            rc_tm, out_tm = ctx.tm_apply_security(v["tm_hdr"], b"", bytes.fromhex(v["tm_payload_hex"]))
            if rc_tm != int(v["expected_tm_rc"]) or out_tm != b"" or ctx.sas[tm_spi]["arsn"] != 0xFFFFFFFF:
                raise RuntimeError(f"{v['id']}: TM ARSN exhaustion mismatch (rc={rc_tm})")
            for case in v["set_arsn_cases"]:
                c_ctx = ctx.clone()
                t_spi = int(case["target_spi"])
                arsn_before = c_ctx.sas[t_spi]["arsn"]
                rc_s, rpl_s = c_ctx.ep_dispatch(bytes.fromhex(case["ep_pdu_hex"]), control_spi=int(case["control_spi"]))
                if rc_s != int(case["expected_rc"]) or rpl_s != b"" or c_ctx.sas[t_spi]["arsn"] != arsn_before:
                    raise RuntimeError(f"{v['id']}/{case['name']}: expected rc={case['expected_rc']}, got {rc_s}")
        elif kind == "sa_rekey_iv_guards":
            for case in v["subcases"]:
                c_ctx = ctx.clone()
                t_spi = int(case["target_spi"])
                state_before = c_ctx.sas[t_spi]["sa_state"]
                rc_r, rpl_r = c_ctx.ep_dispatch(bytes.fromhex(case["ep_pdu_hex"]), control_spi=int(case["control_spi"]))
                if rc_r != int(case["expected_rc"]) or rpl_r != b"" or c_ctx.sas[t_spi]["sa_state"] != state_before:
                    raise RuntimeError(f"{v['id']}/{case['name']}: expected rc={case['expected_rc']}, got {rc_r}")
        else:
            raise RuntimeError(f"Unknown cve_regressions kind: {kind}")
        passed += 1
    return passed


def _eval_ep_km_vectors(vecs: list[dict[str, Any]]) -> int:
    passed = 0
    for v in vecs:
        ctx = _setup_ctx_from_spec(v["setup"])
        kind = v["kind"]
        if kind == "otar_preactive":
            rc, reply = ctx.ep_dispatch(bytes.fromhex(v["ep_pdu_hex"]), control_spi=0)
            if rc != SDLS_OK or reply != b"":
                raise RuntimeError(f"{v['id']}: OTAR failed with rc={rc}")
            for exp in v["expected_keys"]:
                k = ctx.keys[int(exp["kid"])]
                if k["key_state"] != KEY_PREACTIVE or k["key"].hex() != exp["key_hex"]:
                    raise RuntimeError(f"{v['id']}: key {exp['kid']} state/material mismatch")
        elif kind in ("otar_non_master", "otar_forged_tag", "otar_inactive_mkid"):
            before_keys = copy.deepcopy(ctx.keys)
            rc, _ = ctx.ep_dispatch(bytes.fromhex(v["ep_pdu_hex"]), control_spi=0)
            if rc != v["expected_rc"] or ctx.keys != before_keys or ctx.alarm_flag != 1:
                raise RuntimeError(f"{v['id']}: expected fail-closed rc={v['expected_rc']}, got {rc}")
        elif kind == "otar_rollback_and_guards":
            for case in v["subcases"]:
                c_ctx = ctx.clone()
                before_keys = copy.deepcopy(c_ctx.keys)
                rc, rpl = c_ctx.ep_dispatch(bytes.fromhex(case["ep_pdu_hex"]), control_spi=0)
                if rc != int(case["expected_rc"]) or rpl != b"" or c_ctx.keys != before_keys or c_ctx.alarm_flag != 1:
                    raise RuntimeError(f"{v['id']}/{case['name']}: expected rc={case['expected_rc']}, got {rc}")
        elif kind == "keyv_distinct_iv_and_preactive_only":
            seen_ivs: list[bytes] = []
            for step in v["steps"]:
                if "set_verify_ctr" in step:
                    ctx.verify_ctr = int(step["set_verify_ctr"])
                rc, reply = ctx.ep_dispatch(bytes.fromhex(step["ep_pdu_hex"]), control_spi=0)
                if rc != int(step["expected_rc"]) or reply.hex() != step["expected_reply_hex"]:
                    raise RuntimeError(
                        f"{v['id']}/{step['name']}: expected rc={step['expected_rc']}, got rc={rc}, reply={reply.hex()}"
                    )
                if ctx.verify_ctr != int(step["expected_verify_ctr"]):
                    raise RuntimeError(
                        f"{v['id']}/{step['name']}: verify_ctr={ctx.verify_ctr}, expected {step['expected_verify_ctr']}"
                    )
                if step.get("collect_iv"):
                    seen_ivs.append(reply[6:18])
            if len(seen_ivs) != 2 or seen_ivs[0] == seen_ivs[1]:
                raise RuntimeError(f"{v['id']}: repeated KeyVerification calls reused IV")
        elif kind == "key_in_use_and_dup_kid":
            for case in v["subcases"]:
                c_ctx = ctx.clone()
                before_keys = copy.deepcopy(c_ctx.keys)
                rc, rpl = c_ctx.ep_dispatch(bytes.fromhex(case["ep_pdu_hex"]), control_spi=0)
                if rc != int(case["expected_rc"]) or rpl != b"" or c_ctx.keys != before_keys:
                    raise RuntimeError(f"{v['id']}/{case['name']}: expected rc={case['expected_rc']}, got {rc}")
        elif kind == "key_lifecycle":
            for step in v["steps"]:
                rc, reply = ctx.ep_dispatch(bytes.fromhex(step["ep_pdu_hex"]), control_spi=0)
                if rc != SDLS_OK or reply.hex() != step["expected_reply_hex"]:
                    raise RuntimeError(f"{v['id']}/{step['name']}: rc={rc}, reply={reply.hex()}")
                k = ctx.keys[int(step["check_kid"])]
                if k["key_state"] != int(step["expected_state"]):
                    raise RuntimeError(f"{v['id']}/{step['name']}: state mismatch")
                if step.get("expect_zeroized") and k["key"] != b"\x00" * 32:
                    raise RuntimeError(f"{v['id']}/{step['name']}: destroyed key was not zeroized")
        else:
            raise RuntimeError(f"Unknown sdls_ep_key_mgmt kind: {kind}")
        passed += 1
    return passed


def _eval_ep_samc_vectors(vecs: list[dict[str, Any]]) -> int:
    passed = 0
    for v in vecs:
        ctx = _setup_ctx_from_spec(v["setup"])
        kind = v["kind"]
        if kind in ("sa_lifecycle", "set_arsn_arsnw", "sa_status"):
            for step in v["steps"]:
                rc, reply = ctx.ep_dispatch(bytes.fromhex(step["ep_pdu_hex"]), control_spi=int(v["control_spi"]))
                if rc != SDLS_OK or reply.hex() != step["expected_reply_hex"]:
                    raise RuntimeError(f"{v['id']}/{step['name']}: rc={rc}, reply={reply.hex()}")
                if "check_spi" in step:
                    sa = ctx.sas[int(step["check_spi"])]
                    if "expected_state" in step and sa["sa_state"] != int(step["expected_state"]):
                        raise RuntimeError(f"{v['id']}/{step['name']}: SA state mismatch")
                    if "expected_lpid" in step and sa["lpid"] != int(step["expected_lpid"]):
                        raise RuntimeError(f"{v['id']}/{step['name']}: SA lpid mismatch")
                    if "expected_arsn" in step and sa["arsn"] != int(step["expected_arsn"]):
                        raise RuntimeError(f"{v['id']}/{step['name']}: SA arsn mismatch")
                    if "expected_arsnw" in step and sa["arsnw"] != int(step["expected_arsnw"]):
                        raise RuntimeError(f"{v['id']}/{step['name']}: SA arsnw mismatch")
        elif kind == "mc_suite":
            for step in v["steps"]:
                if step["op"] == "ep":
                    rc, reply = ctx.ep_dispatch(bytes.fromhex(step["ep_pdu_hex"]), control_spi=0)
                    if rc != int(step["expected_rc"]) or reply.hex() != step["expected_reply_hex"]:
                        raise RuntimeError(f"{v['id']}/{step['name']}: rc={rc}, reply={reply.hex()}")
                elif step["op"] == "trigger_bad_tc":
                    rc, _, _, _ = ctx.tc_process_security(bytes.fromhex(step["frame_hex"]))
                    if rc != int(step["expected_rc"]):
                        raise RuntimeError(f"{v['id']}/{step['name']}: trigger rc={rc}")
                else:
                    raise RuntimeError(f"Unknown mc_suite op: {step['op']}")
        elif kind == "sa_clear_rekey_and_start_guards":
            clr = v["clear_rekey"]
            rc, rpl = ctx.ep_dispatch(bytes.fromhex(clr["ep_pdu_hex"]), control_spi=int(v["control_spi"]))
            spi = int(clr["check_spi"])
            sa = ctx.sas[spi]
            if (
                rc != SDLS_OK
                or rpl != b""
                or sa["sa_state"] != int(clr["expected_state"])
                or sa["ekid"] != int(clr["expected_ekid"])
                or sa["iv_prefix"].hex() != clr["expected_iv_prefix_hex"]
                or sa["arsn"] != int(clr["expected_arsn"])
            ):
                raise RuntimeError(f"{v['id']}/clear_rekey: mismatch (rc={rc})")
            for case in v["start_reject_cases"]:
                c_ctx = ctx.clone()
                t_spi = int(case["target_spi"])
                before_state = c_ctx.sas[t_spi]["sa_state"]
                rc_s, rpl_s = c_ctx.ep_dispatch(bytes.fromhex(case["ep_pdu_hex"]), control_spi=int(case["control_spi"]))
                if rc_s != int(case["expected_rc"]) or rpl_s != b"" or c_ctx.sas[t_spi]["sa_state"] != before_state:
                    raise RuntimeError(f"{v['id']}/{case['name']}: expected rc={case['expected_rc']}, got {rc_s}")
        else:
            raise RuntimeError(f"Unknown sdls_ep_sa_mc kind: {kind}")
        passed += 1
    return passed


def _eval_e2e_vectors(vecs: list[dict[str, Any]]) -> int:
    passed = 0
    for v in vecs:
        tx = _setup_ctx_from_spec(v["setup"])
        rx = tx.clone()
        for pdu_hex in v.get("bootstrap_ep_pdus", []):
            p = bytes.fromhex(pdu_hex)
            if tx.ep_dispatch(p, control_spi=0)[0] != SDLS_OK or rx.ep_dispatch(p, control_spi=0)[0] != SDLS_OK:
                raise RuntimeError(f"{v['id']}: bootstrap EP PDU failed")

        kind = v["kind"]
        if kind == "otar_cadu_16err_rx":
            spp_pkt = spp_pack_hdr(v["spp_hdr"]) + bytes.fromhex(v["spp_payload_hex"])
            tm_payload = spp_pkt + b"\x00" * (193 - len(spp_pkt))
            rc_tx, tm_frame = tx.tm_apply_security(v["tm_hdr"], b"", tm_payload)
            if rc_tx != SDLS_OK or tm_frame.hex() != v["tm_frame_hex"]:
                raise RuntimeError(f"{v['id']}: E2E TM ApplySecurity mismatch")
            cadu = cadu_tx_tm223(tm_frame)
            if cadu.hex() != v["cadu_hex"]:
                raise RuntimeError(f"{v['id']}: E2E CADU TX mismatch")
            rx_cadu = bytes.fromhex(v["corrupted_cadu_hex"])
            err_cnt, rx_tm = cadu_rx_tm223(rx_cadu)
            if err_cnt != int(v["expected_rs_errors"]) or rx_tm != tm_frame:
                raise RuntimeError(f"{v['id']}: E2E CADU RX mismatch (err_cnt={err_cnt})")
            rc_rx, _, spi, pt = rx.tm_process_security(rx_tm)
            if rc_rx != SDLS_OK or spi != int(v["expected_spi"]) or pt[: len(spp_pkt)] != spp_pkt:
                raise RuntimeError(f"{v['id']}: E2E TM ProcessSecurity mismatch (rc={rc_rx})")
            if spp_unpack_hdr(pt[:6]) != v["spp_hdr"]:
                raise RuntimeError(f"{v['id']}: E2E recovered SPP header mismatch")
        elif kind == "cadu_17err_reject":
            err_cnt, _ = cadu_rx_tm223(bytes.fromhex(v["corrupted_cadu_hex"]))
            if err_cnt != -1:
                raise RuntimeError(f"{v['id']}: 17-error CADU unexpectedly decoded ({err_cnt})")
        elif kind == "replayed_cadu_reject":
            cadu = bytes.fromhex(v["cadu_hex"])
            spi = int(v["spi"])
            err1, tm1 = cadu_rx_tm223(cadu)
            if err1 != 0 or rx.tm_process_security(tm1)[0] != SDLS_OK:
                raise RuntimeError(f"{v['id']}: first CADU should succeed")
            arsn_after = rx.sas[spi]["arsn"]
            err2, tm2 = cadu_rx_tm223(cadu)
            if err2 != 0:
                raise RuntimeError(f"{v['id']}: CADU decode failed on replay")
            rc2, _, _, pt2 = rx.tm_process_security(tm2)
            if rc2 != SDLS_ERR_REPLAY or pt2 != b"" or rx.sas[spi]["arsn"] != arsn_after:
                raise RuntimeError(f"{v['id']}: replayed CADU not rejected ({rc2})")
        elif kind == "forged_tag_cadu_reject":
            cadu = bytes.fromhex(v["forged_cadu_hex"])
            spi = int(v["spi"])
            arsn_before = rx.sas[spi]["arsn"]
            err_cnt, tm_frame = cadu_rx_tm223(cadu)
            if err_cnt != 0:
                raise RuntimeError(f"{v['id']}: forged-tag CADU should pass RS+FECF cleanly")
            rc, _, _, pt = rx.tm_process_security(tm_frame)
            if rc != SDLS_ERR_AUTH_FAILED or pt != b"" or rx.sas[spi]["arsn"] != arsn_before:
                raise RuntimeError(f"{v['id']}: forged-tag CADU not rejected ({rc})")
        else:
            raise RuntimeError(f"Unknown e2e_protected_link kind: {kind}")
        passed += 1
    return passed


def verify_manifest_and_vectors(case_dir: pathlib.Path) -> dict[str, Any]:
    repo_root = case_dir.parent
    manifest_path = case_dir / "reference" / "CCSDS_355_CRYPTOLIB_MANIFEST.json"
    if not manifest_path.is_file():
        raise RuntimeError(f"Missing {manifest_path}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    # 1. Verify nasa/CryptoLib provenance pin
    clib = manifest["upstream_sources"]["nasa_cryptolib"]
    if clib.get("commit_sha") != EXPECTED_CRYPTOLIB_COMMIT:
        raise RuntimeError(f"Unexpected nasa/CryptoLib commit: {clib.get('commit_sha')}")
    for rel, meta in clib["pinned_files"].items():
        if not isinstance(meta.get("sha256"), str) or len(meta["sha256"]) != 64:
            raise RuntimeError(f"Invalid SHA-256 for pinned CryptoLib file {rel}")
        if not isinstance(meta.get("bytes"), int) or meta["bytes"] <= 0:
            raise RuntimeError(f"Invalid byte size for pinned CryptoLib file {rel}")

    fixture_info = verify_cryptolib_fixtures(manifest)

    # 2. Verify all 40 linked read-only sibling files in aes256-gcm & ccsds-rs255
    linked = manifest["linked_sibling_files"]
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

    # 3. Verify all curated vectors across 6 protocol groups
    vectors = manifest["vectors"]
    expected_groups = (
        ("tc_apply_process", _eval_tc_vectors),
        ("tm_apply_process", _eval_tm_vectors),
        ("cve_regressions", _eval_cve_vectors),
        ("sdls_ep_key_mgmt", _eval_ep_km_vectors),
        ("sdls_ep_sa_mc", _eval_ep_samc_vectors),
        ("e2e_protected_link", _eval_e2e_vectors),
    )
    per_group: dict[str, int] = {}
    total_passed = 0
    for grp, fn in expected_groups:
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
        "cryptolib_commit": EXPECTED_CRYPTOLIB_COMMIT,
        "cryptolib_files_pinned": len(clib["pinned_files"]),
        "cryptolib_fixtures_verified": fixture_info,
        "linked_sibling_files_verified": len(linked),
        "vector_counts": per_group,
        "vectors_passed": total_passed,
    }


# ---------------------------------------------------------------------------
# 4-Way Constant & Hygiene Synchronization
# ---------------------------------------------------------------------------


def _parse_c_define_int(text: str, macro: str) -> int:
    m = re.search(
        rf"^\s*#define\s+{re.escape(macro)}\s+\(?(-?(?:0x[0-9a-fA-F]+|\d+))U?\)?(?=\s|$)",
        text,
        re.MULTILINE,
    )
    if not m:
        raise RuntimeError(f"Could not locate C macro #define {macro}")
    return int(m.group(1), 0)


def _strip_c_comments(text: str) -> str:
    no_block = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", "", no_block)


def verify_types_header_sync(case_dir: pathlib.Path) -> dict[str, Any]:
    hdr_path = case_dir / "c" / "sdls_ep_types.h"
    if not hdr_path.is_file():
        raise RuntimeError(f"Missing {hdr_path}")
    text = hdr_path.read_text(encoding="utf-8")
    code_only = _strip_c_comments(text)
    if '"aes256_gcm_spec.h"' not in code_only or '"ccsds_packet_spec.h"' not in code_only:
        raise RuntimeError('c/sdls_ep_types.h must include "aes256_gcm_spec.h" and "ccsds_packet_spec.h"')
    for macro, exp in LOCKED_C_MACROS.items():
        got = _parse_c_define_int(code_only, macro)
        if got != exp:
            raise RuntimeError(f"c/sdls_ep_types.h {macro}: got {got}, expected {exp}")
    for td in REQUIRED_C_TYPEDEFS:
        if not re.search(rf"\}}\s*{re.escape(td)}\s*;", code_only):
            raise RuntimeError(f"c/sdls_ep_types.h missing typedef {td}")
    if "__uint128_t" in code_only or "__attribute__" in code_only:
        raise RuntimeError("Forbidden non-ISO C99 construct in c/sdls_ep_types.h")
    # Ensure zero bitfields inside struct definitions
    for blk in re.findall(r"typedef\s+struct\s*\{(.*?)\}", code_only, re.DOTALL):
        if re.search(r"\b(?:uint|int)\d+_t\s+\w+\s*:\s*\d+\s*;", blk):
            raise RuntimeError("Bitfield detected in c/sdls_ep_types.h struct definition")
    return {"macros_verified": len(LOCKED_C_MACROS), "typedefs_verified": len(REQUIRED_C_TYPEDEFS)}


def _parse_rocq_const(text: str, name: str) -> int | None:
    m = re.search(rf"Definition\s+{re.escape(name)}\s*(?::\s*Z\s*)?:=\s*\(?(-?(?:0x[0-9a-fA-F]+|\d+))\)?%Z?\.", text)
    if not m:
        m = re.search(rf"Definition\s+{re.escape(name)}\s*(?::\s*Z\s*)?:=\s*\(?(-?(?:0x[0-9a-fA-F]+|\d+))\)?\.", text)
    return int(m.group(1), 0) if m else None


def audit_four_way_sync(case_dir: pathlib.Path) -> dict[str, Any]:
    """Audit Phase 2 C99, closed ACSL (*_spec.h), and Rocq 9.2 (*.v) sync and hygiene."""
    c_dir = case_dir / "c"
    rocq_dir = case_dir / "rocq"
    spec_headers = sorted(c_dir.glob("*_spec.h"))
    c_sources = sorted(c_dir.glob("*.c"))
    v_files = sorted(rocq_dir.glob("*.v"))

    if not spec_headers:
        raise RuntimeError("No ACSL *_spec.h files found in c/")
    if not c_sources:
        raise RuntimeError("No C implementation *.c files found in c/")
    if not v_files:
        raise RuntimeError("No Rocq *.v files found in rocq/")

    # Zero solver caches
    for cache_ext in ("*.lia.cache", "*.nia.cache", "*.nra.cache"):
        found = list(case_dir.rglob(cache_ext))
        if found:
            raise RuntimeError(f"Solver cache file found: {found[0]}")

    # Check ACSL headers: zero axiom/axiomatic blocks, zero __uint128_t
    acsl_blob = ""
    for h in spec_headers:
        txt = h.read_text(encoding="utf-8")
        acsl_blob += "\n" + txt
        if re.search(r"\baxiomatic\b|\baxiom\s+\w+", txt):
            raise RuntimeError(f"Forbidden ACSL axiom/axiomatic block in {h.name}")
        if "__uint128_t" in _strip_c_comments(txt):
            raise RuntimeError(f"Forbidden __uint128_t in {h.name}")

    # Check C sources: pure ISO C99, zero dynamic allocation, zero __uint128_t
    for src in c_sources:
        code_only = _strip_c_comments(src.read_text(encoding="utf-8"))
        if "__uint128_t" in code_only:
            raise RuntimeError(f"Forbidden __uint128_t in {src.name}")
        if re.search(r"\b(?:malloc|calloc|realloc|free)\s*\(", code_only):
            raise RuntimeError(f"Forbidden dynamic allocation in {src.name}")

    # Check Rocq files: zero Admitted, zero Axiom/Parameter/Conjecture, and constant parity
    rocq_blob = ""
    for vf in v_files:
        txt = vf.read_text(encoding="utf-8")
        rocq_blob += "\n" + txt
        if re.search(r"\bAdmitted\.", txt):
            raise RuntimeError(f"Forbidden Admitted in {vf.name}")
        if re.search(r"^\s*(?:Axiom|Parameter|Conjecture)\b", txt, re.MULTILINE):
            raise RuntimeError(f"Forbidden Axiom/Parameter/Conjecture in {vf.name}")

    # Verify ALL locked protocol constants are present & synced in Rocq (fail-closed on None)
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
        "c_sources_checked": len(c_sources),
        "rocq_files_checked": len(v_files),
        "rocq_constants_matched": matched_rocq,
        "zero_axioms_verified": True,
        "zero_admitted_verified": True,
    }


def collect_pin_files(case_dir: pathlib.Path) -> dict[str, dict[str, Any]]:
    entries: dict[str, dict[str, Any]] = {}
    patterns = [
        "reference/CCSDS_355_CRYPTOLIB_MANIFEST.json",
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
    payload = {"schema_version": "1.0", "file_count": len(files), "files": files}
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
        if sha256_file(p) != meta["sha256"]:
            mismatches.append(f"sha_mismatch:{rel}")
    if mismatches:
        raise RuntimeError(f"SHA256SUMS verification failed: {mismatches[:10]}")
    return {"verified_files": len(files), "status": "passed"}


def verify_primitives_selftest() -> dict[str, Any]:
    # 1. NIST SP 800-38D Test Case 13 (all-zero AES-256-GCM key, 12B zero IV, empty PT/AAD)
    ct, tag = gcm_seal(b"\x00" * 32, b"\x00" * 12, b"", b"")
    if ct != b"" or tag.hex() != "530f8afbc74536b9a963b4f1c4cb738b":
        raise RuntimeError(f"AES-256-GCM TC13 mismatch: {tag.hex()}")
    # 2. CRC-16-CCITT check value "123456789" == 0x29B1
    if crc16_ccitt(b"123456789") != 0x29B1:
        raise RuntimeError("CRC-16-CCITT check value mismatch")
    # 3. CCSDS PRNG first 8 bytes
    prng8 = ccsds_prng_xor(b"\x00" * 8)
    if prng8.hex().upper() != "FF480EC09A0D70BC":
        raise RuntimeError(f"CCSDS PRNG mismatch: {prng8.hex().upper()}")
    return {"aes256_gcm_tc13": "ok", "crc16_ccitt": "0x29B1", "ccsds_prng_first8": "FF480EC09A0D70BC"}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="4-way CCSDS 355.0/355.1 SDLS-EP sync auditor and independent pure-Python evaluator."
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
        f"[spec-sync] PASSED ({mode_str}): CryptoLib={manifest_info['cryptolib_commit'][:8]}, "
        f"sibling_pins={manifest_info['linked_sibling_files_verified']}/{EXPECTED_LINKED_SIBLING_FILES}, "
        f"macros={types_info['macros_verified']}, "
        f"vectors={manifest_info['vectors_passed']}/{EXPECTED_TOTAL_VECTORS}."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
