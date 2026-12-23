/*
 * sdls_ep_types.h -- Locked ISO C99 types, bounded constants, and wire-format
 * contracts for Case Study #9: CCSDS 355.0-B-2 Space Data Link Security (SDLS)
 * + CCSDS 355.1-B-1 Extended Procedures (SDLS-EP) over Case Study #8
 * (AES-256-GCM) and Case Study #7 (CCSDS 131/132/133 RS(255,223) CADU).
 *
 * Clean-room ISO C99 ONLY:
 *   - Zero __uint128_t, zero dynamic allocation, zero pointer-aliasing casts,
 *     zero bitfields, zero signed-shift UB.
 *   - Wire constants cross-checked against CCSDS 355.0-B-2, CCSDS 355.1-B-1,
 *     CCSDS 232.0-B-4, CCSDS 132.0-B-3, and nasa/CryptoLib@32a1f536.
 *
 * ============================================================================
 * LOCKED WIRE FORMATS (ALL MULTI-BYTE INTEGERS ARE BIG-ENDIAN)
 * ============================================================================
 *
 * 1. AES-256-GCM 12-Byte Nonce Construction (SP 800-38D / CCSDS 355.0-B-2):
 *      nonce[0..7]  = sa.iv_prefix[0..7]  (8-byte fixed SA nonce salt)
 *      nonce[8]     = (uint8_t)(arsn >> 24)
 *      nonce[9]     = (uint8_t)(arsn >> 16)
 *      nonce[10]    = (uint8_t)(arsn >> 8)
 *      nonce[11]    = (uint8_t)(arsn & 0xFFU)
 *    TX ApplySecurity fails closed with SDLS_ERR_ARSN_EXHAUSTED when
 *    sa.arsn == UINT32_MAX (no TX wraparound), otherwise advances
 *    frame_arsn = sa.arsn + 1U and commits sa.arsn = frame_arsn only upon
 *    success.
 *    RX ProcessSecurity verifies GCM tag FIRST (fail-closed, zeroing plaintext
 *    on error), then checks delta = (uint32_t)(rx_arsn - sa.arsn) satisfies
 *    1U <= delta <= sa.arsnw (mod 2^32 wraparound safe), and commits
 *    sa.arsn = rx_arsn only after BOTH checks pass.
 *
 * 2. CCSDS 232.0-B-4 Section 4.1.2 TC Transfer Frame Primary Header (5 bytes):
 *      Byte 0:
 *        bits 7..6 (mask 0xC0, shift 6): tfvn          (2b: 0 = Version 1)
 *        bit  5    (mask 0x20, shift 5): bypass        (1b: 0 = Type-A, 1 = Type-B)
 *        bit  4    (mask 0x10, shift 4): ctrl_cmd      (1b: 0 = Type-D, 1 = Type-C)
 *        bits 3..2 (mask 0x0C, shift 2): spare         (2b: 0)
 *        bits 1..0 (mask 0x03, shift 0): scid[9:8]     (2b)
 *      Byte 1:
 *        bits 7..0 (mask 0xFF):          scid[7:0]     (8b; total 10b: 0..1023)
 *      Byte 2:
 *        bits 7..2 (mask 0xFC, shift 2): vcid          (6b: 0..63)
 *        bits 1..0 (mask 0x03, shift 0): frame_len[9:8](2b)
 *      Byte 3:
 *        bits 7..0 (mask 0xFF):          frame_len[7:0](8b; total_bytes - 1)
 *      Byte 4:
 *        bits 7..0 (mask 0xFF):          frame_seq_num (8b: 0..255)
 *    Note: Type-C control command frames (ctrl_cmd == 1) are rejected by SDLS
 *    per CCSDS 232.0-B-4 Section 6.3.1.
 *
 * 3. CCSDS 355.0-B-2 TC Protected Frame Layout (max 1024 bytes):
 *      [0..4]                  : TC Primary Header (5B, frame_len = out_len - 1)
 *      [5..6]                  : Security Header SPI (2B BE)
 *      [7..10]                 : Security Header ARSN (4B BE)
 *      [11 .. 11+pt_len-1]     : Payload (CT for AEAD/ENC, PT for CLEAR/AUTH)
 *      [11+pt_len .. +tag-1]   : Security Trailer 16B GCM Tag (AEAD/AUTH only;
 *                                0B for CLEAR/ENC)
 *    TC AAD Mask (CCSDS 355.0-B-2 Section 4.2.3.2):
 *      Bytes 0..4 (TC Primary Header): 0xFF, 0xFF, 0xFF, 0xFF, 0xFF
 *      Bytes 5..10 (Security Header):  0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF
 *      AAD[i] = frame[i] & mask[i]. AEAD AAD length = 11B; AUTH AAD length =
 *      11 + pt_len bytes (with 0xFF mask over payload).
 *
 * 4. CCSDS 132.0-B-3 / 355.0-B-2 TM Protected Frame Layout (223 bytes fixed):
 *      [0..5]                  : TM Primary Header (6B, ccsds_tm_hdr_t, tf_version == 0)
 *      [6 .. 6+sh_len-1]       : Optional TM Secondary Header (0B if sec_hdr_flag == 0;
 *                                if sec_hdr_flag == 1: byte 6 bits 7..6 = shvn == 0,
 *                                bits 5..0 = sh_len - 1 => sh_len in 1..64; rejected
 *                                if shvn != 0 or 6 + sh_len + 6 + tag_len + 2 > frame_len)
 *      [sec_off .. sec_off+1]  : Security Header SPI (2B BE), sec_off = 6 + sh_len
 *      [sec_off+2 .. sec_off+5]: Security Header ARSN (4B BE)
 *      [data_off .. mac_off-1] : Payload (CT for AEAD/ENC, PT for CLEAR/AUTH),
 *                                data_off = sec_off + 6,
 *                                payload_len = frame_len - data_off - tag_len - 2
 *                                (193B for nominal 223B AEAD frame with sh_len == 0)
 *      [mac_off .. 220]        : Security Trailer 16B GCM Tag (AEAD/AUTH only; 0B CLEAR/ENC)
 *      [221..222]              : CRC-16-CCITT FECF (2B BE, poly 0x1021, init 0xFFFF,
 *                                computed over bytes 0..220)
 *    TM AAD Mask (CCSDS 355.0-B-2 Section 4.3.3.2):
 *      Byte 0: 0xFF (TFVN[7:6], SCID[9:4])
 *      Byte 1: 0xFE (SCID[3:0], VCID[3:1]; OCF flag bit 0 masked)
 *      Byte 2: 0x00 (MC Frame Count masked for VC->MC multiplexing)
 *      Byte 3: 0xFF (VC Frame Count)
 *      Byte 4: 0xFF (SecHdrFlag, SyncFlag, PktOrderFlag, SegLenId, FHP[10:8])
 *      Byte 5: 0xFF (FHP[7:0])
 *      Bytes 6 .. data_off-1 (Optional SecHdr + SPI + ARSN): 0xFF
 *      AAD[i] = frame[i] & mask[i]. AEAD AAD length = data_off; AUTH AAD length = mac_off.
 *
 * 5. CCSDS 355.1-B-1 Extended Procedures PDU Header (4 bytes: 2B tag + 2B bit-len):
 *      Byte 0 (Procedure Tag, matching nasa/CryptoLib SDLS_TLV_Hdr_t & SA lpid):
 *        bit  7    (mask 0x80, shift 7): pdu_type  (0 = Command, 1 = Reply)
 *        bit  6    (mask 0x40, shift 6): user_flag (0 = CCSDS Defined, 1 = User)
 *        bits 5..4 (mask 0x30, shift 4): sg        (SG_KEY_MGMT=0, SG_SA_MGMT=1, SG_SEC_MON_CTRL=3)
 *        bits 3..0 (mask 0x0F, shift 0): pid       (PID_* in 0..15)
 *      Byte 1:
 *        bits 7..0: reserved (0x00)
 *      Bytes 2..3:
 *        bits 15..0 (BE): pdu_len_bits (data field length in BITS; must be multiple of 8,
 *                         data_bytes = pdu_len_bits / 8)
 *
 * 6. CCSDS 355.1-B-1 Section 6.2.2 OTAR PDU Payload & Encrypted Key Block Format:
 *      [0..1]                  : mkid (2B BE Master Key ID; must be MASTER + KEY_ACTIVE)
 *      [2..13]                 : iv (12B AES-256-GCM nonce)
 *      [14 .. 14+34*K-1]       : AES-256-GCM ciphertext of K blocks (1 <= K <= SDLS_OTAR_MAX_KEYS),
 *                                each plaintext block = ekid (2B BE, SESSION key) || key (32B)
 *      [14+34*K .. +15]        : 16B AES-256-GCM tag (AAD = empty)
 *    Total OTAR data bytes = 30 + 34*K. Fail-closed: if GCM open fails or any ekid
 *    is out of range / master key / duplicate, ctx->keys[] is untouched.
 *
 * 7. Other EP-PDU Command / Reply Data Formats:
 *      PID_KEY_ACTIVATION (0x02)   : CMD  = K * [kid(2B)] (PREACTIVE -> ACTIVE)
 *      PID_KEY_DEACTIVATION (0x03) : CMD  = K * [kid(2B)] (ACTIVE -> DEACTIVATED)
 *      PID_KEY_DESTRUCTION (0x06)  : CMD  = K * [kid(2B)] (PREACTIVE/DEACTIVATED -> DESTROYED + zero)
 *      PID_KEY_VERIFICATION (0x04) : CMD  = K * [kid(2B) || challenge(16B)] (KEY_PREACTIVE only)
 *                                    RPLY = K * [kid(2B) || iv(12B: fffe000000000000||BE32(ctr)) || ct(16B) || tag(16B)]
 *      PID_KEY_INVENTORY (0x07)    : CMD  = kid_first(2B) || kid_last(2B)
 *                                    RPLY = count(2B) || count * [kid(2B) || key_state(1B)]
 *      PID_CREATE_SA (0x01)        : CMD  = spi(2B) || svc(1B) || dir(1B) || tfvn(1B) ||
 *                                           scid(2B) || vcid(1B) || arsnw(2B) || rsvd(1B) (11B)
 *      PID_REKEY_SA (0x06)         : CMD  = spi(2B) || ekid(2B) || iv_prefix(8B) || arsn(4B) (16B)
 *      PID_START_SA (0x0B)         : CMD  = spi(2B) || dir(1B) || tfvn(1B) || packed_scid10_vcid6(2B) (6B)
 *      PID_STOP_SA (0x0E)          : CMD  = spi(2B) (OPERATIONAL -> KEYED)
 *      PID_EXPIRE_SA (0x09)        : CMD  = spi(2B) (KEYED -> EXPIRED)
 *      PID_DELETE_SA (0x04)        : CMD  = spi(2B) (UNKEYED/EXPIRED -> NONE)
 *      PID_SET_ARSN (0x0A)         : CMD  = spi(2B) || arsn(4B) (6B)
 *      PID_SET_ARSNW (0x05)        : CMD  = spi(2B) || arsnw(2B) (4B)
 *      PID_READ_ARSN (0x00)        : CMD  = spi(2B), RPLY = spi(2B) || arsn(4B) (6B)
 *      PID_SA_STATUS (0x0F)        : CMD  = spi(2B), RPLY = spi(2B) || sa_state(1B) || lpid(1B) (4B)
 *      PID_PING (0x01)             : CMD  = empty, RPLY = empty
 *      PID_LOG_STATUS (0x02)       : CMD  = empty, RPLY = total_events(2B) || remaining_space(2B) (4B)
 *      PID_DUMP_LOG (0x03)         : CMD  = empty, RPLY = log_count * [eid(1B) || id(2B) || err(4B)]
 *      PID_ERASE_LOG (0x04)        : CMD  = empty, RPLY = 0x0000 || BE16(SDLS_MAX_LOG_ENTRIES) (4B)
 *      PID_SELF_TEST (0x05)        : CMD  = empty, RPLY = self_test_ok(1B: 0x00=OK, 0xFF=NOK)
 *      PID_ALARM_FLAG (0x07)       : CMD  = empty (resets alarm_flag = 0)
 */
#ifndef SDLS_EP_TYPES_H
#define SDLS_EP_TYPES_H

#include <stddef.h>
#include <stdint.h>

#include "aes256_gcm_spec.h"
#include "ccsds_packet_spec.h"

/* ============================================================================
 * Bounded Table Capacities & Buffer Bounds (WP-friendly)
 * ============================================================================ */
#define SDLS_MAX_SAS                16U
#define SDLS_MAX_KEYS               32U
#define SDLS_MASTER_KEY_COUNT       4U
#define SDLS_MAX_LOG_ENTRIES        16U
#define SDLS_OTAR_MAX_KEYS          4U
#define SDLS_KEYV_MAX_KEYS          4U
#define SDLS_ARSNW_MAX              255U

/* Frame & cryptographic field sizes (bytes) */
#define SDLS_TC_HDR_BYTES           5U
#define SDLS_TC_MAX_FRAME_BYTES     1024U
#define SDLS_TM_HDR_BYTES           6U
#define SDLS_TM_FRAME_BYTES         223U
#define SDLS_TM_FECF_BYTES          2U
#define SDLS_TM_SEC_HDR_MAX_BYTES   64U
#define SDLS_SPI_BYTES              2U
#define SDLS_GCM_IV_BYTES           12U
#define SDLS_IV_PREFIX_BYTES        8U
#define SDLS_GCM_TAG_BYTES          16U
#define SDLS_ARSN_BYTES             4U
#define SDLS_SEC_HDR_BYTES          6U   /* SDLS_SPI_BYTES + SDLS_ARSN_BYTES */
#define SDLS_TC_AAD_BYTES           11U  /* SDLS_TC_HDR_BYTES + SDLS_SEC_HDR_BYTES */
#define SDLS_EP_HDR_BYTES           4U   /* 2B tag word + 2B bit-length word */
#define SDLS_EP_MAX_PDU_BYTES       256U
#define SDLS_OTAR_KEY_BLOCK_BYTES   34U  /* 2B ekid + 32B AES-256 key */
#define SDLS_KEYV_CHALLENGE_BYTES   16U
#define SDLS_KEYV_REPLY_BLK_BYTES   46U  /* 2B kid + 12B iv + 16B ct + 16B tag */

/* Domain-separated 8-byte IV prefix reserved exclusively for KeyVerification */
#define SDLS_KEYV_IV_PREFIX_B0      0xFFU
#define SDLS_KEYV_IV_PREFIX_B1      0xFEU
#define SDLS_KEYV_IV_PREFIX_B2      0x00U
#define SDLS_KEYV_IV_PREFIX_B3      0x00U
#define SDLS_KEYV_IV_PREFIX_B4      0x00U
#define SDLS_KEYV_IV_PREFIX_B5      0x00U
#define SDLS_KEYV_IV_PREFIX_B6      0x00U
#define SDLS_KEYV_IV_PREFIX_B7      0x00U

/* CCSDS 355.0-B-2 Primary Header AAD Bitmask Bytes */
#define SDLS_TC_ABM_B0              0xFFU
#define SDLS_TC_ABM_B1              0xFFU
#define SDLS_TC_ABM_B2              0xFFU
#define SDLS_TC_ABM_B3              0xFFU
#define SDLS_TC_ABM_B4              0xFFU

#define SDLS_TM_ABM_B0              0xFFU
#define SDLS_TM_ABM_B1              0xFEU /* Masks OCF flag (bit 0) */
#define SDLS_TM_ABM_B2              0x00U /* Masks MC Frame Count (byte 2) */
#define SDLS_TM_ABM_B3              0xFFU
#define SDLS_TM_ABM_B4              0xFFU
#define SDLS_TM_ABM_B5              0xFFU

/* ============================================================================
 * CCSDS 355.0-B-2 / 355.1-B-1 Protocol Constants (matching nasa/CryptoLib)
 * ============================================================================ */

/* Channel Direction (matching CryptoLib TYPE_TC / TYPE_TM) */
#define SDLS_DIR_TC                 0U
#define SDLS_DIR_TM                 2U

/* SA Service Types (matching CryptoLib SA_PLAINTEXT .. SA_AUTHENTICATED_ENCRYPTION) */
#define SDLS_SVC_CLEAR              0U
#define SDLS_SVC_AUTH               1U
#define SDLS_SVC_ENC                2U
#define SDLS_SVC_AEAD               3U

/* SA Lifecycle States */
#define SA_NONE                     0U
#define SA_UNKEYED                  1U
#define SA_KEYED                    2U
#define SA_OPERATIONAL              3U
#define SA_EXPIRED                  4U

/* Key Lifecycle States (matching CryptoLib KEY_PREACTIVE .. KEY_CORRUPTED + KEY_EMPTY) */
#define KEY_PREACTIVE               0U
#define KEY_ACTIVE                  1U
#define KEY_DEACTIVATED             2U
#define KEY_DESTROYED               3U
#define KEY_CORRUPTED               4U
#define KEY_EMPTY                   5U

/* Key Types */
#define KEY_TYPE_MASTER             0U
#define KEY_TYPE_SESSION            1U

/* EP-PDU Header Flags */
#define SDLS_PDU_TYPE_CMD           0U
#define SDLS_PDU_TYPE_REPLY         1U
#define SDLS_PDU_USER_CCSDS         0U
#define SDLS_PDU_USER_CUSTOM        1U

/* Service Groups (CCSDS 355.1-B-1 Table 3-1 & nasa/CryptoLib) */
#define SG_KEY_MGMT                 0x00U
#define SG_SA_MGMT                  0x01U
#define SG_SEC_MON_CTRL             0x03U

/* Procedure IDs -- Key Management (SG_KEY_MGMT = 0x00) */
#define PID_OTAR                    0x01U
#define PID_KEY_ACTIVATION          0x02U
#define PID_KEY_DEACTIVATION        0x03U
#define PID_KEY_VERIFICATION        0x04U
#define PID_KEY_DESTRUCTION         0x06U
#define PID_KEY_INVENTORY           0x07U

/* Procedure IDs -- SA Management (SG_SA_MGMT = 0x01) */
#define PID_READ_ARSN               0x00U
#define PID_CREATE_SA               0x01U
#define PID_DELETE_SA               0x04U
#define PID_SET_ARSNW               0x05U
#define PID_REKEY_SA                0x06U
#define PID_EXPIRE_SA               0x09U
#define PID_SET_ARSN                0x0AU
#define PID_START_SA                0x0BU
#define PID_STOP_SA                 0x0EU
#define PID_SA_STATUS               0x0FU

/* Procedure IDs -- Security Monitoring & Control (SG_SEC_MON_CTRL = 0x03) */
#define PID_PING                    0x01U
#define PID_LOG_STATUS              0x02U
#define PID_DUMP_LOG                0x03U
#define PID_ERASE_LOG               0x04U
#define PID_SELF_TEST               0x05U
#define PID_ALARM_FLAG              0x07U

/* Monitoring & Control Self-Test & Event IDs (matching nasa/CryptoLib) */
#define SDLS_ST_OK                  0x00U
#define SDLS_ST_NOK                 0xFFU

#define SDLS_EID_FECF_ERR           0U
#define SDLS_EID_MKID_INVALID       1U
#define SDLS_EID_MKID_STATE_ERR     2U
#define SDLS_EID_KEY_TRANSITION_ERR 3U
#define SDLS_EID_SPI_INVALID        4U
#define SDLS_EID_REPLAY_ERR         6U
#define SDLS_EID_OTAR_MK_ERR        7U
#define SDLS_EID_AUTH_ERR           8U
#define SDLS_EID_SA_STATE_ERR       9U

/* ============================================================================
 * Return / Error Codes (SDLS_OK = 0, negative error codes)
 * ============================================================================ */
#define SDLS_OK                     0
#define SDLS_ERR_INVALID_ARG        (-1)
#define SDLS_ERR_FRAME_TOO_SHORT    (-2)
#define SDLS_ERR_FRAME_TOO_LONG     (-3)
#define SDLS_ERR_FRAME_LEN_MISMATCH (-4)
#define SDLS_ERR_UNDERFLOW          (-5)
#define SDLS_ERR_INVALID_HEADER     (-6)
#define SDLS_ERR_CTRL_CMD_FRAME     (-7)
#define SDLS_ERR_BAD_FECF           (-8)
#define SDLS_ERR_BAD_SEC_HDR        (-9)
#define SDLS_ERR_SA_NOT_FOUND       (-10)
#define SDLS_ERR_SA_STATE           (-11)
#define SDLS_ERR_SA_GVCID_MISMATCH  (-12)
#define SDLS_ERR_DUPLICATE_GVCID    (-13)
#define SDLS_ERR_KEY_NOT_FOUND      (-14)
#define SDLS_ERR_KEY_STATE          (-15)
#define SDLS_ERR_KEY_TYPE           (-16)
#define SDLS_ERR_AUTH_FAILED        (-17)
#define SDLS_ERR_REPLAY             (-18)
#define SDLS_ERR_BAD_EP_PDU         (-19)
#define SDLS_ERR_CONTROL_SA_LOCKED  (-20)
#define SDLS_ERR_RS_DECODE          (-21)
#define SDLS_ERR_ARSN_EXHAUSTED     (-22)
#define SDLS_ERR_KEYV_EXHAUSTED     (-23)
#define SDLS_ERR_DUPLICATE_IV       (-24)

/* ============================================================================
 * Pointer-Free, Bitfield-Free ISO C99 Protocol Structs
 * ============================================================================ */

/* CCSDS 232.0-B-4 Section 4.1.2 TC Transfer Frame Primary Header (5 bytes) */
typedef struct {
  uint8_t  tfvn;          /* 2 bits:  0 = Version 1 */
  uint8_t  bypass;        /* 1 bit:   0 = Type-A, 1 = Type-B */
  uint8_t  ctrl_cmd;      /* 1 bit:   0 = Type-D data, 1 = Type-C control */
  uint8_t  spare;         /* 2 bits:  0 */
  uint16_t scid;          /* 10 bits: 0..1023 */
  uint8_t  vcid;          /* 6 bits:  0..63 */
  uint16_t frame_len;     /* 10 bits: total_frame_bytes - 1 (0..1023) */
  uint8_t  frame_seq_num; /* 8 bits:  0..255 */
} sdls_tc_hdr_t;

/* CCSDS 232.0-B-4 / 132.0-B-3 Global Virtual Channel ID (GVCID) */
typedef struct {
  uint8_t  dir;           /* SDLS_DIR_TC (0) or SDLS_DIR_TM (2) */
  uint8_t  tfvn;          /* 2 bits:  0 = Version 1 */
  uint16_t scid;          /* 10 bits: 0..1023 */
  uint8_t  vcid;          /* 6 bits (TC: 0..63) or 3 bits (TM: 0..7) */
} sdls_gvcid_t;

/* CCSDS 355.0-B-2 Table A6 Security Association */
typedef struct {
  uint16_t     spi;                                /* 0..SDLS_MAX_SAS-1 */
  uint8_t      sa_state;                           /* SA_NONE..SA_EXPIRED */
  uint8_t      service_type;                       /* SDLS_SVC_CLEAR..SDLS_SVC_AEAD */
  uint8_t      lpid;                               /* Last EP tag byte (type|uf|sg|pid) */
  uint16_t     ekid;                               /* Key ID in sdls_ctx_t.keys[] */
  sdls_gvcid_t gvcid;                              /* Bound Global Virtual Channel ID */
  uint8_t      iv_prefix[SDLS_IV_PREFIX_BYTES];    /* 8B salt; 12B nonce = iv_prefix || BE32(arsn) */
  uint32_t     arsn;                               /* Last sent/accepted 32-bit ARSN */
  uint16_t     arsnw;                              /* Anti-replay window (0..SDLS_ARSNW_MAX) */
} sdls_sa_t;

/* CCSDS 355.1-B-1 Section 6.2 Key Ring Entry */
typedef struct {
  uint16_t kid;                                    /* 0..SDLS_MAX_KEYS-1 */
  uint8_t  key_state;                              /* KEY_PREACTIVE..KEY_EMPTY */
  uint8_t  key_type;                               /* KEY_TYPE_MASTER or KEY_TYPE_SESSION */
  uint8_t  key[AES256_KEY_BYTES];                  /* 32-byte AES-256 key */
} sdls_key_entry_t;

/* CCSDS 355.1-B-1 Section 3.3.2 Extended Procedures PDU Header (2B tag + 2B bit-len) */
typedef struct {
  uint8_t  pdu_type;      /* 1 bit:   0 = Command, 1 = Reply */
  uint8_t  user_flag;     /* 1 bit:   0 = CCSDS Defined, 1 = User Defined */
  uint8_t  sg;            /* 2 bits:  SG_KEY_MGMT / SG_SA_MGMT / SG_SEC_MON_CTRL */
  uint8_t  pid;           /* 4 bits:  PID_* (0..15) */
  uint8_t  reserved;      /* 8 bits:  0x00 */
  uint16_t pdu_len_bits;  /* 16 bits: PDU data field length in bits (multiple of 8) */
} sdls_ep_hdr_t;

/* CCSDS 355.1-B-1 Section 7.3.3 Security Monitoring & Control Log Entry */
typedef struct {
  uint8_t  event_id;      /* SDLS_EID_* */
  uint16_t spi_or_kid;    /* Associated SPI or Key ID */
  int32_t  error_code;    /* Associated SDLS_ERR_* code */
} sdls_log_entry_t;

/* Top-Level Pointer-Free SDLS-EP Context */
typedef struct {
  sdls_sa_t        sas[SDLS_MAX_SAS];
  sdls_key_entry_t keys[SDLS_MAX_KEYS];
  sdls_log_entry_t log[SDLS_MAX_LOG_ENTRIES];
  uint16_t         log_count;    /* Active log entries (0..SDLS_MAX_LOG_ENTRIES) */
  uint16_t         total_events; /* Cumulative logged security events */
  uint32_t         verify_ctr;   /* Monotonic KeyVerification nonce counter */
  uint8_t          alarm_flag;   /* 0 = clear, 1 = alarm raised */
  uint8_t          self_test_ok; /* SDLS_ST_OK (0x00) or SDLS_ST_NOK (0xFF) */
} sdls_ctx_t;

#endif /* SDLS_EP_TYPES_H */
