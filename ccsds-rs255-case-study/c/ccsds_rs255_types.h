/*
 * ccsds_rs255_types.h -- Locked ISO C99 types and bounded constants for
 * Case Study #7: CCSDS 131.0-B-5 Reed-Solomon RS(255,223) / 132.0-B-3 TM
 * Transfer Frame / 133.0-B-2 Space Packet Protocol.
 *
 * Pure ISO C99: zero __uint128_t, zero bitfields, zero dynamic allocation,
 * zero undefined behavior.
 *
 * Mathematical conventions (cross-checked against ka9q/libfec and CCSDS
 * 131.0-B-5 Annex F):
 *   - Field: GF(2^8) = GF(2)[x] / (x^8 + x^7 + x^2 + x + 1), poly 0x187.
 *   - Primitive element: alpha = 0x02 (x).
 *   - RS root generator: beta = alpha^11 mod 0x187 = 0xAD (CCSDS_RS_PRIM = 11).
 *     Generator polynomial: g(x) = prod_{j=112}^{143} (x - alpha^{11*j}),
 *     palindromic of degree 32 with 17 unique symmetric coefficients.
 *   - Berlekamp dual-basis generator: gamma = alpha^117 mod 0x187 = 0x4D.
 *     Dual basis {l_0, ..., l_7} = {0xC5, 0x42, 0x2E, 0xFD, 0xF0, 0x79, 0xAC, 0xCC}
 *     satisfies Tr(l_j * gamma^m) = delta_{j,m} for 0 <= j, m <= 7.
 *     Dual-basis byte z = (z_0..z_7) MSB-first maps to conventional basis via
 *     tal1 = {0xC5, 0x42, 0x2E, 0xFD, 0xF0, 0x79, 0xAC, 0xCC} (Tal1tab), and
 *     conventional byte u = (u_7..u_0) maps to dual basis via
 *     tal  = {0x8D, 0xEF, 0xEC, 0x86, 0xFA, 0x99, 0xAF, 0x7B} (Taltab).
 */
#ifndef CCSDS_RS255_TYPES_H
#define CCSDS_RS255_TYPES_H

#include <stddef.h>
#include <stdint.h>

/* CCSDS 131.0-B-5 GF(2^8) and RS(255,223) algebraic parameters */
#define CCSDS_GF_POLY_FULL       0x187U
#define CCSDS_GF_POLY            0x87U
#define CCSDS_GF_ALPHA           0x02U
#define CCSDS_RS_N               255U
#define CCSDS_RS_K               223U
#define CCSDS_RS_PARITY          32U
#define CCSDS_RS_T               16U
#define CCSDS_RS_FCR             112U
#define CCSDS_RS_PRIM            11U
#define CCSDS_RS_IPRIM           116U
#define CCSDS_RS_BETA            0xADU /* alpha^11 mod 0x187 */
#define CCSDS_RS_GAMMA           0x4DU /* alpha^117 mod 0x187 */
#define CCSDS_RS_MAX_INTERLEAVE  5U
#define CCSDS_RS_MAX_PAD         222U
#define CCSDS_RS_GEN_LEAVES      17U

/* CCSDS 131.0-B-5 Sync, CRC-16-CCITT FECF, and Section 10 Randomizer */
#define CCSDS_ASM_U32            0x1ACFFC1DU
#define CCSDS_ASM_BYTES          4U
#define CCSDS_CRC16_POLY         0x1021U
#define CCSDS_CRC16_INIT         0xFFFFU
#define CCSDS_PRNG_INIT          0xFFU

/* CCSDS 133.0-B-2 Space Packet & CCSDS 132.0-B-3 TM Transfer Frame sizes */
#define CCSDS_SPP_HDR_BYTES      6U
#define CCSDS_TM_HDR_BYTES       6U
#define CCSDS_TM_FECF_BYTES      2U
#define CCSDS_TM_FRAME_BYTES     223U
#define CCSDS_TM_DATA_BYTES      215U
#define CCSDS_MAX_CADU_BYTES     1279U /* 4-byte ASM + 5 * 255-byte codeblock */

/*
 * CCSDS 133.0-B-2 Section 4.1.3 Space Packet Primary Header (6 bytes, big-endian).
 * Cross-checked against NASA cFE modules/msg/fsw/inc/ccsds_hdr.h (CCSDS_PrimaryHeader_t):
 *   Bytes 0..1 (Packet Identification / StreamId):
 *     bits 15..13 (mask 0xE000, shift 13): version      (3 bits: 0 = Version 1)
 *     bit  12     (mask 0x1000, shift 12): type         (1 bit:  0 = TM, 1 = TC)
 *     bit  11     (mask 0x0800, shift 11): sec_hdr_flag (1 bit:  0 = absent, 1 = present)
 *     bits 10..0  (mask 0x07FF, shift  0): apid         (11 bits: 0..2047)
 *   Bytes 2..3 (Packet Sequence Control / Sequence):
 *     bits 15..14 (mask 0xC000, shift 14): seq_flags    (2 bits: 0..3; 3 = unsegmented)
 *     bits 13..0  (mask 0x3FFF, shift  0): seq_count    (14 bits: 0..16383)
 *   Bytes 4..5 (Packet Data Length / Length):
 *     bits 15..0  (mask 0xFFFF, shift  0): data_len     (16 bits: total_packet_bytes - 7)
 */
typedef struct {
  uint8_t  version;       /* 3 bits:  0..7     */
  uint8_t  type;          /* 1 bit:   0..1     */
  uint8_t  sec_hdr_flag;  /* 1 bit:   0..1     */
  uint16_t apid;          /* 11 bits: 0..2047  */
  uint8_t  seq_flags;     /* 2 bits:  0..3     */
  uint16_t seq_count;     /* 14 bits: 0..16383 */
  uint16_t data_len;      /* 16 bits: 0..65535 */
} ccsds_spp_hdr_t;

/*
 * CCSDS 132.0-B-3 Section 4.1.2 TM Transfer Frame Primary Header (6 bytes, big-endian):
 *   Bytes 0..1 (Transfer Frame Identification):
 *     bits 15..14 (mask 0xC000, shift 14): tf_version     (2 bits: 0 = Version 1)
 *     bits 13..4  (mask 0x3FF0, shift  4): scid           (10 bits: 0..1023)
 *     bits  3..1  (mask 0x000E, shift  1): vcid           (3 bits: 0..7)
 *     bit   0     (mask 0x0001, shift  0): ocf_flag       (1 bit:  0..1)
 *   Byte 2:
 *     bits  7..0:                          mc_frame_cnt   (8 bits: 0..255)
 *   Byte 3:
 *     bits  7..0:                          vc_frame_cnt   (8 bits: 0..255)
 *   Bytes 4..5 (Transfer Frame Data Field Status):
 *     bit  15     (mask 0x8000, shift 15): sec_hdr_flag   (1 bit:  0..1)
 *     bit  14     (mask 0x4000, shift 14): sync_flag      (1 bit:  0..1)
 *     bit  13     (mask 0x2000, shift 13): pkt_order_flag (1 bit:  0..1)
 *     bits 12..11 (mask 0x1800, shift 11): seg_len_id     (2 bits: 0..3)
 *     bits 10..0  (mask 0x07FF, shift  0): fhp            (11 bits: 0..2047)
 */
typedef struct {
  uint8_t  tf_version;      /* 2 bits:  0..3    */
  uint16_t scid;            /* 10 bits: 0..1023 */
  uint8_t  vcid;            /* 3 bits:  0..7    */
  uint8_t  ocf_flag;        /* 1 bit:   0..1    */
  uint8_t  mc_frame_cnt;    /* 8 bits:  0..255  */
  uint8_t  vc_frame_cnt;    /* 8 bits:  0..255  */
  uint8_t  sec_hdr_flag;    /* 1 bit:   0..1    */
  uint8_t  sync_flag;       /* 1 bit:   0..1    */
  uint8_t  pkt_order_flag;  /* 1 bit:   0..1    */
  uint8_t  seg_len_id;      /* 2 bits:  0..3    */
  uint16_t fhp;             /* 11 bits: 0..2047 */
} ccsds_tm_hdr_t;

#endif /* CCSDS_RS255_TYPES_H */
