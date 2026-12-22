/*
 * ccsds_sync_crc_spec.h -- Closed, zero-axiom ACSL specification and verified
 * ISO C99 API for Layer 3: CCSDS 131.0-B-5 CRC-16-CCITT FECF, Section 10
 * pseudo-randomizer/derandomizer, and Attached Sync Marker (ASM).
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero ACSL axioms, zero nested C comments inside ACSL blocks.
 */
#ifndef CCSDS_SYNC_CRC_SPEC_H
#define CCSDS_SYNC_CRC_SPEC_H

#include "ccsds_rs255_types.h"

/*@
  // Big-endian 16-bit unsigned integer assembly from two bytes
  logic uint16_t CCSDS_LoadU16BE(uint8_t hi, uint8_t lo) =
    (uint16_t)((integer)hi * 256 + (integer)lo);

  // CCSDS 131.0-B-5 CRC-16-CCITT (poly 0x1021, init 0xFFFF, MSB-first, no final XOR)
  logic uint16_t CCSDS_Crc16BitStep(uint16_t crc) =
    ((crc & 0x8000U) != 0)
      ? (uint16_t)((((uint32_t)crc << 1) ^ 0x1021U) & 0xFFFFU)
      : (uint16_t)(((uint32_t)crc << 1) & 0xFFFFU);

  logic uint16_t CCSDS_Crc16Bits(uint16_t crc, integer k) =
    (k <= 0) ? crc : CCSDS_Crc16BitStep(CCSDS_Crc16Bits(crc, k - 1));

  logic uint16_t CCSDS_Crc16Byte(uint16_t crc, uint8_t b) =
    CCSDS_Crc16Bits((uint16_t)(crc ^ (uint16_t)((uint32_t)b << 8)), 8);

  logic uint16_t CCSDS_Crc16Acc{L}(uint8_t *data, integer n) =
    (n <= 0)
      ? (uint16_t)0xFFFFU
      : CCSDS_Crc16Byte(CCSDS_Crc16Acc{L}(data, n - 1), data[n - 1]);

  // CCSDS 131.0-B-5 Section 10 LFSR (x^8 + x^7 + x^5 + x^3 + 1, init 0xFF)
  // Right-shift Fibonacci: output bit = s & 1 (packed MSB-first),
  // fb = ((s >> 0) ^ (s >> 3) ^ (s >> 5) ^ (s >> 7)) & 1,
  // s_next = (s >> 1) | (fb << 7).
  logic uint8_t CCSDS_PrngNextState(uint8_t s) =
    \let fb = (uint32_t)((((uint32_t)s) ^
                          ((uint32_t)s >> 3) ^
                          ((uint32_t)s >> 5) ^
                          ((uint32_t)s >> 7)) & 1U);
    (uint8_t)(((uint32_t)s >> 1) | (fb << 7));

  logic uint8_t CCSDS_PrngStateAt(uint8_t s0, integer k) =
    (k <= 0) ? s0 : CCSDS_PrngNextState(CCSDS_PrngStateAt(s0, k - 1));

  logic uint8_t CCSDS_PrngOutAcc(uint8_t s0, integer k) =
    (k <= 0)
      ? (uint8_t)0U
      : (uint8_t)((((uint32_t)CCSDS_PrngOutAcc(s0, k - 1) << 1) |
                   ((uint32_t)CCSDS_PrngStateAt(s0, k - 1) & 1U)) & 0xFFU);

  logic uint8_t CCSDS_PrngByteState(uint8_t s0, integer idx) =
    (idx <= 0) ? s0 : CCSDS_PrngStateAt(CCSDS_PrngByteState(s0, idx - 1), 8);

  logic uint8_t CCSDS_PrngSeqByte(integer idx) =
    CCSDS_PrngOutAcc(CCSDS_PrngByteState((uint8_t)0xFFU, idx), 8);

  // CCSDS 131.0-B-5 Attached Sync Marker (0x1ACFFC1D)
  predicate CCSDS_AsmMatch{L}(uint8_t *buf) =
    buf[0] == 0x1AU && buf[1] == 0xCFU && buf[2] == 0xFCU && buf[3] == 0x1DU;
*/

/* ============================================================================
 * Public Verified C99 API Contracts
 * ============================================================================ */

/*@
  requires len <= CCSDS_MAX_CADU_BYTES;
  requires len > 0 ==> \valid_read(data + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == CCSDS_Crc16Acc(data, len);
*/
uint16_t ccsds_crc16_ccitt(const uint8_t *data, size_t len);

/*@
  requires len >= 2 && len <= CCSDS_MAX_CADU_BYTES;
  requires \valid_read(frame + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == 1;
  ensures \result == 1 <==>
    CCSDS_Crc16Acc(frame, len - 2) == CCSDS_LoadU16BE(frame[len - 2], frame[len - 1]);
*/
int32_t ccsds_crc16_verify(const uint8_t *frame, size_t len);

/*@
  requires \valid(state);
  terminates \true;
  exits \false;
  assigns *state;
  ensures *state == CCSDS_PrngStateAt(\old(*state), 8);
  ensures \result == CCSDS_PrngOutAcc(\old(*state), 8);
*/
uint8_t ccsds_prng_byte(uint8_t *state);

/*@
  requires len <= CCSDS_MAX_CADU_BYTES;
  requires len > 0 ==> \valid(buf + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==>
    buf[i] == (uint8_t)(\old(buf[i]) ^ CCSDS_PrngSeqByte(i));
*/
void ccsds_derandomize(uint8_t *buf, size_t len);

/*@
  requires \valid(out + (0 .. CCSDS_ASM_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. CCSDS_ASM_BYTES - 1];
  ensures CCSDS_AsmMatch(out);
*/
void ccsds_asm_write(uint8_t out[CCSDS_ASM_BYTES]);

/*@
  requires \valid_read(in + (0 .. CCSDS_ASM_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == 1;
  ensures \result == 1 <==> CCSDS_AsmMatch(in);
*/
int32_t ccsds_asm_check(const uint8_t in[CCSDS_ASM_BYTES]);

#endif /* CCSDS_SYNC_CRC_SPEC_H */
