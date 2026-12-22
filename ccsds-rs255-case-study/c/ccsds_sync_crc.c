/*
 * ccsds_sync_crc.c -- Verified ISO C99 implementation of Layer 3:
 * CCSDS 131.0-B-5 CRC-16-CCITT FECF, Section 10 LFSR pseudo-randomizer,
 * and 4-byte Attached Sync Marker (ASM = 0x1ACFFC1D).
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero signed-shift UB.
 */
#include "ccsds_sync_crc_spec.h"

uint16_t ccsds_crc16_ccitt(const uint8_t *data, size_t len) {
  uint16_t crc = CCSDS_CRC16_INIT;
  size_t i;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant crc == CCSDS_Crc16Acc(data, i);
    loop assigns i, crc;
    loop variant len - i;
  */
  for (i = 0U; i < len; i++) {
    uint16_t cur = (uint16_t)(crc ^ (uint16_t)((uint32_t)data[i] << 8U));
    uint32_t bit;

    /*@
      loop invariant 0 <= bit <= 8;
      loop invariant cur == CCSDS_Crc16Bits((uint16_t)(crc ^ (uint16_t)((uint32_t)data[i] << 8)), bit);
      loop assigns bit, cur;
      loop variant 8 - bit;
    */
    for (bit = 0U; bit < 8U; bit++) {
      if ((cur & 0x8000U) != 0U) {
        cur = (uint16_t)((((uint32_t)cur << 1U) ^ CCSDS_CRC16_POLY) & 0xFFFFU);
      } else {
        cur = (uint16_t)(((uint32_t)cur << 1U) & 0xFFFFU);
      }
    }
    crc = cur;
  }

  return crc;
}

int32_t ccsds_crc16_verify(const uint8_t *frame, size_t len) {
  uint16_t computed = ccsds_crc16_ccitt(frame, len - 2U);
  uint16_t stored = (uint16_t)((uint32_t)frame[len - 2U] * 256U +
                               (uint32_t)frame[len - 1U]);
  if (computed == stored) {
    return 1;
  }
  return 0;
}

uint8_t ccsds_prng_byte(uint8_t *state) {
  uint8_t s = *state;
  uint8_t out = 0U;
  uint32_t bit;

  /*@
    loop invariant 0 <= bit <= 8;
    loop invariant s == CCSDS_PrngStateAt(\at(*state, Pre), bit);
    loop invariant out == CCSDS_PrngOutAcc(\at(*state, Pre), bit);
    loop assigns bit, s, out;
    loop variant 8 - bit;
  */
  for (bit = 0U; bit < 8U; bit++) {
    uint32_t out_bit = (uint32_t)s & 1U;
    uint32_t fb = (((uint32_t)s >> 0U) ^
                   ((uint32_t)s >> 3U) ^
                   ((uint32_t)s >> 5U) ^
                   ((uint32_t)s >> 7U)) & 1U;
    out = (uint8_t)((((uint32_t)out << 1U) | out_bit) & 0xFFU);
    s = (uint8_t)(((uint32_t)s >> 1U) | (fb << 7U));
  }

  *state = s;
  return out;
}

void ccsds_derandomize(uint8_t *buf, size_t len) {
  uint8_t state = CCSDS_PRNG_INIT;
  size_t i;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant state == CCSDS_PrngByteState((uint8_t)0xFFU, i);
    loop invariant \forall integer k; 0 <= k < i ==>
      buf[k] == (uint8_t)(\at(buf[k], Pre) ^ CCSDS_PrngSeqByte(k));
    loop invariant \forall integer k; i <= k < len ==>
      buf[k] == \at(buf[k], Pre);
    loop assigns i, state, buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
    loop variant len - i;
  */
  for (i = 0U; i < len; i++) {
    uint8_t mask = ccsds_prng_byte(&state);
    buf[i] = (uint8_t)(buf[i] ^ mask);
  }
}

void ccsds_asm_write(uint8_t out[CCSDS_ASM_BYTES]) {
  out[0] = (uint8_t)((CCSDS_ASM_U32 >> 24U) & 0xFFU);
  out[1] = (uint8_t)((CCSDS_ASM_U32 >> 16U) & 0xFFU);
  out[2] = (uint8_t)((CCSDS_ASM_U32 >> 8U) & 0xFFU);
  out[3] = (uint8_t)(CCSDS_ASM_U32 & 0xFFU);
}

int32_t ccsds_asm_check(const uint8_t in[CCSDS_ASM_BYTES]) {
  if (in[0] == (uint8_t)((CCSDS_ASM_U32 >> 24U) & 0xFFU) &&
      in[1] == (uint8_t)((CCSDS_ASM_U32 >> 16U) & 0xFFU) &&
      in[2] == (uint8_t)((CCSDS_ASM_U32 >> 8U) & 0xFFU) &&
      in[3] == (uint8_t)(CCSDS_ASM_U32 & 0xFFU)) {
    return 1;
  }
  return 0;
}
