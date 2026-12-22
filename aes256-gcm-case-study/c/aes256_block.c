/* Pure ISO C99 implementation of Layer 1: FIPS 197 AES-256 block cipher
 * (table-based reference + table-free branchless constant-time algebraic
 * implementation), byte conversion helpers, and constant-time zeroization.
 *
 * Verified against closed, zero-axiom ACSL contracts in aes256_block_spec.h.
 */
#include "aes256_block_spec.h"

/* FIPS 197 Figure 7 S-Box (used ONLY by reference aes256_key_expand_ref_unsafe / aes256_encrypt_block_ref_unsafe) */
static const uint8_t AES256_SBOX[256] = {
  0x63U, 0x7cU, 0x77U, 0x7bU, 0xf2U, 0x6bU, 0x6fU, 0xc5U, 0x30U, 0x01U, 0x67U, 0x2bU, 0xfeU, 0xd7U, 0xabU, 0x76U,
  0xcaU, 0x82U, 0xc9U, 0x7dU, 0xfaU, 0x59U, 0x47U, 0xf0U, 0xadU, 0xd4U, 0xa2U, 0xafU, 0x9cU, 0xa4U, 0x72U, 0xc0U,
  0xb7U, 0xfdU, 0x93U, 0x26U, 0x36U, 0x3fU, 0xf7U, 0xccU, 0x34U, 0xa5U, 0xe5U, 0xf1U, 0x71U, 0xd8U, 0x31U, 0x15U,
  0x04U, 0xc7U, 0x23U, 0xc3U, 0x18U, 0x96U, 0x05U, 0x9aU, 0x07U, 0x12U, 0x80U, 0xe2U, 0xebU, 0x27U, 0xb2U, 0x75U,
  0x09U, 0x83U, 0x2cU, 0x1aU, 0x1bU, 0x6eU, 0x5aU, 0xa0U, 0x52U, 0x3bU, 0xd6U, 0xb3U, 0x29U, 0xe3U, 0x2fU, 0x84U,
  0x53U, 0xd1U, 0x00U, 0xedU, 0x20U, 0xfcU, 0xb1U, 0x5bU, 0x6aU, 0xcbU, 0xbeU, 0x39U, 0x4aU, 0x4cU, 0x58U, 0xcfU,
  0xd0U, 0xefU, 0xaaU, 0xfbU, 0x43U, 0x4dU, 0x33U, 0x85U, 0x45U, 0xf9U, 0x02U, 0x7fU, 0x50U, 0x3cU, 0x9fU, 0xa8U,
  0x51U, 0xa3U, 0x40U, 0x8fU, 0x92U, 0x9dU, 0x38U, 0xf5U, 0xbcU, 0xb6U, 0xdaU, 0x21U, 0x10U, 0xffU, 0xf3U, 0xd2U,
  0xcdU, 0x0cU, 0x13U, 0xecU, 0x5fU, 0x97U, 0x44U, 0x17U, 0xc4U, 0xa7U, 0x7eU, 0x3dU, 0x64U, 0x5dU, 0x19U, 0x73U,
  0x60U, 0x81U, 0x4fU, 0xdcU, 0x22U, 0x2aU, 0x90U, 0x88U, 0x46U, 0xeeU, 0xb8U, 0x14U, 0xdeU, 0x5eU, 0x0bU, 0xdbU,
  0xe0U, 0x32U, 0x3aU, 0x0aU, 0x49U, 0x06U, 0x24U, 0x5cU, 0xc2U, 0xd3U, 0xacU, 0x62U, 0x91U, 0x95U, 0xe4U, 0x79U,
  0xe7U, 0xc8U, 0x37U, 0x6dU, 0x8dU, 0xd5U, 0x4eU, 0xa9U, 0x6cU, 0x56U, 0xf4U, 0xeaU, 0x65U, 0x7aU, 0xaeU, 0x08U,
  0xbaU, 0x78U, 0x25U, 0x2eU, 0x1cU, 0xa6U, 0xb4U, 0xc6U, 0xe8U, 0xddU, 0x74U, 0x1fU, 0x4bU, 0xbdU, 0x8bU, 0x8aU,
  0x70U, 0x3eU, 0xb5U, 0x66U, 0x48U, 0x03U, 0xf6U, 0x0eU, 0x61U, 0x35U, 0x57U, 0xb9U, 0x86U, 0xc1U, 0x1dU, 0x9eU,
  0xe1U, 0xf8U, 0x98U, 0x11U, 0x69U, 0xd9U, 0x8eU, 0x94U, 0x9bU, 0x1eU, 0x87U, 0xe9U, 0xceU, 0x55U, 0x28U, 0xdfU,
  0x8cU, 0xa1U, 0x89U, 0x0dU, 0xbfU, 0xe6U, 0x42U, 0x68U, 0x41U, 0x99U, 0x2dU, 0x0fU, 0xb0U, 0x54U, 0xbbU, 0x16U
};

/* FIPS 197 Figure 14 InvSBox (used ONLY by reference aes256_decrypt_block_ref_unsafe) */
static const uint8_t AES256_INV_SBOX[256] = {
  0x52U, 0x09U, 0x6aU, 0xd5U, 0x30U, 0x36U, 0xa5U, 0x38U, 0xbfU, 0x40U, 0xa3U, 0x9eU, 0x81U, 0xf3U, 0xd7U, 0xfbU,
  0x7cU, 0xe3U, 0x39U, 0x82U, 0x9bU, 0x2fU, 0xffU, 0x87U, 0x34U, 0x8eU, 0x43U, 0x44U, 0xc4U, 0xdeU, 0xe9U, 0xcbU,
  0x54U, 0x7bU, 0x94U, 0x32U, 0xa6U, 0xc2U, 0x23U, 0x3dU, 0xeeU, 0x4cU, 0x95U, 0x0bU, 0x42U, 0xfaU, 0xc3U, 0x4eU,
  0x08U, 0x2eU, 0xa1U, 0x66U, 0x28U, 0xd9U, 0x24U, 0xb2U, 0x76U, 0x5bU, 0xa2U, 0x49U, 0x6dU, 0x8bU, 0xd1U, 0x25U,
  0x72U, 0xf8U, 0xf6U, 0x64U, 0x86U, 0x68U, 0x98U, 0x16U, 0xd4U, 0xa4U, 0x5cU, 0xccU, 0x5dU, 0x65U, 0xb6U, 0x92U,
  0x6cU, 0x70U, 0x48U, 0x50U, 0xfdU, 0xedU, 0xb9U, 0xdaU, 0x5eU, 0x15U, 0x46U, 0x57U, 0xa7U, 0x8dU, 0x9dU, 0x84U,
  0x90U, 0xd8U, 0xabU, 0x00U, 0x8cU, 0xbcU, 0xd3U, 0x0aU, 0xf7U, 0xe4U, 0x58U, 0x05U, 0xb8U, 0xb3U, 0x45U, 0x06U,
  0xd0U, 0x2cU, 0x1eU, 0x8fU, 0xcaU, 0x3fU, 0x0fU, 0x02U, 0xc1U, 0xafU, 0xbdU, 0x03U, 0x01U, 0x13U, 0x8aU, 0x6bU,
  0x3aU, 0x91U, 0x11U, 0x41U, 0x4fU, 0x67U, 0xdcU, 0xeaU, 0x97U, 0xf2U, 0xcfU, 0xceU, 0xf0U, 0xb4U, 0xe6U, 0x73U,
  0x96U, 0xacU, 0x74U, 0x22U, 0xe7U, 0xadU, 0x35U, 0x85U, 0xe2U, 0xf9U, 0x37U, 0xe8U, 0x1cU, 0x75U, 0xdfU, 0x6eU,
  0x47U, 0xf1U, 0x1aU, 0x71U, 0x1dU, 0x29U, 0xc5U, 0x89U, 0x6fU, 0xb7U, 0x62U, 0x0eU, 0xaaU, 0x18U, 0xbeU, 0x1bU,
  0xfcU, 0x56U, 0x3eU, 0x4bU, 0xc6U, 0xd2U, 0x79U, 0x20U, 0x9aU, 0xdbU, 0xc0U, 0xfeU, 0x78U, 0xcdU, 0x5aU, 0xf4U,
  0x1fU, 0xddU, 0xa8U, 0x33U, 0x88U, 0x07U, 0xc7U, 0x31U, 0xb1U, 0x12U, 0x10U, 0x59U, 0x27U, 0x80U, 0xecU, 0x5fU,
  0x60U, 0x51U, 0x7fU, 0xa9U, 0x19U, 0xb5U, 0x4aU, 0x0dU, 0x2dU, 0xe5U, 0x7aU, 0x9fU, 0x93U, 0xc9U, 0x9cU, 0xefU,
  0xa0U, 0xe0U, 0x3bU, 0x4dU, 0xaeU, 0x2aU, 0xf5U, 0xb0U, 0xc8U, 0xebU, 0xbbU, 0x3cU, 0x83U, 0x53U, 0x99U, 0x61U,
  0x17U, 0x2bU, 0x04U, 0x7eU, 0xbaU, 0x77U, 0xd6U, 0x26U, 0xe1U, 0x69U, 0x14U, 0x63U, 0x55U, 0x21U, 0x0cU, 0x7dU
};

/* FIPS 197 Section 5.2 round constants Rcon[1..7] for AES-256 (reference path only) */
static const uint8_t AES256_RCON[7] = {
  0x01U, 0x02U, 0x04U, 0x08U, 0x10U, 0x20U, 0x40U
};

/* ============================================================================
 * Byte conversion & zeroization helpers
 * ============================================================================ */

aes256_block_t aes256_block_from_bytes(const uint8_t in[16]) {
  aes256_block_t out;
  out.c0.b0 = in[0];
  out.c0.b1 = in[1];
  out.c0.b2 = in[2];
  out.c0.b3 = in[3];
  out.c1.b0 = in[4];
  out.c1.b1 = in[5];
  out.c1.b2 = in[6];
  out.c1.b3 = in[7];
  out.c2.b0 = in[8];
  out.c2.b1 = in[9];
  out.c2.b2 = in[10];
  out.c2.b3 = in[11];
  out.c3.b0 = in[12];
  out.c3.b1 = in[13];
  out.c3.b2 = in[14];
  out.c3.b3 = in[15];
  return out;
}

void aes256_block_to_bytes(aes256_block_t blk, uint8_t out[16]) {
  out[0]  = blk.c0.b0;
  out[1]  = blk.c0.b1;
  out[2]  = blk.c0.b2;
  out[3]  = blk.c0.b3;
  out[4]  = blk.c1.b0;
  out[5]  = blk.c1.b1;
  out[6]  = blk.c1.b2;
  out[7]  = blk.c1.b3;
  out[8]  = blk.c2.b0;
  out[9]  = blk.c2.b1;
  out[10] = blk.c2.b2;
  out[11] = blk.c2.b3;
  out[12] = blk.c3.b0;
  out[13] = blk.c3.b1;
  out[14] = blk.c3.b2;
  out[15] = blk.c3.b3;
}

aes256_key_t aes256_key_from_bytes(const uint8_t in[32]) {
  aes256_key_t out;
  out.w0.b0 = in[0];
  out.w0.b1 = in[1];
  out.w0.b2 = in[2];
  out.w0.b3 = in[3];
  out.w1.b0 = in[4];
  out.w1.b1 = in[5];
  out.w1.b2 = in[6];
  out.w1.b3 = in[7];
  out.w2.b0 = in[8];
  out.w2.b1 = in[9];
  out.w2.b2 = in[10];
  out.w2.b3 = in[11];
  out.w3.b0 = in[12];
  out.w3.b1 = in[13];
  out.w3.b2 = in[14];
  out.w3.b3 = in[15];
  out.w4.b0 = in[16];
  out.w4.b1 = in[17];
  out.w4.b2 = in[18];
  out.w4.b3 = in[19];
  out.w5.b0 = in[20];
  out.w5.b1 = in[21];
  out.w5.b2 = in[22];
  out.w5.b3 = in[23];
  out.w6.b0 = in[24];
  out.w6.b1 = in[25];
  out.w6.b2 = in[26];
  out.w6.b3 = in[27];
  out.w7.b0 = in[28];
  out.w7.b1 = in[29];
  out.w7.b2 = in[30];
  out.w7.b3 = in[31];
  return out;
}

void aes256_secure_zero(uint8_t *buf, size_t len) {
  volatile uint8_t *vp = buf;
  size_t i;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant \forall integer k; 0 <= k < i ==> buf[k] == 0;
    loop assigns i, buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
    loop variant len - i;
  */
  for (i = 0U; i < len; i++) {
    /* Volatile byte-write sink prevents GCC/Clang -O2/-flto dead-store
     * elimination; the matching non-volatile store restores the exact WP value. */
    vp[i] = 0U;
    buf[i] = 0U;
  }
}

/*@
  requires \valid(b);
  terminates \true;
  exits \false;
  assigns *b;
  ensures AES256_BlockIsZero(*b);
*/
static void aes256_block_secure_zero(aes256_block_t *b) {
  volatile uint8_t *p;
  p = &b->c0.b0; *p = 0U; b->c0.b0 = 0U;
  p = &b->c0.b1; *p = 0U; b->c0.b1 = 0U;
  p = &b->c0.b2; *p = 0U; b->c0.b2 = 0U;
  p = &b->c0.b3; *p = 0U; b->c0.b3 = 0U;
  p = &b->c1.b0; *p = 0U; b->c1.b0 = 0U;
  p = &b->c1.b1; *p = 0U; b->c1.b1 = 0U;
  p = &b->c1.b2; *p = 0U; b->c1.b2 = 0U;
  p = &b->c1.b3; *p = 0U; b->c1.b3 = 0U;
  p = &b->c2.b0; *p = 0U; b->c2.b0 = 0U;
  p = &b->c2.b1; *p = 0U; b->c2.b1 = 0U;
  p = &b->c2.b2; *p = 0U; b->c2.b2 = 0U;
  p = &b->c2.b3; *p = 0U; b->c2.b3 = 0U;
  p = &b->c3.b0; *p = 0U; b->c3.b0 = 0U;
  p = &b->c3.b1; *p = 0U; b->c3.b1 = 0U;
  p = &b->c3.b2; *p = 0U; b->c3.b2 = 0U;
  p = &b->c3.b3; *p = 0U; b->c3.b3 = 0U;
}

void aes256_rk_zero(aes256_rk_t *rk) {
  uint32_t r;

  /*@
    loop invariant 0 <= r <= AES256_ROUNDS + 1;
    loop invariant \forall integer k; 0 <= k < r ==> AES256_BlockIsZero(rk->rk[k]);
    loop assigns r, rk->rk[0 .. AES256_ROUNDS];
    loop variant (AES256_ROUNDS + 1) - r;
  */
  for (r = 0U; r <= AES256_ROUNDS; r++) {
    aes256_block_secure_zero(&rk->rk[r]);
  }
}

/* ============================================================================
 * Shared branchless/table-free linear layer & word primitives
 * ============================================================================ */

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_XTime(x);
*/
static uint8_t aes256_xtime_ct(uint8_t x) {
  uint32_t v = (uint32_t)x;
  uint32_t hi = (v >> 7U) & 1U;
  /*@ assert hi == 0 || hi == 1; */
  /*@ assert hi == 1 <==> (x & 0x80) != 0; */
  uint8_t mask = (uint8_t)((0U - hi) & 0x1BU);
  uint8_t shifted = (uint8_t)((v << 1U) & 0xFFU);
  return (uint8_t)(shifted ^ mask);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_RotWord(w);
*/
static aes256_word_t aes256_rot_word(aes256_word_t w) {
  aes256_word_t out;
  out.b0 = w.b1;
  out.b1 = w.b2;
  out.b2 = w.b3;
  out.b3 = w.b0;
  return out;
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_ShiftRows(s);
*/
static aes256_block_t aes256_shift_rows(aes256_block_t s) {
  aes256_block_t out;
  out.c0.b0 = s.c0.b0;
  out.c0.b1 = s.c1.b1;
  out.c0.b2 = s.c2.b2;
  out.c0.b3 = s.c3.b3;
  out.c1.b0 = s.c1.b0;
  out.c1.b1 = s.c2.b1;
  out.c1.b2 = s.c3.b2;
  out.c1.b3 = s.c0.b3;
  out.c2.b0 = s.c2.b0;
  out.c2.b1 = s.c3.b1;
  out.c2.b2 = s.c0.b2;
  out.c2.b3 = s.c1.b3;
  out.c3.b0 = s.c3.b0;
  out.c3.b1 = s.c0.b1;
  out.c3.b2 = s.c1.b2;
  out.c3.b3 = s.c2.b3;
  return out;
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_InvShiftRows(s);
*/
static aes256_block_t aes256_inv_shift_rows(aes256_block_t s) {
  aes256_block_t out;
  out.c0.b0 = s.c0.b0;
  out.c0.b1 = s.c3.b1;
  out.c0.b2 = s.c2.b2;
  out.c0.b3 = s.c1.b3;
  out.c1.b0 = s.c1.b0;
  out.c1.b1 = s.c0.b1;
  out.c1.b2 = s.c3.b2;
  out.c1.b3 = s.c2.b3;
  out.c2.b0 = s.c2.b0;
  out.c2.b1 = s.c1.b1;
  out.c2.b2 = s.c0.b2;
  out.c2.b3 = s.c3.b3;
  out.c3.b0 = s.c3.b0;
  out.c3.b1 = s.c2.b1;
  out.c3.b2 = s.c1.b2;
  out.c3.b3 = s.c0.b3;
  return out;
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_MixWord(w);
*/
static aes256_word_t aes256_mix_word(aes256_word_t w) {
  uint8_t x0 = aes256_xtime_ct(w.b0);
  uint8_t x1 = aes256_xtime_ct(w.b1);
  uint8_t x2 = aes256_xtime_ct(w.b2);
  uint8_t x3 = aes256_xtime_ct(w.b3);
  aes256_word_t out;
  out.b0 = (uint8_t)(x0 ^ (uint8_t)(x1 ^ w.b1) ^ w.b2 ^ w.b3);
  out.b1 = (uint8_t)(w.b0 ^ x1 ^ (uint8_t)(x2 ^ w.b2) ^ w.b3);
  out.b2 = (uint8_t)(w.b0 ^ w.b1 ^ x2 ^ (uint8_t)(x3 ^ w.b3));
  out.b3 = (uint8_t)((uint8_t)(x0 ^ w.b0) ^ w.b1 ^ w.b2 ^ x3);
  return out;
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_MixColumns(s);
*/
static aes256_block_t aes256_mix_columns(aes256_block_t s) {
  aes256_block_t out;
  out.c0 = aes256_mix_word(s.c0);
  out.c1 = aes256_mix_word(s.c1);
  out.c2 = aes256_mix_word(s.c2);
  out.c3 = aes256_mix_word(s.c3);
  return out;
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_GFMul9(x);
*/
static uint8_t aes256_gf_mul9(uint8_t x) {
  uint8_t x2 = aes256_xtime_ct(x);
  uint8_t x4 = aes256_xtime_ct(x2);
  uint8_t x8 = aes256_xtime_ct(x4);
  return (uint8_t)(x8 ^ x);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_GFMul11(x);
*/
static uint8_t aes256_gf_mul11(uint8_t x) {
  uint8_t x2 = aes256_xtime_ct(x);
  uint8_t x4 = aes256_xtime_ct(x2);
  uint8_t x8 = aes256_xtime_ct(x4);
  return (uint8_t)(x8 ^ x2 ^ x);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_GFMul13(x);
*/
static uint8_t aes256_gf_mul13(uint8_t x) {
  uint8_t x2 = aes256_xtime_ct(x);
  uint8_t x4 = aes256_xtime_ct(x2);
  uint8_t x8 = aes256_xtime_ct(x4);
  return (uint8_t)(x8 ^ x4 ^ x);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_GFMul14(x);
*/
static uint8_t aes256_gf_mul14(uint8_t x) {
  uint8_t x2 = aes256_xtime_ct(x);
  uint8_t x4 = aes256_xtime_ct(x2);
  uint8_t x8 = aes256_xtime_ct(x4);
  return (uint8_t)(x8 ^ x4 ^ x2);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_InvMixWord(w);
*/
static aes256_word_t aes256_inv_mix_word(aes256_word_t w) {
  aes256_word_t out;
  out.b0 = (uint8_t)(aes256_gf_mul14(w.b0) ^ aes256_gf_mul11(w.b1) ^ aes256_gf_mul13(w.b2) ^ aes256_gf_mul9(w.b3));
  out.b1 = (uint8_t)(aes256_gf_mul9(w.b0)  ^ aes256_gf_mul14(w.b1) ^ aes256_gf_mul11(w.b2) ^ aes256_gf_mul13(w.b3));
  out.b2 = (uint8_t)(aes256_gf_mul13(w.b0) ^ aes256_gf_mul9(w.b1)  ^ aes256_gf_mul14(w.b2) ^ aes256_gf_mul11(w.b3));
  out.b3 = (uint8_t)(aes256_gf_mul11(w.b0) ^ aes256_gf_mul13(w.b1) ^ aes256_gf_mul9(w.b2)  ^ aes256_gf_mul14(w.b3));
  return out;
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_InvMixColumns(s);
*/
static aes256_block_t aes256_inv_mix_columns(aes256_block_t s) {
  aes256_block_t out;
  out.c0 = aes256_inv_mix_word(s.c0);
  out.c1 = aes256_inv_mix_word(s.c1);
  out.c2 = aes256_inv_mix_word(s.c2);
  out.c3 = aes256_inv_mix_word(s.c3);
  return out;
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_AddRoundKey(s, k);
*/
static aes256_block_t aes256_add_round_key(aes256_block_t s, aes256_block_t k) {
  aes256_block_t out;
  out.c0.b0 = (uint8_t)(s.c0.b0 ^ k.c0.b0);
  out.c0.b1 = (uint8_t)(s.c0.b1 ^ k.c0.b1);
  out.c0.b2 = (uint8_t)(s.c0.b2 ^ k.c0.b2);
  out.c0.b3 = (uint8_t)(s.c0.b3 ^ k.c0.b3);
  out.c1.b0 = (uint8_t)(s.c1.b0 ^ k.c1.b0);
  out.c1.b1 = (uint8_t)(s.c1.b1 ^ k.c1.b1);
  out.c1.b2 = (uint8_t)(s.c1.b2 ^ k.c1.b2);
  out.c1.b3 = (uint8_t)(s.c1.b3 ^ k.c1.b3);
  out.c2.b0 = (uint8_t)(s.c2.b0 ^ k.c2.b0);
  out.c2.b1 = (uint8_t)(s.c2.b1 ^ k.c2.b1);
  out.c2.b2 = (uint8_t)(s.c2.b2 ^ k.c2.b2);
  out.c2.b3 = (uint8_t)(s.c2.b3 ^ k.c2.b3);
  out.c3.b0 = (uint8_t)(s.c3.b0 ^ k.c3.b0);
  out.c3.b1 = (uint8_t)(s.c3.b1 ^ k.c3.b1);
  out.c3.b2 = (uint8_t)(s.c3.b2 ^ k.c3.b2);
  out.c3.b3 = (uint8_t)(s.c3.b3 ^ k.c3.b3);
  return out;
}

/* ============================================================================
 * Reference table-based AES-256 implementation (uses AES256_SBOX / INV_SBOX)
 * ============================================================================ */

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_SBox(x);
*/
static uint8_t aes256_sbox_ref(uint8_t x) {
  return AES256_SBOX[x];
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_InvSBox(x);
*/
static uint8_t aes256_inv_sbox_ref(uint8_t x) {
  return AES256_INV_SBOX[x];
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_SubWord(w);
*/
static aes256_word_t aes256_sub_word_ref(aes256_word_t w) {
  aes256_word_t out;
  out.b0 = aes256_sbox_ref(w.b0);
  out.b1 = aes256_sbox_ref(w.b1);
  out.b2 = aes256_sbox_ref(w.b2);
  out.b3 = aes256_sbox_ref(w.b3);
  return out;
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_SubBytes(s);
*/
static aes256_block_t aes256_sub_bytes_ref(aes256_block_t s) {
  aes256_block_t out;
  out.c0 = aes256_sub_word_ref(s.c0);
  out.c1 = aes256_sub_word_ref(s.c1);
  out.c2 = aes256_sub_word_ref(s.c2);
  out.c3 = aes256_sub_word_ref(s.c3);
  return out;
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_InvSubBytes(s);
*/
static aes256_block_t aes256_inv_sub_bytes_ref(aes256_block_t s) {
  aes256_block_t out;
  out.c0.b0 = aes256_inv_sbox_ref(s.c0.b0);
  out.c0.b1 = aes256_inv_sbox_ref(s.c0.b1);
  out.c0.b2 = aes256_inv_sbox_ref(s.c0.b2);
  out.c0.b3 = aes256_inv_sbox_ref(s.c0.b3);
  out.c1.b0 = aes256_inv_sbox_ref(s.c1.b0);
  out.c1.b1 = aes256_inv_sbox_ref(s.c1.b1);
  out.c1.b2 = aes256_inv_sbox_ref(s.c1.b2);
  out.c1.b3 = aes256_inv_sbox_ref(s.c1.b3);
  out.c2.b0 = aes256_inv_sbox_ref(s.c2.b0);
  out.c2.b1 = aes256_inv_sbox_ref(s.c2.b1);
  out.c2.b2 = aes256_inv_sbox_ref(s.c2.b2);
  out.c2.b3 = aes256_inv_sbox_ref(s.c2.b3);
  out.c3.b0 = aes256_inv_sbox_ref(s.c3.b0);
  out.c3.b1 = aes256_inv_sbox_ref(s.c3.b1);
  out.c3.b2 = aes256_inv_sbox_ref(s.c3.b2);
  out.c3.b3 = aes256_inv_sbox_ref(s.c3.b3);
  return out;
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_KeyStepEven(prev_even, prev_odd, rcon);
*/
static aes256_block_t aes256_key_step_even_ref(aes256_block_t prev_even, aes256_block_t prev_odd, uint8_t rcon) {
  aes256_word_t sw = aes256_sub_word_ref(aes256_rot_word(prev_odd.c3));
  aes256_word_t t;
  aes256_block_t out;
  t.b0 = (uint8_t)(sw.b0 ^ rcon);
  t.b1 = sw.b1;
  t.b2 = sw.b2;
  t.b3 = sw.b3;
  out.c0.b0 = (uint8_t)(prev_even.c0.b0 ^ t.b0);
  out.c0.b1 = (uint8_t)(prev_even.c0.b1 ^ t.b1);
  out.c0.b2 = (uint8_t)(prev_even.c0.b2 ^ t.b2);
  out.c0.b3 = (uint8_t)(prev_even.c0.b3 ^ t.b3);
  out.c1.b0 = (uint8_t)(prev_even.c1.b0 ^ out.c0.b0);
  out.c1.b1 = (uint8_t)(prev_even.c1.b1 ^ out.c0.b1);
  out.c1.b2 = (uint8_t)(prev_even.c1.b2 ^ out.c0.b2);
  out.c1.b3 = (uint8_t)(prev_even.c1.b3 ^ out.c0.b3);
  out.c2.b0 = (uint8_t)(prev_even.c2.b0 ^ out.c1.b0);
  out.c2.b1 = (uint8_t)(prev_even.c2.b1 ^ out.c1.b1);
  out.c2.b2 = (uint8_t)(prev_even.c2.b2 ^ out.c1.b2);
  out.c2.b3 = (uint8_t)(prev_even.c2.b3 ^ out.c1.b3);
  out.c3.b0 = (uint8_t)(prev_even.c3.b0 ^ out.c2.b0);
  out.c3.b1 = (uint8_t)(prev_even.c3.b1 ^ out.c2.b1);
  out.c3.b2 = (uint8_t)(prev_even.c3.b2 ^ out.c2.b2);
  out.c3.b3 = (uint8_t)(prev_even.c3.b3 ^ out.c2.b3);
  return out;
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_KeyStepOdd(prev_odd, cur_even);
*/
static aes256_block_t aes256_key_step_odd_ref(aes256_block_t prev_odd, aes256_block_t cur_even) {
  aes256_word_t t = aes256_sub_word_ref(cur_even.c3);
  aes256_block_t out;
  out.c0.b0 = (uint8_t)(prev_odd.c0.b0 ^ t.b0);
  out.c0.b1 = (uint8_t)(prev_odd.c0.b1 ^ t.b1);
  out.c0.b2 = (uint8_t)(prev_odd.c0.b2 ^ t.b2);
  out.c0.b3 = (uint8_t)(prev_odd.c0.b3 ^ t.b3);
  out.c1.b0 = (uint8_t)(prev_odd.c1.b0 ^ out.c0.b0);
  out.c1.b1 = (uint8_t)(prev_odd.c1.b1 ^ out.c0.b1);
  out.c1.b2 = (uint8_t)(prev_odd.c1.b2 ^ out.c0.b2);
  out.c1.b3 = (uint8_t)(prev_odd.c1.b3 ^ out.c0.b3);
  out.c2.b0 = (uint8_t)(prev_odd.c2.b0 ^ out.c1.b0);
  out.c2.b1 = (uint8_t)(prev_odd.c2.b1 ^ out.c1.b1);
  out.c2.b2 = (uint8_t)(prev_odd.c2.b2 ^ out.c1.b2);
  out.c2.b3 = (uint8_t)(prev_odd.c2.b3 ^ out.c1.b3);
  out.c3.b0 = (uint8_t)(prev_odd.c3.b0 ^ out.c2.b0);
  out.c3.b1 = (uint8_t)(prev_odd.c3.b1 ^ out.c2.b1);
  out.c3.b2 = (uint8_t)(prev_odd.c3.b2 ^ out.c2.b2);
  out.c3.b3 = (uint8_t)(prev_odd.c3.b3 ^ out.c2.b3);
  return out;
}

/*@
  requires idx < 7;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (idx == 0 ? 0x01 :
                      idx == 1 ? 0x02 :
                      idx == 2 ? 0x04 :
                      idx == 3 ? 0x08 :
                      idx == 4 ? 0x10 :
                      idx == 5 ? 0x20 : 0x40);
*/
static uint8_t aes256_rcon_ref(uint32_t idx) {
  return AES256_RCON[idx];
}

/*@
  requires \valid(out);
  requires idx <= AES256_ROUNDS;
  terminates \true;
  exits \false;
  assigns out->rk[idx];
  ensures out->rk[idx] == blk;
  ensures \forall integer j; 0 <= j <= AES256_ROUNDS && j != idx ==>
            out->rk[j] == \old(out->rk[j]);
*/
static void aes256_rk_set_round(aes256_rk_t *out, uint32_t idx, aes256_block_t blk) {
  out->rk[idx] = blk;
}

/*@
  requires \valid(out);
  terminates \true;
  exits \false;
  assigns *out;
  ensures out->rk[0]  == k0;
  ensures out->rk[1]  == k1;
  ensures out->rk[2]  == k2;
  ensures out->rk[3]  == k3;
  ensures out->rk[4]  == k4;
  ensures out->rk[5]  == k5;
  ensures out->rk[6]  == k6;
  ensures out->rk[7]  == k7;
  ensures out->rk[8]  == k8;
  ensures out->rk[9]  == k9;
  ensures out->rk[10] == k10;
  ensures out->rk[11] == k11;
  ensures out->rk[12] == k12;
  ensures out->rk[13] == k13;
  ensures out->rk[14] == k14;
*/
static void aes256_rk_store_all(aes256_rk_t *out,
                                aes256_block_t k0,  aes256_block_t k1,  aes256_block_t k2,
                                aes256_block_t k3,  aes256_block_t k4,  aes256_block_t k5,
                                aes256_block_t k6,  aes256_block_t k7,  aes256_block_t k8,
                                aes256_block_t k9,  aes256_block_t k10, aes256_block_t k11,
                                aes256_block_t k12, aes256_block_t k13, aes256_block_t k14) {
  aes256_rk_set_round(out, 0U,  k0);
  aes256_rk_set_round(out, 1U,  k1);
  aes256_rk_set_round(out, 2U,  k2);
  aes256_rk_set_round(out, 3U,  k3);
  aes256_rk_set_round(out, 4U,  k4);
  aes256_rk_set_round(out, 5U,  k5);
  aes256_rk_set_round(out, 6U,  k6);
  aes256_rk_set_round(out, 7U,  k7);
  aes256_rk_set_round(out, 8U,  k8);
  aes256_rk_set_round(out, 9U,  k9);
  aes256_rk_set_round(out, 10U, k10);
  aes256_rk_set_round(out, 11U, k11);
  aes256_rk_set_round(out, 12U, k12);
  aes256_rk_set_round(out, 13U, k13);
  aes256_rk_set_round(out, 14U, k14);
}

void aes256_key_expand_ref_unsafe(aes256_key_t key, aes256_rk_t *out) {
  aes256_block_t k0;
  aes256_block_t k1;
  aes256_block_t k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14;

  k0.c0 = key.w0; k0.c1 = key.w1; k0.c2 = key.w2; k0.c3 = key.w3;
  k1.c0 = key.w4; k1.c1 = key.w5; k1.c2 = key.w6; k1.c3 = key.w7;
  /*@ assert k0 == AES256_KeyBlock0(k0, key); */
  /*@ assert k1 == AES256_KeyBlock1(k0, key); */
  k2  = aes256_key_step_even_ref(k0,  k1,  aes256_rcon_ref(0U));
  k3  = aes256_key_step_odd_ref (k1,  k2);
  k4  = aes256_key_step_even_ref(k2,  k3,  aes256_rcon_ref(1U));
  k5  = aes256_key_step_odd_ref (k3,  k4);
  k6  = aes256_key_step_even_ref(k4,  k5,  aes256_rcon_ref(2U));
  k7  = aes256_key_step_odd_ref (k5,  k6);
  k8  = aes256_key_step_even_ref(k6,  k7,  aes256_rcon_ref(3U));
  k9  = aes256_key_step_odd_ref (k7,  k8);
  k10 = aes256_key_step_even_ref(k8,  k9,  aes256_rcon_ref(4U));
  k11 = aes256_key_step_odd_ref (k9,  k10);
  k12 = aes256_key_step_even_ref(k10, k11, aes256_rcon_ref(5U));
  k13 = aes256_key_step_odd_ref (k11, k12);
  k14 = aes256_key_step_even_ref(k12, k13, aes256_rcon_ref(6U));

  aes256_rk_store_all(out, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_Round(s, rk);
*/
static aes256_block_t aes256_round_ref(aes256_block_t s, aes256_block_t rk) {
  return aes256_add_round_key(aes256_mix_columns(aes256_shift_rows(aes256_sub_bytes_ref(s))), rk);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_FinalRound(s, rk);
*/
static aes256_block_t aes256_final_round_ref(aes256_block_t s, aes256_block_t rk) {
  return aes256_add_round_key(aes256_shift_rows(aes256_sub_bytes_ref(s)), rk);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_InvRound(s, rk);
*/
static aes256_block_t aes256_inv_round_ref(aes256_block_t s, aes256_block_t rk) {
  return aes256_inv_mix_columns(aes256_add_round_key(aes256_inv_sub_bytes_ref(aes256_inv_shift_rows(s)), rk));
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_InvFinalRound(s, rk);
*/
static aes256_block_t aes256_inv_final_round_ref(aes256_block_t s, aes256_block_t rk) {
  return aes256_add_round_key(aes256_inv_sub_bytes_ref(aes256_inv_shift_rows(s)), rk);
}

aes256_block_t aes256_encrypt_block_ref_unsafe(const aes256_rk_t *rk, aes256_block_t plaintext) {
  aes256_block_t s = aes256_add_round_key(plaintext, rk->rk[0]);
  s = aes256_round_ref(s, rk->rk[1]);
  s = aes256_round_ref(s, rk->rk[2]);
  s = aes256_round_ref(s, rk->rk[3]);
  s = aes256_round_ref(s, rk->rk[4]);
  s = aes256_round_ref(s, rk->rk[5]);
  s = aes256_round_ref(s, rk->rk[6]);
  s = aes256_round_ref(s, rk->rk[7]);
  s = aes256_round_ref(s, rk->rk[8]);
  s = aes256_round_ref(s, rk->rk[9]);
  s = aes256_round_ref(s, rk->rk[10]);
  s = aes256_round_ref(s, rk->rk[11]);
  s = aes256_round_ref(s, rk->rk[12]);
  s = aes256_round_ref(s, rk->rk[13]);
  return aes256_final_round_ref(s, rk->rk[14]);
}

aes256_block_t aes256_decrypt_block_ref_unsafe(const aes256_rk_t *rk, aes256_block_t ciphertext) {
  aes256_block_t s = aes256_add_round_key(ciphertext, rk->rk[14]);
  s = aes256_inv_round_ref(s, rk->rk[13]);
  s = aes256_inv_round_ref(s, rk->rk[12]);
  s = aes256_inv_round_ref(s, rk->rk[11]);
  s = aes256_inv_round_ref(s, rk->rk[10]);
  s = aes256_inv_round_ref(s, rk->rk[9]);
  s = aes256_inv_round_ref(s, rk->rk[8]);
  s = aes256_inv_round_ref(s, rk->rk[7]);
  s = aes256_inv_round_ref(s, rk->rk[6]);
  s = aes256_inv_round_ref(s, rk->rk[5]);
  s = aes256_inv_round_ref(s, rk->rk[4]);
  s = aes256_inv_round_ref(s, rk->rk[3]);
  s = aes256_inv_round_ref(s, rk->rk[2]);
  s = aes256_inv_round_ref(s, rk->rk[1]);
  return aes256_inv_final_round_ref(s, rk->rk[0]);
}

aes256_block_t aes256_encrypt_oneshot_ref_unsafe(aes256_block_t plaintext, aes256_key_t key) {
  aes256_block_t k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14;
  aes256_block_t s;
  k0.c0 = key.w0; k0.c1 = key.w1; k0.c2 = key.w2; k0.c3 = key.w3;
  k1.c0 = key.w4; k1.c1 = key.w5; k1.c2 = key.w6; k1.c3 = key.w7;
  k2  = aes256_key_step_even_ref(k0,  k1,  aes256_rcon_ref(0U));
  k3  = aes256_key_step_odd_ref (k1,  k2);
  k4  = aes256_key_step_even_ref(k2,  k3,  aes256_rcon_ref(1U));
  k5  = aes256_key_step_odd_ref (k3,  k4);
  k6  = aes256_key_step_even_ref(k4,  k5,  aes256_rcon_ref(2U));
  k7  = aes256_key_step_odd_ref (k5,  k6);
  k8  = aes256_key_step_even_ref(k6,  k7,  aes256_rcon_ref(3U));
  k9  = aes256_key_step_odd_ref (k7,  k8);
  k10 = aes256_key_step_even_ref(k8,  k9,  aes256_rcon_ref(4U));
  k11 = aes256_key_step_odd_ref (k9,  k10);
  k12 = aes256_key_step_even_ref(k10, k11, aes256_rcon_ref(5U));
  k13 = aes256_key_step_odd_ref (k11, k12);
  k14 = aes256_key_step_even_ref(k12, k13, aes256_rcon_ref(6U));
  s = aes256_add_round_key(plaintext, k0);
  s = aes256_round_ref(s, k1);
  s = aes256_round_ref(s, k2);
  s = aes256_round_ref(s, k3);
  s = aes256_round_ref(s, k4);
  s = aes256_round_ref(s, k5);
  s = aes256_round_ref(s, k6);
  s = aes256_round_ref(s, k7);
  s = aes256_round_ref(s, k8);
  s = aes256_round_ref(s, k9);
  s = aes256_round_ref(s, k10);
  s = aes256_round_ref(s, k11);
  s = aes256_round_ref(s, k12);
  s = aes256_round_ref(s, k13);
  return aes256_final_round_ref(s, k14);
}

aes256_block_t aes256_decrypt_oneshot_ref_unsafe(aes256_block_t ciphertext, aes256_key_t key) {
  aes256_block_t k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14;
  aes256_block_t s;
  k0.c0 = key.w0; k0.c1 = key.w1; k0.c2 = key.w2; k0.c3 = key.w3;
  k1.c0 = key.w4; k1.c1 = key.w5; k1.c2 = key.w6; k1.c3 = key.w7;
  k2  = aes256_key_step_even_ref(k0,  k1,  aes256_rcon_ref(0U));
  k3  = aes256_key_step_odd_ref (k1,  k2);
  k4  = aes256_key_step_even_ref(k2,  k3,  aes256_rcon_ref(1U));
  k5  = aes256_key_step_odd_ref (k3,  k4);
  k6  = aes256_key_step_even_ref(k4,  k5,  aes256_rcon_ref(2U));
  k7  = aes256_key_step_odd_ref (k5,  k6);
  k8  = aes256_key_step_even_ref(k6,  k7,  aes256_rcon_ref(3U));
  k9  = aes256_key_step_odd_ref (k7,  k8);
  k10 = aes256_key_step_even_ref(k8,  k9,  aes256_rcon_ref(4U));
  k11 = aes256_key_step_odd_ref (k9,  k10);
  k12 = aes256_key_step_even_ref(k10, k11, aes256_rcon_ref(5U));
  k13 = aes256_key_step_odd_ref (k11, k12);
  k14 = aes256_key_step_even_ref(k12, k13, aes256_rcon_ref(6U));
  s = aes256_add_round_key(ciphertext, k14);
  s = aes256_inv_round_ref(s, k13);
  s = aes256_inv_round_ref(s, k12);
  s = aes256_inv_round_ref(s, k11);
  s = aes256_inv_round_ref(s, k10);
  s = aes256_inv_round_ref(s, k9);
  s = aes256_inv_round_ref(s, k8);
  s = aes256_inv_round_ref(s, k7);
  s = aes256_inv_round_ref(s, k6);
  s = aes256_inv_round_ref(s, k5);
  s = aes256_inv_round_ref(s, k4);
  s = aes256_inv_round_ref(s, k3);
  s = aes256_inv_round_ref(s, k2);
  s = aes256_inv_round_ref(s, k1);
  return aes256_inv_final_round_ref(s, k0);
}

/* ============================================================================
 * Constant-time, table-free, branchless algebraic GF(2^8), S-Box & AES-256
 * (ZERO secret-indexed table lookups)
 * ============================================================================ */

/*@
  requires bit < 8;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == ((((b >> bit) & 1) != 0) ? val : 0);
*/
static uint8_t aes256_gf_mul_bit_ct(uint8_t val, uint8_t b, uint8_t bit) {
  uint32_t sel = (((uint32_t)b) >> (uint32_t)bit) & 1U;
  /*@ assert sel == 0 || sel == 1; */
  uint8_t mask = (uint8_t)((0U - sel) & 0xFFU);
  return (uint8_t)(val & mask);
}

/*@
  requires bit < 8;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == ((((acc << 1) & 0xff) ^ (((acc & 0x80) != 0) ? 0x1b : 0)) ^
                      ((((b >> bit) & 1) != 0) ? a : 0));
*/
static uint8_t aes256_gf_mul_step_ct(uint8_t acc, uint8_t a, uint8_t b, uint8_t bit) {
  uint8_t xt = aes256_xtime_ct(acc);
  uint8_t term = aes256_gf_mul_bit_ct(a, b, bit);
  return (uint8_t)(xt ^ term);
}

uint8_t aes256_gf_mul_ct(uint8_t a, uint8_t b) {
  uint8_t m = aes256_gf_mul_bit_ct(a, b, 7U);
  m = aes256_gf_mul_step_ct(m, a, b, 6U);
  m = aes256_gf_mul_step_ct(m, a, b, 5U);
  m = aes256_gf_mul_step_ct(m, a, b, 4U);
  m = aes256_gf_mul_step_ct(m, a, b, 3U);
  m = aes256_gf_mul_step_ct(m, a, b, 2U);
  m = aes256_gf_mul_step_ct(m, a, b, 1U);
  return aes256_gf_mul_step_ct(m, a, b, 0U);
}

uint8_t aes256_gf_inv_ct(uint8_t x) {
  uint8_t x2 = aes256_gf_mul_ct(x, x);
  uint8_t x3 = aes256_gf_mul_ct(x2, x);
  uint8_t x6 = aes256_gf_mul_ct(x3, x3);
  uint8_t x12 = aes256_gf_mul_ct(x6, x6);
  uint8_t x14 = aes256_gf_mul_ct(x12, x2);
  uint8_t x15 = aes256_gf_mul_ct(x14, x);
  uint8_t x30 = aes256_gf_mul_ct(x15, x15);
  uint8_t x60 = aes256_gf_mul_ct(x30, x30);
  uint8_t x120 = aes256_gf_mul_ct(x60, x60);
  uint8_t x240 = aes256_gf_mul_ct(x120, x120);
  return aes256_gf_mul_ct(x240, x14);
}

uint8_t aes256_sbox_ct(uint8_t x) {
  uint32_t y = (uint32_t)aes256_gf_inv_ct(x);
  uint32_t r1 = ((y << 1U) | (y >> 7U)) & 0xFFU;
  uint32_t r2 = ((y << 2U) | (y >> 6U)) & 0xFFU;
  uint32_t r3 = ((y << 3U) | (y >> 5U)) & 0xFFU;
  uint32_t r4 = ((y << 4U) | (y >> 4U)) & 0xFFU;
  return (uint8_t)((y ^ r1 ^ r2 ^ r3 ^ r4 ^ 0x63U) & 0xFFU);
}

uint8_t aes256_inv_sbox_ct(uint8_t x) {
  uint32_t v = (uint32_t)x;
  uint32_t r1 = ((v << 1U) | (v >> 7U)) & 0xFFU;
  uint32_t r3 = ((v << 3U) | (v >> 5U)) & 0xFFU;
  uint32_t r6 = ((v << 6U) | (v >> 2U)) & 0xFFU;
  uint8_t pre = (uint8_t)((r1 ^ r3 ^ r6 ^ 0x05U) & 0xFFU);
  return aes256_gf_inv_ct(pre);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_SubWord(w);
*/
static aes256_word_t aes256_sub_word_ct(aes256_word_t w) {
  aes256_word_t out;
  out.b0 = aes256_sbox_ct(w.b0);
  out.b1 = aes256_sbox_ct(w.b1);
  out.b2 = aes256_sbox_ct(w.b2);
  out.b3 = aes256_sbox_ct(w.b3);
  return out;
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_SubBytes(s);
*/
static aes256_block_t aes256_sub_bytes_ct(aes256_block_t s) {
  aes256_block_t out;
  out.c0 = aes256_sub_word_ct(s.c0);
  out.c1 = aes256_sub_word_ct(s.c1);
  out.c2 = aes256_sub_word_ct(s.c2);
  out.c3 = aes256_sub_word_ct(s.c3);
  return out;
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_InvSubBytes(s);
*/
static aes256_block_t aes256_inv_sub_bytes_ct(aes256_block_t s) {
  aes256_block_t out;
  out.c0.b0 = aes256_inv_sbox_ct(s.c0.b0);
  out.c0.b1 = aes256_inv_sbox_ct(s.c0.b1);
  out.c0.b2 = aes256_inv_sbox_ct(s.c0.b2);
  out.c0.b3 = aes256_inv_sbox_ct(s.c0.b3);
  out.c1.b0 = aes256_inv_sbox_ct(s.c1.b0);
  out.c1.b1 = aes256_inv_sbox_ct(s.c1.b1);
  out.c1.b2 = aes256_inv_sbox_ct(s.c1.b2);
  out.c1.b3 = aes256_inv_sbox_ct(s.c1.b3);
  out.c2.b0 = aes256_inv_sbox_ct(s.c2.b0);
  out.c2.b1 = aes256_inv_sbox_ct(s.c2.b1);
  out.c2.b2 = aes256_inv_sbox_ct(s.c2.b2);
  out.c2.b3 = aes256_inv_sbox_ct(s.c2.b3);
  out.c3.b0 = aes256_inv_sbox_ct(s.c3.b0);
  out.c3.b1 = aes256_inv_sbox_ct(s.c3.b1);
  out.c3.b2 = aes256_inv_sbox_ct(s.c3.b2);
  out.c3.b3 = aes256_inv_sbox_ct(s.c3.b3);
  return out;
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_KeyStepEven(prev_even, prev_odd, rcon);
*/
static aes256_block_t aes256_key_step_even_ct(aes256_block_t prev_even, aes256_block_t prev_odd, uint8_t rcon) {
  aes256_word_t sw = aes256_sub_word_ct(aes256_rot_word(prev_odd.c3));
  aes256_word_t t;
  aes256_block_t out;
  t.b0 = (uint8_t)(sw.b0 ^ rcon);
  t.b1 = sw.b1;
  t.b2 = sw.b2;
  t.b3 = sw.b3;
  out.c0.b0 = (uint8_t)(prev_even.c0.b0 ^ t.b0);
  out.c0.b1 = (uint8_t)(prev_even.c0.b1 ^ t.b1);
  out.c0.b2 = (uint8_t)(prev_even.c0.b2 ^ t.b2);
  out.c0.b3 = (uint8_t)(prev_even.c0.b3 ^ t.b3);
  out.c1.b0 = (uint8_t)(prev_even.c1.b0 ^ out.c0.b0);
  out.c1.b1 = (uint8_t)(prev_even.c1.b1 ^ out.c0.b1);
  out.c1.b2 = (uint8_t)(prev_even.c1.b2 ^ out.c0.b2);
  out.c1.b3 = (uint8_t)(prev_even.c1.b3 ^ out.c0.b3);
  out.c2.b0 = (uint8_t)(prev_even.c2.b0 ^ out.c1.b0);
  out.c2.b1 = (uint8_t)(prev_even.c2.b1 ^ out.c1.b1);
  out.c2.b2 = (uint8_t)(prev_even.c2.b2 ^ out.c1.b2);
  out.c2.b3 = (uint8_t)(prev_even.c2.b3 ^ out.c1.b3);
  out.c3.b0 = (uint8_t)(prev_even.c3.b0 ^ out.c2.b0);
  out.c3.b1 = (uint8_t)(prev_even.c3.b1 ^ out.c2.b1);
  out.c3.b2 = (uint8_t)(prev_even.c3.b2 ^ out.c2.b2);
  out.c3.b3 = (uint8_t)(prev_even.c3.b3 ^ out.c2.b3);
  return out;
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_KeyStepOdd(prev_odd, cur_even);
*/
static aes256_block_t aes256_key_step_odd_ct(aes256_block_t prev_odd, aes256_block_t cur_even) {
  aes256_word_t t = aes256_sub_word_ct(cur_even.c3);
  aes256_block_t out;
  out.c0.b0 = (uint8_t)(prev_odd.c0.b0 ^ t.b0);
  out.c0.b1 = (uint8_t)(prev_odd.c0.b1 ^ t.b1);
  out.c0.b2 = (uint8_t)(prev_odd.c0.b2 ^ t.b2);
  out.c0.b3 = (uint8_t)(prev_odd.c0.b3 ^ t.b3);
  out.c1.b0 = (uint8_t)(prev_odd.c1.b0 ^ out.c0.b0);
  out.c1.b1 = (uint8_t)(prev_odd.c1.b1 ^ out.c0.b1);
  out.c1.b2 = (uint8_t)(prev_odd.c1.b2 ^ out.c0.b2);
  out.c1.b3 = (uint8_t)(prev_odd.c1.b3 ^ out.c0.b3);
  out.c2.b0 = (uint8_t)(prev_odd.c2.b0 ^ out.c1.b0);
  out.c2.b1 = (uint8_t)(prev_odd.c2.b1 ^ out.c1.b1);
  out.c2.b2 = (uint8_t)(prev_odd.c2.b2 ^ out.c1.b2);
  out.c2.b3 = (uint8_t)(prev_odd.c2.b3 ^ out.c1.b3);
  out.c3.b0 = (uint8_t)(prev_odd.c3.b0 ^ out.c2.b0);
  out.c3.b1 = (uint8_t)(prev_odd.c3.b1 ^ out.c2.b1);
  out.c3.b2 = (uint8_t)(prev_odd.c3.b2 ^ out.c2.b2);
  out.c3.b3 = (uint8_t)(prev_odd.c3.b3 ^ out.c2.b3);
  return out;
}

void aes256_key_expand_ct(aes256_key_t key, aes256_rk_t *out) {
  aes256_block_t k0;
  aes256_block_t k1;
  aes256_block_t k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14;

  k0.c0 = key.w0; k0.c1 = key.w1; k0.c2 = key.w2; k0.c3 = key.w3;
  k1.c0 = key.w4; k1.c1 = key.w5; k1.c2 = key.w6; k1.c3 = key.w7;
  /*@ assert k0 == AES256_KeyBlock0(k0, key); */
  /*@ assert k1 == AES256_KeyBlock1(k0, key); */
  k2  = aes256_key_step_even_ct(k0,  k1,  0x01U);
  k3  = aes256_key_step_odd_ct (k1,  k2);
  k4  = aes256_key_step_even_ct(k2,  k3,  0x02U);
  k5  = aes256_key_step_odd_ct (k3,  k4);
  k6  = aes256_key_step_even_ct(k4,  k5,  0x04U);
  k7  = aes256_key_step_odd_ct (k5,  k6);
  k8  = aes256_key_step_even_ct(k6,  k7,  0x08U);
  k9  = aes256_key_step_odd_ct (k7,  k8);
  k10 = aes256_key_step_even_ct(k8,  k9,  0x10U);
  k11 = aes256_key_step_odd_ct (k9,  k10);
  k12 = aes256_key_step_even_ct(k10, k11, 0x20U);
  k13 = aes256_key_step_odd_ct (k11, k12);
  k14 = aes256_key_step_even_ct(k12, k13, 0x40U);

  aes256_rk_store_all(out, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_Round(s, rk);
*/
static aes256_block_t aes256_round_ct(aes256_block_t s, aes256_block_t rk) {
  return aes256_add_round_key(aes256_mix_columns(aes256_shift_rows(aes256_sub_bytes_ct(s))), rk);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_FinalRound(s, rk);
*/
static aes256_block_t aes256_final_round_ct(aes256_block_t s, aes256_block_t rk) {
  return aes256_add_round_key(aes256_shift_rows(aes256_sub_bytes_ct(s)), rk);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_InvRound(s, rk);
*/
static aes256_block_t aes256_inv_round_ct(aes256_block_t s, aes256_block_t rk) {
  return aes256_inv_mix_columns(aes256_add_round_key(aes256_inv_sub_bytes_ct(aes256_inv_shift_rows(s)), rk));
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == AES256_InvFinalRound(s, rk);
*/
static aes256_block_t aes256_inv_final_round_ct(aes256_block_t s, aes256_block_t rk) {
  return aes256_add_round_key(aes256_inv_sub_bytes_ct(aes256_inv_shift_rows(s)), rk);
}

aes256_block_t aes256_encrypt_block_ct(const aes256_rk_t *rk, aes256_block_t plaintext) {
  aes256_block_t s = aes256_add_round_key(plaintext, rk->rk[0]);
  s = aes256_round_ct(s, rk->rk[1]);
  s = aes256_round_ct(s, rk->rk[2]);
  s = aes256_round_ct(s, rk->rk[3]);
  s = aes256_round_ct(s, rk->rk[4]);
  s = aes256_round_ct(s, rk->rk[5]);
  s = aes256_round_ct(s, rk->rk[6]);
  s = aes256_round_ct(s, rk->rk[7]);
  s = aes256_round_ct(s, rk->rk[8]);
  s = aes256_round_ct(s, rk->rk[9]);
  s = aes256_round_ct(s, rk->rk[10]);
  s = aes256_round_ct(s, rk->rk[11]);
  s = aes256_round_ct(s, rk->rk[12]);
  s = aes256_round_ct(s, rk->rk[13]);
  return aes256_final_round_ct(s, rk->rk[14]);
}

aes256_block_t aes256_decrypt_block_ct(const aes256_rk_t *rk, aes256_block_t ciphertext) {
  aes256_block_t s = aes256_add_round_key(ciphertext, rk->rk[14]);
  s = aes256_inv_round_ct(s, rk->rk[13]);
  s = aes256_inv_round_ct(s, rk->rk[12]);
  s = aes256_inv_round_ct(s, rk->rk[11]);
  s = aes256_inv_round_ct(s, rk->rk[10]);
  s = aes256_inv_round_ct(s, rk->rk[9]);
  s = aes256_inv_round_ct(s, rk->rk[8]);
  s = aes256_inv_round_ct(s, rk->rk[7]);
  s = aes256_inv_round_ct(s, rk->rk[6]);
  s = aes256_inv_round_ct(s, rk->rk[5]);
  s = aes256_inv_round_ct(s, rk->rk[4]);
  s = aes256_inv_round_ct(s, rk->rk[3]);
  s = aes256_inv_round_ct(s, rk->rk[2]);
  s = aes256_inv_round_ct(s, rk->rk[1]);
  return aes256_inv_final_round_ct(s, rk->rk[0]);
}

aes256_block_t aes256_encrypt_oneshot_ct(aes256_block_t plaintext, aes256_key_t key) {
  aes256_block_t k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14;
  aes256_block_t s;
  k0.c0 = key.w0; k0.c1 = key.w1; k0.c2 = key.w2; k0.c3 = key.w3;
  k1.c0 = key.w4; k1.c1 = key.w5; k1.c2 = key.w6; k1.c3 = key.w7;
  k2  = aes256_key_step_even_ct(k0,  k1,  0x01U);
  k3  = aes256_key_step_odd_ct (k1,  k2);
  k4  = aes256_key_step_even_ct(k2,  k3,  0x02U);
  k5  = aes256_key_step_odd_ct (k3,  k4);
  k6  = aes256_key_step_even_ct(k4,  k5,  0x04U);
  k7  = aes256_key_step_odd_ct (k5,  k6);
  k8  = aes256_key_step_even_ct(k6,  k7,  0x08U);
  k9  = aes256_key_step_odd_ct (k7,  k8);
  k10 = aes256_key_step_even_ct(k8,  k9,  0x10U);
  k11 = aes256_key_step_odd_ct (k9,  k10);
  k12 = aes256_key_step_even_ct(k10, k11, 0x20U);
  k13 = aes256_key_step_odd_ct (k11, k12);
  k14 = aes256_key_step_even_ct(k12, k13, 0x40U);
  s = aes256_add_round_key(plaintext, k0);
  s = aes256_round_ct(s, k1);
  s = aes256_round_ct(s, k2);
  s = aes256_round_ct(s, k3);
  s = aes256_round_ct(s, k4);
  s = aes256_round_ct(s, k5);
  s = aes256_round_ct(s, k6);
  s = aes256_round_ct(s, k7);
  s = aes256_round_ct(s, k8);
  s = aes256_round_ct(s, k9);
  s = aes256_round_ct(s, k10);
  s = aes256_round_ct(s, k11);
  s = aes256_round_ct(s, k12);
  s = aes256_round_ct(s, k13);
  return aes256_final_round_ct(s, k14);
}

aes256_block_t aes256_decrypt_oneshot_ct(aes256_block_t ciphertext, aes256_key_t key) {
  aes256_block_t k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14;
  aes256_block_t s;
  k0.c0 = key.w0; k0.c1 = key.w1; k0.c2 = key.w2; k0.c3 = key.w3;
  k1.c0 = key.w4; k1.c1 = key.w5; k1.c2 = key.w6; k1.c3 = key.w7;
  k2  = aes256_key_step_even_ct(k0,  k1,  0x01U);
  k3  = aes256_key_step_odd_ct (k1,  k2);
  k4  = aes256_key_step_even_ct(k2,  k3,  0x02U);
  k5  = aes256_key_step_odd_ct (k3,  k4);
  k6  = aes256_key_step_even_ct(k4,  k5,  0x04U);
  k7  = aes256_key_step_odd_ct (k5,  k6);
  k8  = aes256_key_step_even_ct(k6,  k7,  0x08U);
  k9  = aes256_key_step_odd_ct (k7,  k8);
  k10 = aes256_key_step_even_ct(k8,  k9,  0x10U);
  k11 = aes256_key_step_odd_ct (k9,  k10);
  k12 = aes256_key_step_even_ct(k10, k11, 0x20U);
  k13 = aes256_key_step_odd_ct (k11, k12);
  k14 = aes256_key_step_even_ct(k12, k13, 0x40U);
  s = aes256_add_round_key(ciphertext, k14);
  s = aes256_inv_round_ct(s, k13);
  s = aes256_inv_round_ct(s, k12);
  s = aes256_inv_round_ct(s, k11);
  s = aes256_inv_round_ct(s, k10);
  s = aes256_inv_round_ct(s, k9);
  s = aes256_inv_round_ct(s, k8);
  s = aes256_inv_round_ct(s, k7);
  s = aes256_inv_round_ct(s, k6);
  s = aes256_inv_round_ct(s, k5);
  s = aes256_inv_round_ct(s, k4);
  s = aes256_inv_round_ct(s, k3);
  s = aes256_inv_round_ct(s, k2);
  s = aes256_inv_round_ct(s, k1);
  return aes256_inv_final_round_ct(s, k0);
}

/* ============================================================================
 * Deterministic Frama-C WP Proof Strategies for Constant-Time S-Box Closure
 * (0 axioms: exhaustively enumerates all 256 uint8_t values purely in WP Qed)
 * ============================================================================ */

/*@
  strategy FoldGFMul:
    \tactic("Wp.unfold", \ingoal(L_AES256_GFMul(_,_)), \children(FoldGFMul)),
    \tactic("Wp.unfold", \ingoal(L_AES256_GFInv(_)), \children(FoldGFMul)),
    \tactic("Wp.unfold", \ingoal(L_AES256_SBox(_)), \children(FoldGFMul)),
    \tactic("Wp.unfold", \ingoal(L_AES256_InvSBox(_)), \children(FoldGFMul)),
    \tactic("Wp.compute", \goal(_));

  strategy EnumInv:
    \tactic("Wp.range", \ingoal(L_AES256_GFInv(x)), \select(x), \param("inf", 0), \param("sup", 255), \children(FoldGFMul));

  strategy EnumSBox:
    \tactic("Wp.range", \ingoal(L_AES256_SBox(x)), \select(x), \param("inf", 0), \param("sup", 255), \children(FoldGFMul));

  strategy EnumInvSBox:
    \tactic("Wp.range", \ingoal(L_AES256_InvSBox(x)), \select(x), \param("inf", 0), \param("sup", 255), \children(FoldGFMul));

  proof EnumInv: aes256_gf_inv_ct;
  proof EnumSBox: aes256_sbox_ct;
  proof EnumInvSBox: aes256_inv_sbox_ct;
*/
