/* Pure ISO C99 implementation of Layer 2: NIST SP 800-38D GF(2^128) branchless
 * constant-time multiplication over (uint64_t hi, uint64_t lo), GHASH universal
 * authenticator, and inc32 counter increment modulo 2^32.
 *
 * Verified against closed, zero-axiom ACSL contracts in ghash_gf128_spec.h.
 */
#include "ghash_gf128_spec.h"

/*@
  requires \valid_read(p + (0 .. 7));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == GF128_LoadU64BE(p);
*/
static uint64_t gf128_load_u64_be(const uint8_t p[8]) {
  return (uint64_t)p[0] * 72057594037927936ULL +
         (uint64_t)p[1] * 281474976710656ULL   +
         (uint64_t)p[2] * 1099511627776ULL     +
         (uint64_t)p[3] * 4294967296ULL        +
         (uint64_t)p[4] * 16777216ULL          +
         (uint64_t)p[5] * 65536ULL             +
         (uint64_t)p[6] * 256ULL               +
         (uint64_t)p[7];
}

/*@
  requires \valid(out + (0 .. 7));
  terminates \true;
  exits \false;
  assigns out[0 .. 7];
  ensures out[0] == (uint8_t)(((integer)v / 72057594037927936) % 256);
  ensures out[1] == (uint8_t)(((integer)v / 281474976710656)   % 256);
  ensures out[2] == (uint8_t)(((integer)v / 1099511627776)     % 256);
  ensures out[3] == (uint8_t)(((integer)v / 4294967296)        % 256);
  ensures out[4] == (uint8_t)(((integer)v / 16777216)          % 256);
  ensures out[5] == (uint8_t)(((integer)v / 65536)             % 256);
  ensures out[6] == (uint8_t)(((integer)v / 256)               % 256);
  ensures out[7] == (uint8_t)( (integer)v                      % 256);
  ensures GF128_LoadU64BE(out) == v;
*/
static void gf128_store_u64_be(uint64_t v, uint8_t out[8]) {
  uint64_t q7 = v / 256ULL;
  uint64_t q6 = q7 / 256ULL;
  uint64_t q5 = q6 / 256ULL;
  uint64_t q4 = q5 / 256ULL;
  uint64_t q3 = q4 / 256ULL;
  uint64_t q2 = q3 / 256ULL;
  uint64_t q1 = q2 / 256ULL;

  out[7] = (uint8_t)(v  % 256ULL);
  out[6] = (uint8_t)(q7 % 256ULL);
  out[5] = (uint8_t)(q6 % 256ULL);
  out[4] = (uint8_t)(q5 % 256ULL);
  out[3] = (uint8_t)(q4 % 256ULL);
  out[2] = (uint8_t)(q3 % 256ULL);
  out[1] = (uint8_t)(q2 % 256ULL);
  out[0] = (uint8_t)(q1 % 256ULL);
  /*@ assert (integer)v == (integer)q7 * 256 + (integer)out[7]; */
  /*@ assert (integer)q7 == (integer)q6 * 256 + (integer)out[6]; */
  /*@ assert (integer)q6 == (integer)q5 * 256 + (integer)out[5]; */
  /*@ assert (integer)q5 == (integer)q4 * 256 + (integer)out[4]; */
  /*@ assert (integer)q4 == (integer)q3 * 256 + (integer)out[3]; */
  /*@ assert (integer)q3 == (integer)q2 * 256 + (integer)out[2]; */
  /*@ assert (integer)q2 == (integer)q1 * 256 + (integer)out[1]; */
  /*@ assert (integer)q1 == (integer)out[0]; */
}

gf128_t gf128_from_bytes(const uint8_t in[16]) {
  gf128_t out;
  out.hi = gf128_load_u64_be(in);
  out.lo = gf128_load_u64_be(in + 8);
  return out;
}

void gf128_to_bytes(gf128_t x, uint8_t out[16]) {
  gf128_store_u64_be(x.hi, out);
  gf128_store_u64_be(x.lo, out + 8);
  /*@ assert \forall integer i; 0 <= i < 16 ==>
    (i == 0  || i == 1  || i == 2  || i == 3  ||
     i == 4  || i == 5  || i == 6  || i == 7  ||
     i == 8  || i == 9  || i == 10 || i == 11 ||
     i == 12 || i == 13 || i == 14 || i == 15); */
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == GF128_StepV(v);
*/
static gf128_t gf128_step_v_ct(gf128_t v) {
  uint64_t lsb = v.lo & 1ULL;
  uint64_t rm = 0ULL - lsb;
  uint64_t carry = v.hi & 1ULL;
  gf128_t out;
  /*@ assert lsb == 0ULL || lsb == 1ULL; */
  /*@ assert (GCM_GF128_R_HI & rm) == ((lsb != 0) ? 0xE100000000000000 : 0); */
  out.lo = (v.lo >> 1U) | (carry << 63U);
  out.hi = (v.hi >> 1U) ^ (GCM_GF128_R_HI & rm);
  return out;
}

/*@
  requires bit == 0 || bit == 1;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == GF128_StepZ(z, v, bit);
*/
static gf128_t gf128_step_z_ct(gf128_t z, gf128_t v, uint64_t bit) {
  uint64_t m = 0ULL - bit;
  gf128_t out;
  /*@ assert (v.hi & m) == ((bit != 0) ? v.hi : 0); */
  /*@ assert (v.lo & m) == ((bit != 0) ? v.lo : 0); */
  out.hi = z.hi ^ (v.hi & m);
  out.lo = z.lo ^ (v.lo & m);
  return out;
}

/*@ ghost
/@
  requires 0 <= k < 64;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures GF128_WordMulZ(z0, v0, (integer)w, (integer)k + 1) ==
          GF128_StepZ(GF128_WordMulZ(z0, v0, (integer)w, (integer)k),
                      GF128_VState(v0, (integer)k),
                      GF128_WordBit((integer)w, (integer)k));
@/
static void ghost_gf128_word_mul_step(gf128_t z0, gf128_t v0, uint64_t w, uint32_t k) {
  (void)z0;
  (void)v0;
  (void)w;
  (void)k;
}
*/

gf128_t gf128_mul_ct(gf128_t x, gf128_t y) {
  gf128_t z;
  gf128_t v;
  uint32_t i;

  z.hi = 0ULL;
  z.lo = 0ULL;
  v = y;
  /*@ ghost gf128_t z0 = z; */
  /*@ assert z0 == GF128_Zero(y); */

  /* Upper 64 bits of x (bit 63 down to bit 0) */
  /*@
    loop invariant 0 <= i <= 64;
    loop invariant v == GF128_VState(y, i);
    loop invariant z == GF128_WordMulZ(z0, y, (integer)x.hi, i);
    loop assigns i, z, v;
    loop variant 64 - i;
  */
  for (i = 0U; i < 64U; i++) {
    uint64_t bit = (x.hi >> (63U - i)) & 1ULL;
    /*@ assert bit == 0ULL || bit == 1ULL; */
    /*@ assert (integer)bit == GF128_WordBit((integer)x.hi, i); */
    /*@ ghost ghost_gf128_word_mul_step(z0, y, x.hi, i); */
    z = gf128_step_z_ct(z, v, bit);
    v = gf128_step_v_ct(v);
  }

  /*@ ghost gf128_t z1 = z; */
  /*@ ghost gf128_t v1 = v; */

  /* Lower 64 bits of x (bit 63 down to bit 0) */
  /*@
    loop invariant 0 <= i <= 64;
    loop invariant v == GF128_VState(v1, i);
    loop invariant z == GF128_WordMulZ(z1, v1, (integer)x.lo, i);
    loop assigns i, z, v;
    loop variant 64 - i;
  */
  for (i = 0U; i < 64U; i++) {
    uint64_t bit = (x.lo >> (63U - i)) & 1ULL;
    /*@ assert bit == 0ULL || bit == 1ULL; */
    /*@ assert (integer)bit == GF128_WordBit((integer)x.lo, i); */
    /*@ ghost ghost_gf128_word_mul_step(z1, v1, x.lo, i); */
    z = gf128_step_z_ct(z, v, bit);
    v = gf128_step_v_ct(v);
  }

  return z;
}

gf128_t ghash_update_block(gf128_t h, gf128_t y, const uint8_t block[16]) {
  gf128_t b = gf128_from_bytes(block);
  gf128_t x;
  x.hi = y.hi ^ b.hi;
  x.lo = y.lo ^ b.lo;
  return gf128_mul_ct(x, h);
}

/*@
  requires len <= GCM_MAX_AAD_BYTES || len <= GCM_MAX_PT_BYTES;
  requires len > 0 ==> \valid_read(data + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == GHASH_Absorb(h, y, data, len, GHASH_NumBlocks(len));
*/
static gf128_t ghash_absorb_bytes(gf128_t h, gf128_t y,
                                  const uint8_t *data, uint32_t len) {
  uint32_t nblocks = (len / 16U) + (((len % 16U) != 0U) ? 1U : 0U);
  uint32_t blk_idx;
  gf128_t acc = y;

  /*@
    loop invariant 0 <= blk_idx <= nblocks;
    loop invariant acc == GHASH_Absorb{Pre}(h, y, data, len, blk_idx);
    loop assigns blk_idx, acc;
    loop variant nblocks - blk_idx;
  */
  for (blk_idx = 0U; blk_idx < nblocks; blk_idx++) {
    uint8_t block[16];
    uint32_t offset = blk_idx * 16U;
    uint32_t j;

    /*@
      loop invariant 0 <= j <= 16;
      loop invariant \forall integer k; 0 <= k < j ==>
        block[k] == GHASH_PaddedByte{Pre}(data, len, offset + k);
      loop assigns j, block[0 .. 15];
      loop variant 16 - j;
    */
    for (j = 0U; j < 16U; j++) {
      uint32_t pos = offset + j;
      if (pos < len) {
        block[j] = data[pos];
      } else {
        block[j] = 0U;
      }
    }

    /*@ assert (integer)offset == (integer)blk_idx * 16; */
    /*@ assert GF128_LoadU64BE(&block[0])     == GHASH_PaddedU64BE{Pre}(data, len, (integer)blk_idx * 16); */
    /*@ assert GF128_LoadU64BE(&block[0] + 8) == GHASH_PaddedU64BE{Pre}(data, len, (integer)blk_idx * 16 + 8); */
    acc = ghash_update_block(h, acc, block);
    /*@ assert acc == GHASH_Absorb{Pre}(h, y, data, len, (integer)blk_idx + 1); */
  }

  return acc;
}

void ghash_compute(const uint8_t h_bytes[16],
                   const uint8_t *aad, uint32_t aad_len,
                   const uint8_t *ct,  uint32_t ct_len,
                   uint8_t out[16]) {
  gf128_t h = gf128_from_bytes(h_bytes);
  gf128_t y;
  gf128_t len_val;
  uint8_t len_block[16];

  y.hi = 0ULL;
  y.lo = 0ULL;

  y = ghash_absorb_bytes(h, y, aad, aad_len);
  y = ghash_absorb_bytes(h, y, ct,  ct_len);

  len_val.hi = (uint64_t)aad_len * 8ULL;
  len_val.lo = (uint64_t)ct_len  * 8ULL;
  gf128_to_bytes(len_val, len_block);
  y = ghash_update_block(h, y, len_block);

  gf128_to_bytes(y, out);
}

void gcm_inc32(const uint8_t in[16], uint8_t out[16]) {
  uint8_t p0  = in[0];
  uint8_t p1  = in[1];
  uint8_t p2  = in[2];
  uint8_t p3  = in[3];
  uint8_t p4  = in[4];
  uint8_t p5  = in[5];
  uint8_t p6  = in[6];
  uint8_t p7  = in[7];
  uint8_t p8  = in[8];
  uint8_t p9  = in[9];
  uint8_t p10 = in[10];
  uint8_t p11 = in[11];

  uint32_t ctr = (uint32_t)in[12] * 16777216U +
                 (uint32_t)in[13] * 65536U +
                 (uint32_t)in[14] * 256U +
                 (uint32_t)in[15];
  uint32_t next = (uint32_t)(ctr + 1U);
  uint32_t q3 = next / 256U;
  uint32_t q2 = q3 / 256U;
  uint32_t q1 = q2 / 256U;

  out[0]  = p0;
  out[1]  = p1;
  out[2]  = p2;
  out[3]  = p3;
  out[4]  = p4;
  out[5]  = p5;
  out[6]  = p6;
  out[7]  = p7;
  out[8]  = p8;
  out[9]  = p9;
  out[10] = p10;
  out[11] = p11;

  out[15] = (uint8_t)(next % 256U);
  out[14] = (uint8_t)(q3   % 256U);
  out[13] = (uint8_t)(q2   % 256U);
  out[12] = (uint8_t)(q1   % 256U);
  /*@ assert (integer)next == (integer)q3 * 256 + (integer)out[15]; */
  /*@ assert (integer)q3   == (integer)q2 * 256 + (integer)out[14]; */
  /*@ assert (integer)q2   == (integer)q1 * 256 + (integer)out[13]; */
  /*@ assert (integer)q1   == (integer)out[12]; */
}
