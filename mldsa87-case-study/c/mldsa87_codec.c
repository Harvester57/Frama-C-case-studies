/*
 * mldsa87_codec.c -- Pure ISO C99 FIPS 204 ML-DSA-87 bit-packing codecs
 * (t1, t0, strict eta2, w1, z20, strict HintBitPack/HintBitUnpack),
 * polynomial rounding/hint helpers, and bounded streaming SHAKE128/256
 * rejection samplers (RejNTTPoly, RejBoundedPoly, ExpandMask, SampleInBall).
 *
 * Constant-time scope: bit-packing codecs, polynomial rounding/hints, and
 * ExpandMask are branchless over secret values. Per FIPS 204, rejection
 * sampling in RejNTTPoly (public rho), RejBoundedPoly, and SampleInBall
 * (public c_tilde) has data-dependent control flow.
 *
 * Verified against the fully closed ACSL specification in mldsa87_codec_spec.h.
 * Zero __uint128_t, zero dynamic allocation, zero pointer casts, zero
 * short-circuit &&/|| in loop ifs.
 */
#include "mldsa87_codec_spec.h"

/*@
  requires len <= MLDSA_POLYZ_PACKEDBYTES;
  requires len > 0 ==> \valid(buf + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> buf[i] == 0;
*/
static void codec_zero_u8(uint8_t *buf, uint32_t len) {
  volatile uint8_t *vp = buf;
  uint32_t i;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant \forall integer k; 0 <= k < i ==> buf[k] == 0;
    loop assigns i, buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
    loop variant len - i;
  */
  for (i = 0U; i < len; i++) {
    vp[i] = 0U;
    buf[i] = 0U;
  }
}

/*@
  requires len <= MLDSA_N;
  requires len > 0 ==> \valid(buf + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> buf[i] == 0;
*/
static void codec_zero_u32(uint32_t *buf, uint32_t len) {
  volatile uint32_t *vp = buf;
  uint32_t i;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant \forall integer k; 0 <= k < i ==> buf[k] == 0;
    loop assigns i, buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
    loop variant len - i;
  */
  for (i = 0U; i < len; i++) {
    vp[i] = 0U;
    buf[i] = 0U;
  }
}

/*@
  requires \valid(st);
  terminates \true;
  exits \false;
  assigns *st;
  ensures \forall integer i; 0 <= i < KECCAK_STATE_LANES ==> st->lanes[i] == 0;
  ensures st->rate == 0 && st->pos == 0 && st->ds == 0 && st->finalized == 0;
*/
static void codec_zero_keccak(keccak_state_t *st) {
  volatile uint64_t *vl = st->lanes;
  volatile uint32_t *vr = &st->rate;
  volatile uint32_t *vp = &st->pos;
  volatile uint8_t *vd = &st->ds;
  volatile uint8_t *vf = &st->finalized;
  uint32_t i;

  /*@
    loop invariant 0 <= i <= KECCAK_STATE_LANES;
    loop invariant \forall integer k; 0 <= k < i ==> st->lanes[k] == 0;
    loop assigns i, st->lanes[0 .. KECCAK_STATE_LANES - 1];
    loop variant KECCAK_STATE_LANES - i;
  */
  for (i = 0U; i < KECCAK_STATE_LANES; i++) {
    vl[i] = 0ULL;
    st->lanes[i] = 0ULL;
  }
  *vr = 0U;
  st->rate = 0U;
  *vp = 0U;
  st->pos = 0U;
  *vd = 0U;
  st->ds = 0U;
  *vf = 0U;
  st->finalized = 0U;
}

void mldsa_pack_t1(uint8_t out[320], const int32_t a[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= 64;
    loop invariant \forall integer m; 0 <= m < i ==>
      (integer)out[5 * m] == (integer)\at(a[4 * m], Pre) % 256;
    loop invariant \forall integer m; 0 <= m < i ==>
      (integer)out[5 * m + 1] == ((integer)\at(a[4 * m], Pre) / 256) + 4 * ((integer)\at(a[4 * m + 1], Pre) % 64);
    loop invariant \forall integer m; 0 <= m < i ==>
      (integer)out[5 * m + 2] == ((integer)\at(a[4 * m + 1], Pre) / 64) + 16 * ((integer)\at(a[4 * m + 2], Pre) % 16);
    loop invariant \forall integer m; 0 <= m < i ==>
      (integer)out[5 * m + 3] == ((integer)\at(a[4 * m + 2], Pre) / 16) + 64 * ((integer)\at(a[4 * m + 3], Pre) % 4);
    loop invariant \forall integer m; 0 <= m < i ==>
      (integer)out[5 * m + 4] == (integer)\at(a[4 * m + 3], Pre) / 4;
    loop assigns i, out[0 .. MLDSA_POLYT1_PACKEDBYTES - 1];
    loop variant 64 - i;
  */
  for (i = 0U; i < 64U; i++) {
    uint32_t fi = 4U * i;
    uint32_t oi = 5U * i;
    uint32_t t0 = (uint32_t)a[fi];
    uint32_t t1 = (uint32_t)a[fi + 1U];
    uint32_t t2 = (uint32_t)a[fi + 2U];
    uint32_t t3 = (uint32_t)a[fi + 3U];
    uint32_t v0 = t0 % 256U;
    uint32_t v1 = (t0 / 256U) + (4U * (t1 % 64U));
    uint32_t v2 = (t1 / 64U) + (16U * (t2 % 16U));
    uint32_t v3 = (t2 / 16U) + (64U * (t3 % 4U));
    uint32_t v4 = t3 / 4U;

    //@ assert v0 < 256U && v1 < 256U && v2 < 256U && v3 < 256U && v4 < 256U;
    out[oi]      = (uint8_t)v0;
    out[oi + 1U] = (uint8_t)v1;
    out[oi + 2U] = (uint8_t)v2;
    out[oi + 3U] = (uint8_t)v3;
    out[oi + 4U] = (uint8_t)v4;
    //@ assert \forall integer idx; 0 <= idx < 5 * (integer)i ==> out[idx] == \at(out[idx], LoopCurrent);
    //@ assert (integer)out[5 * (integer)i] == (integer)v0;
    //@ assert (integer)out[5 * (integer)i + 1] == (integer)v1;
    //@ assert (integer)out[5 * (integer)i + 2] == (integer)v2;
    //@ assert (integer)out[5 * (integer)i + 3] == (integer)v3;
    //@ assert (integer)out[5 * (integer)i + 4] == (integer)v4;
  }
}

void mldsa_unpack_t1(int32_t a[256], const uint8_t in[320]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= 64;
    loop invariant \forall integer k; 0 <= k < 4 * i ==> 0 <= a[k] < 1024;
    loop invariant \forall integer m; 0 <= m < i ==>
      (integer)a[4 * m]     == (integer)in[5 * m] + 256 * ((integer)in[5 * m + 1] % 4) &&
      (integer)a[4 * m + 1] == ((integer)in[5 * m + 1] / 4) + 64 * ((integer)in[5 * m + 2] % 16) &&
      (integer)a[4 * m + 2] == ((integer)in[5 * m + 2] / 16) + 16 * ((integer)in[5 * m + 3] % 64) &&
      (integer)a[4 * m + 3] == ((integer)in[5 * m + 3] / 64) + 4 * (integer)in[5 * m + 4];
    loop assigns i, a[0 .. MLDSA_N - 1];
    loop variant 64 - i;
  */
  for (i = 0U; i < 64U; i++) {
    uint32_t fi = 4U * i;
    uint32_t ii = 5U * i;
    uint32_t b0 = (uint32_t)in[ii];
    uint32_t b1 = (uint32_t)in[ii + 1U];
    uint32_t b2 = (uint32_t)in[ii + 2U];
    uint32_t b3 = (uint32_t)in[ii + 3U];
    uint32_t b4 = (uint32_t)in[ii + 4U];

    a[fi]      = (int32_t)(b0 + (256U * (b1 % 4U)));
    a[fi + 1U] = (int32_t)((b1 / 4U) + (64U * (b2 % 16U)));
    a[fi + 2U] = (int32_t)((b2 / 16U) + (16U * (b3 % 64U)));
    a[fi + 3U] = (int32_t)((b3 / 64U) + (4U * b4));
  }
}

/*@
  requires \valid(out + (0 .. 12));
  requires \valid_read(a + (0 .. 7));
  requires \separated(out + (0 .. 12), a + (0 .. 7));
  requires \forall integer k; 0 <= k < 8 ==> -4095 <= a[k] <= 4096;
  terminates \true;
  exits \false;
  assigns out[0 .. 12];
  ensures (integer)out[0]  == (4096 - (integer)a[0]) % 256;
  ensures (integer)out[1]  == ((4096 - (integer)a[0]) / 256) + 32 * ((4096 - (integer)a[1]) % 8);
  ensures (integer)out[2]  == ((4096 - (integer)a[1]) / 8) % 256;
  ensures (integer)out[3]  == ((4096 - (integer)a[1]) / 2048) + 4 * ((4096 - (integer)a[2]) % 64);
  ensures (integer)out[4]  == ((4096 - (integer)a[2]) / 64) + 128 * ((4096 - (integer)a[3]) % 2);
  ensures (integer)out[5]  == ((4096 - (integer)a[3]) / 2) % 256;
  ensures (integer)out[6]  == ((4096 - (integer)a[3]) / 512) + 16 * ((4096 - (integer)a[4]) % 16);
  ensures (integer)out[7]  == ((4096 - (integer)a[4]) / 16) % 256;
  ensures (integer)out[8]  == ((4096 - (integer)a[4]) / 4096) + 2 * ((4096 - (integer)a[5]) % 128);
  ensures (integer)out[9]  == ((4096 - (integer)a[5]) / 128) + 64 * ((4096 - (integer)a[6]) % 4);
  ensures (integer)out[10] == ((4096 - (integer)a[6]) / 4) % 256;
  ensures (integer)out[11] == ((4096 - (integer)a[6]) / 1024) + 8 * ((4096 - (integer)a[7]) % 32);
  ensures (integer)out[12] == (4096 - (integer)a[7]) / 32;
*/
static void pack_t0_block(uint8_t out[13], const int32_t a[8]) {
  uint32_t t0 = (uint32_t)(MLDSA_POWER2ROUND_HALF - a[0]);
  uint32_t t1 = (uint32_t)(MLDSA_POWER2ROUND_HALF - a[1]);
  uint32_t t2 = (uint32_t)(MLDSA_POWER2ROUND_HALF - a[2]);
  uint32_t t3 = (uint32_t)(MLDSA_POWER2ROUND_HALF - a[3]);
  uint32_t t4 = (uint32_t)(MLDSA_POWER2ROUND_HALF - a[4]);
  uint32_t t5 = (uint32_t)(MLDSA_POWER2ROUND_HALF - a[5]);
  uint32_t t6 = (uint32_t)(MLDSA_POWER2ROUND_HALF - a[6]);
  uint32_t t7 = (uint32_t)(MLDSA_POWER2ROUND_HALF - a[7]);

  out[0]  = (uint8_t)(t0 % 256U);
  out[1]  = (uint8_t)((t0 / 256U) + (32U * (t1 % 8U)));
  out[2]  = (uint8_t)((t1 / 8U) % 256U);
  out[3]  = (uint8_t)((t1 / 2048U) + (4U * (t2 % 64U)));
  out[4]  = (uint8_t)((t2 / 64U) + (128U * (t3 % 2U)));
  out[5]  = (uint8_t)((t3 / 2U) % 256U);
  out[6]  = (uint8_t)((t3 / 512U) + (16U * (t4 % 16U)));
  out[7]  = (uint8_t)((t4 / 16U) % 256U);
  out[8]  = (uint8_t)((t4 / 4096U) + (2U * (t5 % 128U)));
  out[9]  = (uint8_t)((t5 / 128U) + (64U * (t6 % 4U)));
  out[10] = (uint8_t)((t6 / 4U) % 256U);
  out[11] = (uint8_t)((t6 / 1024U) + (8U * (t7 % 32U)));
  out[12] = (uint8_t)(t7 / 32U);
}

void mldsa_pack_t0(uint8_t out[416], const int32_t a[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= 32;
    loop invariant \forall integer m; 0 <= m < i ==> (integer)out[13 * m] == (4096 - (integer)a[8 * m]) % 256;
    loop invariant \forall integer m; 0 <= m < i ==> (integer)out[13 * m + 1] == ((4096 - (integer)a[8 * m]) / 256) + 32 * ((4096 - (integer)a[8 * m + 1]) % 8);
    loop invariant \forall integer m; 0 <= m < i ==> (integer)out[13 * m + 2] == ((4096 - (integer)a[8 * m + 1]) / 8) % 256;
    loop invariant \forall integer m; 0 <= m < i ==> (integer)out[13 * m + 3] == ((4096 - (integer)a[8 * m + 1]) / 2048) + 4 * ((4096 - (integer)a[8 * m + 2]) % 64);
    loop invariant \forall integer m; 0 <= m < i ==> (integer)out[13 * m + 4] == ((4096 - (integer)a[8 * m + 2]) / 64) + 128 * ((4096 - (integer)a[8 * m + 3]) % 2);
    loop invariant \forall integer m; 0 <= m < i ==> (integer)out[13 * m + 5] == ((4096 - (integer)a[8 * m + 3]) / 2) % 256;
    loop invariant \forall integer m; 0 <= m < i ==> (integer)out[13 * m + 6] == ((4096 - (integer)a[8 * m + 3]) / 512) + 16 * ((4096 - (integer)a[8 * m + 4]) % 16);
    loop invariant \forall integer m; 0 <= m < i ==> (integer)out[13 * m + 7] == ((4096 - (integer)a[8 * m + 4]) / 16) % 256;
    loop invariant \forall integer m; 0 <= m < i ==> (integer)out[13 * m + 8] == ((4096 - (integer)a[8 * m + 4]) / 4096) + 2 * ((4096 - (integer)a[8 * m + 5]) % 128);
    loop invariant \forall integer m; 0 <= m < i ==> (integer)out[13 * m + 9] == ((4096 - (integer)a[8 * m + 5]) / 128) + 64 * ((4096 - (integer)a[8 * m + 6]) % 4);
    loop invariant \forall integer m; 0 <= m < i ==> (integer)out[13 * m + 10] == ((4096 - (integer)a[8 * m + 6]) / 4) % 256;
    loop invariant \forall integer m; 0 <= m < i ==> (integer)out[13 * m + 11] == ((4096 - (integer)a[8 * m + 6]) / 1024) + 8 * ((4096 - (integer)a[8 * m + 7]) % 32);
    loop invariant \forall integer m; 0 <= m < i ==> (integer)out[13 * m + 12] == (4096 - (integer)a[8 * m + 7]) / 32;
    loop assigns i, out[0 .. MLDSA_POLYT0_PACKEDBYTES - 1];
    loop variant 32 - i;
  */
  for (i = 0U; i < 32U; i++) {
    pack_t0_block(out + (13U * i), a + (8U * i));
  }
}

/*@
  requires \valid(a + (0 .. 7));
  requires \valid_read(in + (0 .. 12));
  requires \separated(a + (0 .. 7), in + (0 .. 12));
  terminates \true;
  exits \false;
  assigns a[0 .. 7];
  ensures \forall integer k; 0 <= k < 8 ==> -4095 <= a[k] <= 4096;
  ensures (integer)a[0] == 4096 - ((integer)in[0] + 256 * ((integer)in[1] % 32));
  ensures (integer)a[1] == 4096 - (((integer)in[1] / 32) + 8 * (integer)in[2] + 2048 * ((integer)in[3] % 4));
  ensures (integer)a[2] == 4096 - (((integer)in[3] / 4) + 64 * ((integer)in[4] % 128));
  ensures (integer)a[3] == 4096 - (((integer)in[4] / 128) + 2 * (integer)in[5] + 512 * ((integer)in[6] % 16));
  ensures (integer)a[4] == 4096 - (((integer)in[6] / 16) + 16 * (integer)in[7] + 4096 * ((integer)in[8] % 2));
  ensures (integer)a[5] == 4096 - (((integer)in[8] / 2) + 128 * ((integer)in[9] % 64));
  ensures (integer)a[6] == 4096 - (((integer)in[9] / 64) + 4 * (integer)in[10] + 1024 * ((integer)in[11] % 8));
  ensures (integer)a[7] == 4096 - (((integer)in[11] / 8) + 32 * (integer)in[12]);
*/
static void unpack_t0_block(int32_t a[8], const uint8_t in[13]) {
  uint32_t b0  = (uint32_t)in[0];
  uint32_t b1  = (uint32_t)in[1];
  uint32_t b2  = (uint32_t)in[2];
  uint32_t b3  = (uint32_t)in[3];
  uint32_t b4  = (uint32_t)in[4];
  uint32_t b5  = (uint32_t)in[5];
  uint32_t b6  = (uint32_t)in[6];
  uint32_t b7  = (uint32_t)in[7];
  uint32_t b8  = (uint32_t)in[8];
  uint32_t b9  = (uint32_t)in[9];
  uint32_t b10 = (uint32_t)in[10];
  uint32_t b11 = (uint32_t)in[11];
  uint32_t b12 = (uint32_t)in[12];

  uint32_t u0 = b0 + (256U * (b1 % 32U));
  uint32_t u1 = (b1 / 32U) + (8U * b2) + (2048U * (b3 % 4U));
  uint32_t u2 = (b3 / 4U) + (64U * (b4 % 128U));
  uint32_t u3 = (b4 / 128U) + (2U * b5) + (512U * (b6 % 16U));
  uint32_t u4 = (b6 / 16U) + (16U * b7) + (4096U * (b8 % 2U));
  uint32_t u5 = (b8 / 2U) + (128U * (b9 % 64U));
  uint32_t u6 = (b9 / 64U) + (4U * b10) + (1024U * (b11 % 8U));
  uint32_t u7 = (b11 / 8U) + (32U * b12);

  a[0] = MLDSA_POWER2ROUND_HALF - (int32_t)u0;
  a[1] = MLDSA_POWER2ROUND_HALF - (int32_t)u1;
  a[2] = MLDSA_POWER2ROUND_HALF - (int32_t)u2;
  a[3] = MLDSA_POWER2ROUND_HALF - (int32_t)u3;
  a[4] = MLDSA_POWER2ROUND_HALF - (int32_t)u4;
  a[5] = MLDSA_POWER2ROUND_HALF - (int32_t)u5;
  a[6] = MLDSA_POWER2ROUND_HALF - (int32_t)u6;
  a[7] = MLDSA_POWER2ROUND_HALF - (int32_t)u7;
}

void mldsa_unpack_t0(int32_t a[256], const uint8_t in[416]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= 32;
    loop invariant \forall integer k; 0 <= k < 8 * i ==> -4095 <= a[k] <= 4096;
    loop invariant \forall integer m; 0 <= m < i ==> (integer)a[8 * m] == 4096 - ((integer)in[13 * m] + 256 * ((integer)in[13 * m + 1] % 32));
    loop invariant \forall integer m; 0 <= m < i ==> (integer)a[8 * m + 1] == 4096 - (((integer)in[13 * m + 1] / 32) + 8 * (integer)in[13 * m + 2] + 2048 * ((integer)in[13 * m + 3] % 4));
    loop invariant \forall integer m; 0 <= m < i ==> (integer)a[8 * m + 2] == 4096 - (((integer)in[13 * m + 3] / 4) + 64 * ((integer)in[13 * m + 4] % 128));
    loop invariant \forall integer m; 0 <= m < i ==> (integer)a[8 * m + 3] == 4096 - (((integer)in[13 * m + 4] / 128) + 2 * (integer)in[13 * m + 5] + 512 * ((integer)in[13 * m + 6] % 16));
    loop invariant \forall integer m; 0 <= m < i ==> (integer)a[8 * m + 4] == 4096 - (((integer)in[13 * m + 6] / 16) + 16 * (integer)in[13 * m + 7] + 4096 * ((integer)in[13 * m + 8] % 2));
    loop invariant \forall integer m; 0 <= m < i ==> (integer)a[8 * m + 5] == 4096 - (((integer)in[13 * m + 8] / 2) + 128 * ((integer)in[13 * m + 9] % 64));
    loop invariant \forall integer m; 0 <= m < i ==> (integer)a[8 * m + 6] == 4096 - (((integer)in[13 * m + 9] / 64) + 4 * (integer)in[13 * m + 10] + 1024 * ((integer)in[13 * m + 11] % 8));
    loop invariant \forall integer m; 0 <= m < i ==> (integer)a[8 * m + 7] == 4096 - (((integer)in[13 * m + 11] / 8) + 32 * (integer)in[13 * m + 12]);
    loop assigns i, a[0 .. MLDSA_N - 1];
    loop variant 32 - i;
  */
  for (i = 0U; i < 32U; i++) {
    unpack_t0_block(a + (8U * i), in + (13U * i));
  }
}

void mldsa_pack_eta2(uint8_t out[96], const int32_t a[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= 32;
    loop invariant \forall integer m; 0 <= m < i ==>
      (integer)out[3 * m]     == (2 - (integer)a[8 * m]) + 8 * (2 - (integer)a[8 * m + 1]) + 64 * ((2 - (integer)a[8 * m + 2]) % 4) &&
      (integer)out[3 * m + 1] == ((2 - (integer)a[8 * m + 2]) / 4) + 2 * (2 - (integer)a[8 * m + 3]) + 16 * (2 - (integer)a[8 * m + 4]) + 128 * ((2 - (integer)a[8 * m + 5]) % 2) &&
      (integer)out[3 * m + 2] == ((2 - (integer)a[8 * m + 5]) / 2) + 4 * (2 - (integer)a[8 * m + 6]) + 32 * (2 - (integer)a[8 * m + 7]);
    loop assigns i, out[0 .. MLDSA_POLYETA_PACKEDBYTES - 1];
    loop variant 32 - i;
  */
  for (i = 0U; i < 32U; i++) {
    uint32_t fi = 8U * i;
    uint32_t oi = 3U * i;
    uint32_t t0 = (uint32_t)(2 - a[fi]);
    uint32_t t1 = (uint32_t)(2 - a[fi + 1U]);
    uint32_t t2 = (uint32_t)(2 - a[fi + 2U]);
    uint32_t t3 = (uint32_t)(2 - a[fi + 3U]);
    uint32_t t4 = (uint32_t)(2 - a[fi + 4U]);
    uint32_t t5 = (uint32_t)(2 - a[fi + 5U]);
    uint32_t t6 = (uint32_t)(2 - a[fi + 6U]);
    uint32_t t7 = (uint32_t)(2 - a[fi + 7U]);

    out[oi]      = (uint8_t)(t0 + (8U * t1) + (64U * (t2 % 4U)));
    out[oi + 1U] = (uint8_t)((t2 / 4U) + (2U * t3) + (16U * t4) + (128U * (t5 % 2U)));
    out[oi + 2U] = (uint8_t)((t5 / 2U) + (4U * t6) + (32U * t7));
  }
}

int mldsa_unpack_eta2(int32_t a[256], const uint8_t in[96]) {
  uint32_t i = 0U;
  uint32_t invalid = 0U;
  uint32_t u[8] = { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U };

  /*@
    loop invariant 0 <= i <= 32;
    loop invariant invalid == 0U || invalid == 1U;
    loop invariant invalid == 0U <==>
      (\forall integer k; 0 <= k < 8 * i ==> MldsaDecodeEta2Raw(in, k) <= 4);
    loop invariant \forall integer k; 0 <= k < 8 * i ==>
      a[k] == 2 - MldsaDecodeEta2Raw(in, k);
    loop assigns i, invalid, u[0 .. 7], a[0 .. MLDSA_N - 1];
    loop variant 32 - i;
  */
  for (i = 0U; i < 32U; i++) {
    uint32_t fi = 8U * i;
    uint32_t ii = 3U * i;
    uint32_t b0 = (uint32_t)in[ii];
    uint32_t b1 = (uint32_t)in[ii + 1U];
    uint32_t b2 = (uint32_t)in[ii + 2U];
    uint32_t j = 0U;

    u[0] = b0 % 8U;
    u[1] = (b0 / 8U) % 8U;
    u[2] = (b0 / 64U) + (4U * (b1 % 2U));
    u[3] = (b1 / 2U) % 8U;
    u[4] = (b1 / 16U) % 8U;
    u[5] = (b1 / 128U) + (2U * (b2 % 4U));
    u[6] = (b2 / 4U) % 8U;
    u[7] = b2 / 32U;

    //@ assert \forall integer m; 0 <= m < 8 ==> (8 * (integer)i + m) / 8 == (integer)i && (8 * (integer)i + m) % 8 == m;
    //@ assert (integer)u[0] == MldsaDecodeEta2Raw(in, 8 * (integer)i);
    //@ assert (integer)u[1] == MldsaDecodeEta2Raw(in, 8 * (integer)i + 1);
    //@ assert (integer)u[2] == MldsaDecodeEta2Raw(in, 8 * (integer)i + 2);
    //@ assert (integer)u[3] == MldsaDecodeEta2Raw(in, 8 * (integer)i + 3);
    //@ assert (integer)u[4] == MldsaDecodeEta2Raw(in, 8 * (integer)i + 4);
    //@ assert (integer)u[5] == MldsaDecodeEta2Raw(in, 8 * (integer)i + 5);
    //@ assert (integer)u[6] == MldsaDecodeEta2Raw(in, 8 * (integer)i + 6);
    //@ assert (integer)u[7] == MldsaDecodeEta2Raw(in, 8 * (integer)i + 7);
    //@ assert \forall integer m; 0 <= m < 8 ==> (integer)u[m] == MldsaDecodeEta2Raw(in, 8 * (integer)i + m);

    /*@
      loop invariant 0 <= j <= 8;
      loop invariant invalid == 0U || invalid == 1U;
      loop invariant invalid == 0U <==>
        (\forall integer k; 0 <= k < 8 * i + j ==> MldsaDecodeEta2Raw(in, k) <= 4);
      loop invariant \forall integer k; 0 <= k < 8 * i + j ==>
        a[k] == 2 - MldsaDecodeEta2Raw(in, k);
      loop assigns j, invalid, a[0 .. MLDSA_N - 1];
      loop variant 8 - j;
    */
    for (j = 0U; j < 8U; j++) {
      uint32_t uj = u[j];
      /* Branchless check over uj in [0, 7]: uj > 4 <==> (uj + 3) / 8 == 1. */
      uint32_t viol = (uj + 3U) / 8U;
      uint32_t prev_inv = invalid;

      //@ assert (integer)uj == MldsaDecodeEta2Raw(in, 8 * (integer)i + (integer)j);
      //@ assert viol == 0U || viol == 1U;
      //@ assert viol == 0U <==> uj <= 4U;
      invalid = prev_inv | viol;
      //@ assert (prev_inv == 0U && viol == 0U) ==> invalid == 0U;
      //@ assert (prev_inv == 1U || viol == 1U) ==> invalid == 1U;
      //@ assert invalid == 0U || invalid == 1U;
      //@ assert invalid == 0U <==> (prev_inv == 0U && viol == 0U);
      a[fi + j] = 2 - (int32_t)uj;
    }
  }

  codec_zero_u32(u, 8U);
  if (invalid != 0U) {
    return -1;
  }
  return 0;
}

void mldsa_pack_w1(uint8_t out[128], const int32_t a[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_POLYW1_PACKEDBYTES;
    loop invariant \forall integer m; 0 <= m < i ==>
      (integer)out[m] == (integer)a[2 * m] + 16 * (integer)a[2 * m + 1];
    loop assigns i, out[0 .. MLDSA_POLYW1_PACKEDBYTES - 1];
    loop variant MLDSA_POLYW1_PACKEDBYTES - i;
  */
  for (i = 0U; i < MLDSA_POLYW1_PACKEDBYTES; i++) {
    uint32_t t0 = (uint32_t)a[2U * i];
    uint32_t t1 = (uint32_t)a[(2U * i) + 1U];
    out[i] = (uint8_t)(t0 + (16U * t1));
  }
}

void mldsa_unpack_w1(int32_t a[256], const uint8_t in[128]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_POLYW1_PACKEDBYTES;
    loop invariant \forall integer k; 0 <= k < 2 * i ==> 0 <= a[k] < MLDSA_DECOMPOSE_M;
    loop invariant \forall integer m; 0 <= m < i ==>
      (integer)a[2 * m] == (integer)in[m] % 16 &&
      (integer)a[2 * m + 1] == (integer)in[m] / 16;
    loop assigns i, a[0 .. MLDSA_N - 1];
    loop variant MLDSA_POLYW1_PACKEDBYTES - i;
  */
  for (i = 0U; i < MLDSA_POLYW1_PACKEDBYTES; i++) {
    uint32_t b = (uint32_t)in[i];
    a[2U * i]       = (int32_t)(b % 16U);
    a[(2U * i) + 1U] = (int32_t)(b / 16U);
  }
}

void mldsa_pack_z20(uint8_t out[640], const int32_t a[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= 128;
    loop invariant \forall integer m; 0 <= m < i ==>
      (integer)out[5 * m]     == (MLDSA_GAMMA1 - (integer)a[2 * m]) % 256 &&
      (integer)out[5 * m + 1] == ((MLDSA_GAMMA1 - (integer)a[2 * m]) / 256) % 256 &&
      (integer)out[5 * m + 2] == ((MLDSA_GAMMA1 - (integer)a[2 * m]) / 65536) + 16 * ((MLDSA_GAMMA1 - (integer)a[2 * m + 1]) % 16) &&
      (integer)out[5 * m + 3] == ((MLDSA_GAMMA1 - (integer)a[2 * m + 1]) / 16) % 256 &&
      (integer)out[5 * m + 4] == (MLDSA_GAMMA1 - (integer)a[2 * m + 1]) / 4096;
    loop assigns i, out[0 .. MLDSA_POLYZ_PACKEDBYTES - 1];
    loop variant 128 - i;
  */
  for (i = 0U; i < 128U; i++) {
    uint32_t fi = 2U * i;
    uint32_t oi = 5U * i;
    uint32_t t0 = (uint32_t)(MLDSA_GAMMA1 - a[fi]);
    uint32_t t1 = (uint32_t)(MLDSA_GAMMA1 - a[fi + 1U]);

    out[oi]      = (uint8_t)(t0 % 256U);
    out[oi + 1U] = (uint8_t)((t0 / 256U) % 256U);
    out[oi + 2U] = (uint8_t)((t0 / 65536U) + (16U * (t1 % 16U)));
    out[oi + 3U] = (uint8_t)((t1 / 16U) % 256U);
    out[oi + 4U] = (uint8_t)(t1 / 4096U);
  }
}

void mldsa_unpack_z20(int32_t a[256], const uint8_t in[640]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= 128;
    loop invariant \forall integer k; 0 <= k < 2 * i ==>
      -(MLDSA_GAMMA1 - 1) <= a[k] <= MLDSA_GAMMA1 &&
      a[k] == MldsaDecodeZ20Coeff(in, k);
    loop assigns i, a[0 .. MLDSA_N - 1];
    loop variant 128 - i;
  */
  for (i = 0U; i < 128U; i++) {
    uint32_t fi = 2U * i;
    uint32_t ii = 5U * i;
    uint32_t b0 = (uint32_t)in[ii];
    uint32_t b1 = (uint32_t)in[ii + 1U];
    uint32_t b2 = (uint32_t)in[ii + 2U];
    uint32_t b3 = (uint32_t)in[ii + 3U];
    uint32_t b4 = (uint32_t)in[ii + 4U];

    uint32_t u0 = b0 + (256U * b1) + (65536U * (b2 % 16U));
    uint32_t u1 = (b2 / 16U) + (16U * b3) + (4096U * b4);

    a[fi]      = MLDSA_GAMMA1 - (int32_t)u0;
    a[fi + 1U] = MLDSA_GAMMA1 - (int32_t)u1;
    //@ assert a[fi] == MldsaDecodeZ20Coeff(in, 2 * (integer)i);
    //@ assert a[fi + 1U] == MldsaDecodeZ20Coeff(in, 2 * (integer)i + 1);
  }
}

int mldsa_pack_hint(uint8_t out[83], const uint8_t h[8][256]) {
  uint32_t p = 0U;
  uint32_t i = 0U;
  uint32_t idx = 0U;

  /*@
    loop invariant 0 <= p <= MLDSA_HINT_BYTES;
    loop invariant \forall integer q; 0 <= q < p ==> out[q] == 0;
    loop assigns p, out[0 .. MLDSA_HINT_BYTES - 1];
    loop variant MLDSA_HINT_BYTES - p;
  */
  for (p = 0U; p < MLDSA_HINT_BYTES; p++) {
    out[p] = 0U;
  }

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant 0 <= idx <= MLDSA_OMEGA;
    loop invariant (integer)idx == MldsaHintStart(out, (integer)i);
    loop invariant \forall integer r; 0 <= r < i ==> 0 <= MldsaHintEnd(out, r) <= 75;
    loop invariant \forall integer r; 0 <= r < i - 1 ==>
      MldsaHintEnd(out, r) <= MldsaHintEnd(out, r + 1);
    loop invariant \forall integer r, q; 0 <= r < i &&
      MldsaHintStart(out, r) <= q < MldsaHintEnd(out, r) - 1 ==>
      out[q] < out[q + 1];
    loop invariant \forall integer q; idx <= q < MLDSA_OMEGA ==> out[q] == 0;
    loop assigns i, idx, out[0 .. MLDSA_HINT_BYTES - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    //@ ghost uint32_t first = idx;
    uint32_t j = 0U;

    /*@
      loop invariant 0 <= j <= MLDSA_N;
      loop invariant first <= idx <= MLDSA_OMEGA;
      loop invariant (integer)first == MldsaHintStart(out, (integer)i);
      loop invariant \forall integer r; 0 <= r < i ==> 0 <= MldsaHintEnd(out, r) <= 75;
      loop invariant \forall integer r; 0 <= r < i - 1 ==>
        MldsaHintEnd(out, r) <= MldsaHintEnd(out, r + 1);
      loop invariant \forall integer r, q; 0 <= r < i &&
        MldsaHintStart(out, r) <= q < MldsaHintEnd(out, r) - 1 ==>
        out[q] < out[q + 1];
      loop invariant \forall integer q; first <= q < idx ==> out[q] < j;
      loop invariant \forall integer q; first <= q < (integer)idx - 1 ==>
        out[q] < out[q + 1];
      loop invariant \forall integer q; idx <= q < MLDSA_OMEGA ==> out[q] == 0;
      loop assigns j, idx, out[0 .. MLDSA_OMEGA - 1];
      loop variant MLDSA_N - j;
    */
    for (j = 0U; j < MLDSA_N; j++) {
      if (h[i][j] != 0U) {
        if (idx >= MLDSA_OMEGA) {
          return -1;
        }
        out[idx] = (uint8_t)j;
        idx++;
      }
    }
    out[MLDSA_OMEGA + i] = (uint8_t)idx;
  }

  //@ assert MldsaValidHintEncoding(out);
  return 0;
}

int mldsa_unpack_hint(uint8_t h[8][256], const uint8_t in[83]) {
  uint32_t i = 0U;
  uint32_t idx = 0U;
  uint32_t p = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant \forall integer r, c; 0 <= r < i && 0 <= c < MLDSA_N ==> h[r][c] == 0;
    loop assigns i, h[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    uint32_t j = 0U;

    /*@
      loop invariant 0 <= j <= MLDSA_N;
      loop invariant \forall integer r, c; 0 <= r < i && 0 <= c < MLDSA_N ==> h[r][c] == 0;
      loop invariant \forall integer c; 0 <= c < j ==> h[i][c] == 0;
      loop assigns j, h[i][0 .. MLDSA_N - 1];
      loop variant MLDSA_N - j;
    */
    for (j = 0U; j < MLDSA_N; j++) {
      h[i][j] = 0U;
    }
  }

  /*@
    loop invariant 0 <= i <= MLDSA_K;
    loop invariant 0 <= idx <= MLDSA_OMEGA;
    loop invariant (integer)idx == MldsaHintStart(in, (integer)i);
    loop invariant \forall integer r; 0 <= r < i ==> 0 <= MldsaHintEnd(in, r) <= 75;
    loop invariant \forall integer r; 0 <= r < i - 1 ==>
      MldsaHintEnd(in, r) <= MldsaHintEnd(in, r + 1);
    loop invariant \forall integer r, q; 0 <= r < i &&
      MldsaHintStart(in, r) <= q < MldsaHintEnd(in, r) - 1 ==>
      in[q] < in[q + 1];
    loop invariant \forall integer r, c; 0 <= r < MLDSA_K && 0 <= c < MLDSA_N ==>
      h[r][c] == 0 || h[r][c] == 1;
    loop invariant \forall integer r, c; 0 <= r < i && 0 <= c < MLDSA_N ==>
      (h[r][c] == 1 <==>
        (\exists integer q; MldsaHintStart(in, r) <= q < MldsaHintEnd(in, r) && in[q] == c));
    loop invariant \forall integer r, c; i <= r < MLDSA_K && 0 <= c < MLDSA_N ==>
      h[r][c] == 0;
    loop assigns i, idx, h[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
    loop variant MLDSA_K - i;
  */
  for (i = 0U; i < MLDSA_K; i++) {
    uint32_t end = (uint32_t)in[MLDSA_OMEGA + i];
    uint32_t first = idx;

    if (end < idx) {
      //@ assert i > 0;
      //@ assert MldsaHintEnd(in, (integer)i - 1) > MldsaHintEnd(in, (integer)i);
      //@ assert !MldsaValidHintEncoding(in);
      return -1;
    }
    if (end > MLDSA_OMEGA) {
      //@ assert MldsaHintEnd(in, (integer)i) > 75;
      //@ assert !MldsaValidHintEncoding(in);
      return -1;
    }

    /*@
      loop invariant first <= idx <= end;
      loop invariant (integer)first == MldsaHintStart(in, (integer)i);
      loop invariant (integer)end == MldsaHintEnd(in, (integer)i);
      loop invariant \forall integer q; first <= q < (integer)idx - 1 ==>
        in[q] < in[q + 1];
      loop invariant \forall integer r, c; 0 <= r < MLDSA_K && 0 <= c < MLDSA_N ==>
        h[r][c] == 0 || h[r][c] == 1;
      loop invariant \forall integer c; 0 <= c < MLDSA_N ==>
        (h[i][c] == 1 <==>
          (\exists integer q; first <= q < idx && in[q] == c));
      loop assigns idx, h[i][0 .. MLDSA_N - 1];
      loop variant end - idx;
    */
    while (idx < end) {
      if (idx > first) {
        if (in[idx - 1U] >= in[idx]) {
          //@ assert MldsaHintStart(in, (integer)i) <= (integer)idx - 1 < MldsaHintEnd(in, (integer)i) - 1;
          //@ assert !(in[(integer)idx - 1] < in[(integer)idx]);
          //@ assert !MldsaValidHintEncoding(in);
          return -1;
        }
      }
      h[i][in[idx]] = 1U;
      idx++;
    }
  }

  /*@
    loop invariant idx <= p <= MLDSA_OMEGA;
    loop invariant (integer)idx == MldsaHintEnd(in, 7);
    loop invariant \forall integer q; idx <= q < p ==> in[q] == 0;
    loop assigns p;
    loop variant MLDSA_OMEGA - p;
  */
  for (p = idx; p < MLDSA_OMEGA; p++) {
    if (in[p] != 0U) {
      //@ assert MldsaHintEnd(in, 7) <= (integer)p < 75 && in[(integer)p] != 0;
      //@ assert !MldsaValidHintEncoding(in);
      return -1;
    }
  }

  //@ assert MldsaValidHintEncoding(in);
  return 0;
}

void mldsa_poly_power2round(int32_t t1[256], int32_t t0[256], const int32_t t[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      0 <= t1[k] <= 1023 && -4095 <= t0[k] <= 4096 &&
      t1[k] == MldsaPower2RoundR1(MldsaModQ((integer)t[k])) &&
      t0[k] == MldsaPower2RoundR0(MldsaModQ((integer)t[k])) &&
      MldsaModQ((integer)t[k]) == (integer)t1[k] * 8192 + (integer)t0[k];
    loop assigns i, t1[0 .. MLDSA_N - 1], t0[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - i;
  */
  for (i = 0U; i < MLDSA_N; i++) {
    int32_t tf = mldsa_freeze(t[i]);
    int32_t r0 = 0;
    t1[i] = mldsa_power2round(tf, &r0);
    t0[i] = r0;
  }
}

void mldsa_poly_decompose(int32_t r1[256], int32_t r0[256], const int32_t r[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      0 <= r1[k] < 16 && -MLDSA_GAMMA2 <= r0[k] <= MLDSA_GAMMA2 &&
      r1[k] == MldsaDecomposeR1(MldsaModQ((integer)r[k])) &&
      r0[k] == MldsaDecomposeR0(MldsaModQ((integer)r[k])) &&
      ((integer)r1[k] * 523776 + (integer)r0[k] - MldsaModQ((integer)r[k])) % 8380417 == 0;
    loop assigns i, r1[0 .. MLDSA_N - 1], r0[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - i;
  */
  for (i = 0U; i < MLDSA_N; i++) {
    int32_t rf = mldsa_freeze(r[i]);
    int32_t lo = 0;
    r1[i] = mldsa_decompose(rf, &lo);
    r0[i] = lo;
  }
}

uint32_t mldsa_poly_make_hint(uint8_t h[256], const int32_t z[256], const int32_t r[256]) {
  uint32_t i = 0U;
  uint32_t count = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_N;
    loop invariant 0 <= count <= i;
    loop invariant \forall integer k; 0 <= k < i ==>
      (h[k] == 0 || h[k] == 1) &&
      h[k] == ((MldsaDecomposeR1(MldsaModQ((integer)r[k])) !=
                MldsaDecomposeR1(MldsaModQ((integer)r[k] + (integer)z[k]))) ? 1 : 0);
    loop assigns i, count, h[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - i;
  */
  for (i = 0U; i < MLDSA_N; i++) {
    uint8_t bit = mldsa_make_hint(z[i], r[i]);
    h[i] = bit;
    count += (uint32_t)bit;
  }
  return count;
}

void mldsa_poly_use_hint(int32_t w1[256], const uint8_t h[256], const int32_t r[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLDSA_N;
    loop invariant \forall integer k; 0 <= k < i ==>
      0 <= w1[k] < MLDSA_DECOMPOSE_M &&
      (h[k] == 0 ==> w1[k] == MldsaDecomposeR1(MldsaModQ((integer)r[k]))) &&
      (h[k] == 1 && MldsaDecomposeR0(MldsaModQ((integer)r[k])) > 0 ==>
        w1[k] == (MldsaDecomposeR1(MldsaModQ((integer)r[k])) + 1) % 16) &&
      (h[k] == 1 && MldsaDecomposeR0(MldsaModQ((integer)r[k])) <= 0 ==>
        w1[k] == (MldsaDecomposeR1(MldsaModQ((integer)r[k])) + 15) % 16);
    loop assigns i, w1[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - i;
  */
  for (i = 0U; i < MLDSA_N; i++) {
    w1[i] = mldsa_use_hint(h[i], r[i]);
  }
}

int mldsa_rej_ntt_poly(int32_t a[256], const uint8_t rho[32], uint8_t s, uint8_t r) {
  keccak_state_t st;
  uint8_t s_byte = s;
  uint8_t r_byte = r;
  uint8_t buf[SHAKE128_RATE] = { 0U };
  uint32_t blocks = 0U;
  uint32_t count = 0U;

  shake128_init(&st);
  keccak_absorb(&st, rho, MLDSA_SEED_BYTES);
  keccak_absorb(&st, &s_byte, 1U);
  keccak_absorb(&st, &r_byte, 1U);
  keccak_finalize(&st);

  /*@
    loop invariant 0 <= blocks <= MLDSA_XOF_MAX_BLOCKS;
    loop invariant 0 <= count <= MLDSA_N;
    loop invariant KeccakValidState(&st);
    loop invariant st.finalized == 1;
    loop invariant \forall integer k; 0 <= k < count ==> 0 <= a[k] < 8380417;
    loop assigns blocks, count, st.lanes[0 .. KECCAK_STATE_LANES - 1], st.pos,
                 buf[0 .. SHAKE128_RATE - 1], a[0 .. MLDSA_N - 1];
    loop variant MLDSA_XOF_MAX_BLOCKS - blocks;
  */
  for (blocks = 0U; blocks < MLDSA_XOF_MAX_BLOCKS; blocks++) {
    uint32_t pos = 0U;

    if (count >= MLDSA_N) {
      break;
    }

    keccak_squeeze(&st, buf, SHAKE128_RATE);

    /*@
      loop invariant 0 <= pos <= SHAKE128_RATE;
      loop invariant pos % 3 == 0;
      loop invariant 0 <= count <= MLDSA_N;
      loop invariant \forall integer k; 0 <= k < count ==> 0 <= a[k] < 8380417;
      loop assigns pos, count, a[0 .. MLDSA_N - 1];
      loop variant SHAKE128_RATE - pos;
    */
    for (pos = 0U; pos < SHAKE128_RATE; pos += 3U) {
      uint32_t b0 = (uint32_t)buf[pos];
      uint32_t b1 = (uint32_t)buf[pos + 1U];
      uint32_t b2 = (uint32_t)buf[pos + 2U];
      uint32_t val = b0 + (256U * b1) + (65536U * (b2 % 128U));

      if (count < MLDSA_N) {
        if (val < MLDSA_Q_U) {
          a[count] = (int32_t)val;
          count++;
        }
      }
    }
  }

  codec_zero_keccak(&st);
  codec_zero_u8(buf, SHAKE128_RATE);
  if (count < MLDSA_N) {
    return -1;
  }
  return 0;
}

int mldsa_rej_bounded_poly(int32_t a[256], const uint8_t rho_prime[64], uint16_t nonce) {
  keccak_state_t st;
  uint8_t nonce_le[2] = { 0U, 0U };
  uint8_t buf[SHAKE256_RATE] = { 0U };
  uint32_t blocks = 0U;
  uint32_t count = 0U;

  nonce_le[0] = (uint8_t)(nonce & 0xFFU);
  nonce_le[1] = (uint8_t)((nonce >> 8U) & 0xFFU);

  shake256_init(&st);
  keccak_absorb(&st, rho_prime, MLDSA_CRH_BYTES);
  keccak_absorb(&st, nonce_le, 2U);
  keccak_finalize(&st);

  /*@
    loop invariant 0 <= blocks <= MLDSA_XOF_MAX_BLOCKS;
    loop invariant 0 <= count <= MLDSA_N;
    loop invariant KeccakValidState(&st);
    loop invariant st.finalized == 1;
    loop invariant \forall integer k; 0 <= k < count ==> -2 <= a[k] <= 2;
    loop assigns blocks, count, st.lanes[0 .. KECCAK_STATE_LANES - 1], st.pos,
                 buf[0 .. SHAKE256_RATE - 1], a[0 .. MLDSA_N - 1];
    loop variant MLDSA_XOF_MAX_BLOCKS - blocks;
  */
  for (blocks = 0U; blocks < MLDSA_XOF_MAX_BLOCKS; blocks++) {
    uint32_t pos = 0U;

    if (count >= MLDSA_N) {
      break;
    }

    keccak_squeeze(&st, buf, SHAKE256_RATE);

    /*@
      loop invariant 0 <= pos <= SHAKE256_RATE;
      loop invariant 0 <= count <= MLDSA_N;
      loop invariant \forall integer k; 0 <= k < count ==> -2 <= a[k] <= 2;
      loop assigns pos, count, a[0 .. MLDSA_N - 1];
      loop variant SHAKE256_RATE - pos;
    */
    for (pos = 0U; pos < SHAKE256_RATE; pos++) {
      uint32_t b = (uint32_t)buf[pos];
      uint32_t z0 = b % 16U;
      uint32_t z1 = b / 16U;

      if (count < MLDSA_N) {
        if (z0 < 15U) {
          /* Division-free z0 mod 5 for 0 <= z0 < 15: (z0 * 205U) >> 10 == floor(z0 / 5).
           * Written as unsigned / 1024U (compiled to shr $10 by gcc/clang/ccomp, linear in WP). */
          uint32_t q5 = (z0 * 205U) / 1024U;
          uint32_t rem = z0 - (5U * q5);
          //@ assert 0 <= q5 <= 2 && 0 <= rem <= 4;
          a[count] = 2 - (int32_t)rem;
          count++;
        }
      }
      if (count < MLDSA_N) {
        if (z1 < 15U) {
          /* Division-free z1 mod 5 for 0 <= z1 < 15: (z1 * 205U) >> 10 == floor(z1 / 5).
           * Written as unsigned / 1024U (compiled to shr $10 by gcc/clang/ccomp, linear in WP). */
          uint32_t q5 = (z1 * 205U) / 1024U;
          uint32_t rem = z1 - (5U * q5);
          //@ assert 0 <= q5 <= 2 && 0 <= rem <= 4;
          a[count] = 2 - (int32_t)rem;
          count++;
        }
      }
    }
  }

  codec_zero_keccak(&st);
  codec_zero_u8(buf, SHAKE256_RATE);
  codec_zero_u8(nonce_le, 2U);
  if (count < MLDSA_N) {
    return -1;
  }
  return 0;
}

void mldsa_expand_mask_poly(int32_t y[256], const uint8_t rho_pp[64], uint16_t nonce) {
  keccak_state_t st;
  uint8_t nonce_le[2] = { 0U, 0U };
  uint8_t buf[MLDSA_POLYZ_PACKEDBYTES] = { 0U };

  nonce_le[0] = (uint8_t)(nonce & 0xFFU);
  nonce_le[1] = (uint8_t)((nonce >> 8U) & 0xFFU);

  shake256_init(&st);
  keccak_absorb(&st, rho_pp, MLDSA_CRH_BYTES);
  keccak_absorb(&st, nonce_le, 2U);
  keccak_finalize(&st);
  keccak_squeeze(&st, buf, MLDSA_POLYZ_PACKEDBYTES);

  mldsa_unpack_z20(y, buf);

  codec_zero_keccak(&st);
  codec_zero_u8(buf, MLDSA_POLYZ_PACKEDBYTES);
  codec_zero_u8(nonce_le, 2U);
}

int mldsa_sample_in_ball(int32_t c[256], const uint8_t c_tilde[64]) {
  keccak_state_t st;
  uint8_t buf[SHAKE256_RATE] = { 0U };
  uint8_t signs[8] = { 0U };
  uint32_t k = 0U;
  uint32_t i = 0U;
  uint32_t pos = 8U;
  uint32_t blocks = 1U;
  int rc = 0;

  /*@
    loop invariant 0 <= k <= MLDSA_N;
    loop invariant \forall integer m; 0 <= m < k ==> c[m] == 0;
    loop assigns k, c[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - k;
  */
  for (k = 0U; k < MLDSA_N; k++) {
    c[k] = 0;
  }

  shake256_init(&st);
  keccak_absorb(&st, c_tilde, MLDSA_CTILDE_BYTES);
  keccak_finalize(&st);
  keccak_squeeze(&st, buf, SHAKE256_RATE);

  /*@
    loop invariant 0 <= k <= 8;
    loop assigns k, signs[0 .. 7];
    loop variant 8 - k;
  */
  for (k = 0U; k < 8U; k++) {
    signs[k] = buf[k];
  }

  /*@
    loop invariant (MLDSA_N - MLDSA_TAU) <= i <= MLDSA_N;
    loop invariant 1 <= blocks <= MLDSA_XOF_MAX_BLOCKS;
    loop invariant 0 <= pos <= SHAKE256_RATE;
    loop invariant rc == 0;
    loop invariant KeccakValidState(&st);
    loop invariant st.finalized == 1;
    loop invariant \forall integer m; 0 <= m < MLDSA_N ==> -1 <= c[m] <= 1;
    loop assigns i, pos, blocks, rc, st.lanes[0 .. KECCAK_STATE_LANES - 1], st.pos,
                 buf[0 .. SHAKE256_RATE - 1], c[0 .. MLDSA_N - 1];
    loop variant MLDSA_N - i;
  */
  for (i = (MLDSA_N - MLDSA_TAU); i < MLDSA_N; i++) {
    uint32_t j = 0U;
    uint32_t step = i - (MLDSA_N - MLDSA_TAU);
    uint32_t shift = step % 8U;
    uint32_t bit = ((uint32_t)signs[step / 8U] >> shift) & 1U;
    int found = 0;

    /*@
      loop invariant 1 <= blocks <= MLDSA_XOF_MAX_BLOCKS;
      loop invariant 0 <= pos <= SHAKE256_RATE;
      loop invariant KeccakValidState(&st);
      loop invariant st.finalized == 1;
      loop invariant found == 0 || (found == 1 && j <= i);
      loop assigns j, found, pos, blocks, st.lanes[0 .. KECCAK_STATE_LANES - 1],
                   st.pos, buf[0 .. SHAKE256_RATE - 1];
      loop variant ((MLDSA_XOF_MAX_BLOCKS - blocks) * SHAKE256_RATE) + (SHAKE256_RATE - pos);
    */
    while (found == 0) {
      if (pos >= SHAKE256_RATE) {
        if (blocks >= MLDSA_XOF_MAX_BLOCKS) {
          rc = -1;
          break;
        }
        keccak_squeeze(&st, buf, SHAKE256_RATE);
        blocks++;
        pos = 0U;
      }
      j = (uint32_t)buf[pos];
      pos++;
      if (j <= i) {
        found = 1;
      }
    }

    if (rc != 0) {
      break;
    }

    c[i] = c[j];
    c[j] = 1 - (2 * (int32_t)bit);
  }

  codec_zero_keccak(&st);
  codec_zero_u8(buf, SHAKE256_RATE);
  codec_zero_u8(signs, 8U);
  return rc;
}
