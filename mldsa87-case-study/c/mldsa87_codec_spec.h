/*
 * mldsa87_codec_spec.h -- Fully closed ACSL specification and C99 API for
 * FIPS 204 ML-DSA-87 bit-packing codecs (t1, t0, strict eta2, w1, z20,
 * strict HintBitPack/HintBitUnpack), polynomial rounding/hint helpers, and
 * bounded streaming SHAKE128/256 rejection samplers (RejNTTPoly,
 * RejBoundedPoly, ExpandMask single poly, SampleInBall).
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero UB, zero axioms.
 */
#ifndef MLDSA87_CODEC_SPEC_H
#define MLDSA87_CODEC_SPEC_H

#include "mldsa87_types.h"
#include "mldsa87_ntt_spec.h"

/*@
  // Raw 3-bit code for coefficient k in [0, 255] unpacked from 96-byte eta=2 buffer
  logic integer MldsaDecodeEta2Raw{L}(uint8_t *in, integer k) =
    (k % 8 < 4) ?
      ((k % 8 < 2) ?
        ((k % 8 < 1) ? ((integer)in[3 * (k / 8)] % 8)
                     : (((integer)in[3 * (k / 8)] / 8) % 8))
      : ((k % 8 < 3) ? (((integer)in[3 * (k / 8)] / 64) + 4 * ((integer)in[3 * (k / 8) + 1] % 2))
                     : (((integer)in[3 * (k / 8) + 1] / 2) % 8)))
    : ((k % 8 < 6) ?
        ((k % 8 < 5) ? (((integer)in[3 * (k / 8) + 1] / 16) % 8)
                     : (((integer)in[3 * (k / 8) + 1] / 128) + 2 * ((integer)in[3 * (k / 8) + 2] % 4)))
      : ((k % 8 < 7) ? (((integer)in[3 * (k / 8) + 2] / 4) % 8)
                     : ((integer)in[3 * (k / 8) + 2] / 32)));

  // Exact 20-bit coefficient k in [0, 255] unpacked from 640-byte z20 buffer
  logic integer MldsaDecodeZ20Coeff{L}(uint8_t *in, integer k) =
    (k % 2 == 0) ?
      (MLDSA_GAMMA1 - ((integer)in[5 * (k / 2)] +
                       256 * (integer)in[5 * (k / 2) + 1] +
                       65536 * ((integer)in[5 * (k / 2) + 2] % 16)))
    : (MLDSA_GAMMA1 - (((integer)in[5 * (k / 2) + 2] / 16) +
                       16 * (integer)in[5 * (k / 2) + 3] +
                       4096 * (integer)in[5 * (k / 2) + 4]));

  // FIPS 204 Algorithm 21 HintBitUnpack segment start/end offsets in 83-byte buffer
  logic integer MldsaHintStart{L}(uint8_t *in, integer i) =
    (i == 0) ? 0 : (integer)in[75 + i - 1];

  logic integer MldsaHintEnd{L}(uint8_t *in, integer i) =
    (integer)in[75 + i];

  // Canonical FIPS 204 Algorithm 21 hint encoding validity predicate:
  //   1. Offsets bounded by omega = 75 and non-decreasing across i = 0 .. 7
  //   2. Strictly increasing indices within each polynomial segment
  //   3. Zero padding bytes after the final offset in [end(7), 75)
  predicate MldsaValidHintEncoding{L}(uint8_t *in) =
    (\forall integer i; 0 <= i < 8 ==> 0 <= MldsaHintEnd(in, i) <= 75) &&
    (\forall integer i; 0 <= i < 7 ==> MldsaHintEnd(in, i) <= MldsaHintEnd(in, i + 1)) &&
    (\forall integer i, p; 0 <= i < 8 &&
      MldsaHintStart(in, i) <= p < MldsaHintEnd(in, i) - 1 ==>
      in[p] < in[p + 1]) &&
    (\forall integer p; MldsaHintEnd(in, 7) <= p < 75 ==> in[p] == 0);
*/

/*@
  requires \valid(out + (0 .. MLDSA_POLYT1_PACKEDBYTES - 1));
  requires \valid_read(a + (0 .. MLDSA_N - 1));
  requires \separated(out + (0 .. MLDSA_POLYT1_PACKEDBYTES - 1), a + (0 .. MLDSA_N - 1));
  requires \forall integer i; 0 <= i < MLDSA_N ==> 0 <= a[i] < 1024;
  terminates \true;
  exits \false;
  assigns out[0 .. MLDSA_POLYT1_PACKEDBYTES - 1];
  ensures \forall integer i; 0 <= i < 64 ==>
    (integer)out[5 * i]     == (integer)a[4 * i] % 256 &&
    (integer)out[5 * i + 1] == ((integer)a[4 * i] / 256) + 4 * ((integer)a[4 * i + 1] % 64) &&
    (integer)out[5 * i + 2] == ((integer)a[4 * i + 1] / 64) + 16 * ((integer)a[4 * i + 2] % 16) &&
    (integer)out[5 * i + 3] == ((integer)a[4 * i + 2] / 16) + 64 * ((integer)a[4 * i + 3] % 4) &&
    (integer)out[5 * i + 4] == (integer)a[4 * i + 3] / 4;
*/
void mldsa_pack_t1(uint8_t out[320], const int32_t a[256]);

/*@
  requires \valid(a + (0 .. MLDSA_N - 1));
  requires \valid_read(in + (0 .. MLDSA_POLYT1_PACKEDBYTES - 1));
  requires \separated(a + (0 .. MLDSA_N - 1), in + (0 .. MLDSA_POLYT1_PACKEDBYTES - 1));
  terminates \true;
  exits \false;
  assigns a[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==> 0 <= a[i] < 1024;
  ensures \forall integer i; 0 <= i < 64 ==>
    (integer)a[4 * i]     == (integer)in[5 * i] + 256 * ((integer)in[5 * i + 1] % 4) &&
    (integer)a[4 * i + 1] == ((integer)in[5 * i + 1] / 4) + 64 * ((integer)in[5 * i + 2] % 16) &&
    (integer)a[4 * i + 2] == ((integer)in[5 * i + 2] / 16) + 16 * ((integer)in[5 * i + 3] % 64) &&
    (integer)a[4 * i + 3] == ((integer)in[5 * i + 3] / 64) + 4 * (integer)in[5 * i + 4];
*/
void mldsa_unpack_t1(int32_t a[256], const uint8_t in[320]);

/*@
  requires \valid(out + (0 .. MLDSA_POLYT0_PACKEDBYTES - 1));
  requires \valid_read(a + (0 .. MLDSA_N - 1));
  requires \separated(out + (0 .. MLDSA_POLYT0_PACKEDBYTES - 1), a + (0 .. MLDSA_N - 1));
  requires \forall integer i; 0 <= i < MLDSA_N ==> -4095 <= a[i] <= 4096;
  terminates \true;
  exits \false;
  assigns out[0 .. MLDSA_POLYT0_PACKEDBYTES - 1];
  ensures \forall integer i; 0 <= i < 32 ==>
    (integer)out[13 * i]      == (4096 - (integer)a[8 * i]) % 256 &&
    (integer)out[13 * i + 1]  == ((4096 - (integer)a[8 * i]) / 256) + 32 * ((4096 - (integer)a[8 * i + 1]) % 8) &&
    (integer)out[13 * i + 2]  == ((4096 - (integer)a[8 * i + 1]) / 8) % 256 &&
    (integer)out[13 * i + 3]  == ((4096 - (integer)a[8 * i + 1]) / 2048) + 4 * ((4096 - (integer)a[8 * i + 2]) % 64) &&
    (integer)out[13 * i + 4]  == ((4096 - (integer)a[8 * i + 2]) / 64) + 128 * ((4096 - (integer)a[8 * i + 3]) % 2) &&
    (integer)out[13 * i + 5]  == ((4096 - (integer)a[8 * i + 3]) / 2) % 256 &&
    (integer)out[13 * i + 6]  == ((4096 - (integer)a[8 * i + 3]) / 512) + 16 * ((4096 - (integer)a[8 * i + 4]) % 16) &&
    (integer)out[13 * i + 7]  == ((4096 - (integer)a[8 * i + 4]) / 16) % 256 &&
    (integer)out[13 * i + 8]  == ((4096 - (integer)a[8 * i + 4]) / 4096) + 2 * ((4096 - (integer)a[8 * i + 5]) % 128) &&
    (integer)out[13 * i + 9]  == ((4096 - (integer)a[8 * i + 5]) / 128) + 64 * ((4096 - (integer)a[8 * i + 6]) % 4) &&
    (integer)out[13 * i + 10] == ((4096 - (integer)a[8 * i + 6]) / 4) % 256 &&
    (integer)out[13 * i + 11] == ((4096 - (integer)a[8 * i + 6]) / 1024) + 8 * ((4096 - (integer)a[8 * i + 7]) % 32) &&
    (integer)out[13 * i + 12] == (4096 - (integer)a[8 * i + 7]) / 32;
*/
void mldsa_pack_t0(uint8_t out[416], const int32_t a[256]);

/*@
  requires \valid(a + (0 .. MLDSA_N - 1));
  requires \valid_read(in + (0 .. MLDSA_POLYT0_PACKEDBYTES - 1));
  requires \separated(a + (0 .. MLDSA_N - 1), in + (0 .. MLDSA_POLYT0_PACKEDBYTES - 1));
  terminates \true;
  exits \false;
  assigns a[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==> -4095 <= a[i] <= 4096;
  ensures \forall integer i; 0 <= i < 32 ==>
    (integer)a[8 * i]     == 4096 - ((integer)in[13 * i] + 256 * ((integer)in[13 * i + 1] % 32)) &&
    (integer)a[8 * i + 1] == 4096 - (((integer)in[13 * i + 1] / 32) + 8 * (integer)in[13 * i + 2] + 2048 * ((integer)in[13 * i + 3] % 4)) &&
    (integer)a[8 * i + 2] == 4096 - (((integer)in[13 * i + 3] / 4) + 64 * ((integer)in[13 * i + 4] % 128)) &&
    (integer)a[8 * i + 3] == 4096 - (((integer)in[13 * i + 4] / 128) + 2 * (integer)in[13 * i + 5] + 512 * ((integer)in[13 * i + 6] % 16)) &&
    (integer)a[8 * i + 4] == 4096 - (((integer)in[13 * i + 6] / 16) + 16 * (integer)in[13 * i + 7] + 4096 * ((integer)in[13 * i + 8] % 2)) &&
    (integer)a[8 * i + 5] == 4096 - (((integer)in[13 * i + 8] / 2) + 128 * ((integer)in[13 * i + 9] % 64)) &&
    (integer)a[8 * i + 6] == 4096 - (((integer)in[13 * i + 9] / 64) + 4 * (integer)in[13 * i + 10] + 1024 * ((integer)in[13 * i + 11] % 8)) &&
    (integer)a[8 * i + 7] == 4096 - (((integer)in[13 * i + 11] / 8) + 32 * (integer)in[13 * i + 12]);
*/
void mldsa_unpack_t0(int32_t a[256], const uint8_t in[416]);

/*@
  requires \valid(out + (0 .. MLDSA_POLYETA_PACKEDBYTES - 1));
  requires \valid_read(a + (0 .. MLDSA_N - 1));
  requires \separated(out + (0 .. MLDSA_POLYETA_PACKEDBYTES - 1), a + (0 .. MLDSA_N - 1));
  requires \forall integer i; 0 <= i < MLDSA_N ==> -2 <= a[i] <= 2;
  terminates \true;
  exits \false;
  assigns out[0 .. MLDSA_POLYETA_PACKEDBYTES - 1];
  ensures \forall integer i; 0 <= i < 32 ==>
    (integer)out[3 * i]     == (2 - (integer)a[8 * i]) + 8 * (2 - (integer)a[8 * i + 1]) + 64 * ((2 - (integer)a[8 * i + 2]) % 4) &&
    (integer)out[3 * i + 1] == ((2 - (integer)a[8 * i + 2]) / 4) + 2 * (2 - (integer)a[8 * i + 3]) + 16 * (2 - (integer)a[8 * i + 4]) + 128 * ((2 - (integer)a[8 * i + 5]) % 2) &&
    (integer)out[3 * i + 2] == ((2 - (integer)a[8 * i + 5]) / 2) + 4 * (2 - (integer)a[8 * i + 6]) + 32 * (2 - (integer)a[8 * i + 7]);
*/
void mldsa_pack_eta2(uint8_t out[96], const int32_t a[256]);

/*@
  requires \valid(a + (0 .. MLDSA_N - 1));
  requires \valid_read(in + (0 .. MLDSA_POLYETA_PACKEDBYTES - 1));
  requires \separated(a + (0 .. MLDSA_N - 1), in + (0 .. MLDSA_POLYETA_PACKEDBYTES - 1));
  terminates \true;
  exits \false;
  assigns a[0 .. MLDSA_N - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 <==>
    (\forall integer k; 0 <= k < MLDSA_N ==> MldsaDecodeEta2Raw(in, k) <= 4);
  ensures \result == 0 ==>
    (\forall integer k; 0 <= k < MLDSA_N ==>
      a[k] == 2 - MldsaDecodeEta2Raw(in, k) && -2 <= a[k] <= 2);
*/
int mldsa_unpack_eta2(int32_t a[256], const uint8_t in[96]);

/*@
  requires \valid(out + (0 .. MLDSA_POLYW1_PACKEDBYTES - 1));
  requires \valid_read(a + (0 .. MLDSA_N - 1));
  requires \separated(out + (0 .. MLDSA_POLYW1_PACKEDBYTES - 1), a + (0 .. MLDSA_N - 1));
  requires \forall integer i; 0 <= i < MLDSA_N ==> 0 <= a[i] < MLDSA_DECOMPOSE_M;
  terminates \true;
  exits \false;
  assigns out[0 .. MLDSA_POLYW1_PACKEDBYTES - 1];
  ensures \forall integer i; 0 <= i < MLDSA_POLYW1_PACKEDBYTES ==>
    (integer)out[i] == (integer)a[2 * i] + 16 * (integer)a[2 * i + 1];
*/
void mldsa_pack_w1(uint8_t out[128], const int32_t a[256]);

/*@
  requires \valid(a + (0 .. MLDSA_N - 1));
  requires \valid_read(in + (0 .. MLDSA_POLYW1_PACKEDBYTES - 1));
  requires \separated(a + (0 .. MLDSA_N - 1), in + (0 .. MLDSA_POLYW1_PACKEDBYTES - 1));
  terminates \true;
  exits \false;
  assigns a[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==> 0 <= a[i] < MLDSA_DECOMPOSE_M;
  ensures \forall integer i; 0 <= i < MLDSA_POLYW1_PACKEDBYTES ==>
    (integer)a[2 * i] == (integer)in[i] % 16 &&
    (integer)a[2 * i + 1] == (integer)in[i] / 16;
*/
void mldsa_unpack_w1(int32_t a[256], const uint8_t in[128]);

/*@
  requires \valid(out + (0 .. MLDSA_POLYZ_PACKEDBYTES - 1));
  requires \valid_read(a + (0 .. MLDSA_N - 1));
  requires \separated(out + (0 .. MLDSA_POLYZ_PACKEDBYTES - 1), a + (0 .. MLDSA_N - 1));
  requires \forall integer i; 0 <= i < MLDSA_N ==>
    -(MLDSA_GAMMA1 - 1) <= a[i] <= MLDSA_GAMMA1;
  terminates \true;
  exits \false;
  assigns out[0 .. MLDSA_POLYZ_PACKEDBYTES - 1];
  ensures \forall integer i; 0 <= i < 128 ==>
    (integer)out[5 * i]     == (MLDSA_GAMMA1 - (integer)a[2 * i]) % 256 &&
    (integer)out[5 * i + 1] == ((MLDSA_GAMMA1 - (integer)a[2 * i]) / 256) % 256 &&
    (integer)out[5 * i + 2] == ((MLDSA_GAMMA1 - (integer)a[2 * i]) / 65536) + 16 * ((MLDSA_GAMMA1 - (integer)a[2 * i + 1]) % 16) &&
    (integer)out[5 * i + 3] == ((MLDSA_GAMMA1 - (integer)a[2 * i + 1]) / 16) % 256 &&
    (integer)out[5 * i + 4] == (MLDSA_GAMMA1 - (integer)a[2 * i + 1]) / 4096;
*/
void mldsa_pack_z20(uint8_t out[640], const int32_t a[256]);

/*@
  requires \valid(a + (0 .. MLDSA_N - 1));
  requires \valid_read(in + (0 .. MLDSA_POLYZ_PACKEDBYTES - 1));
  requires \separated(a + (0 .. MLDSA_N - 1), in + (0 .. MLDSA_POLYZ_PACKEDBYTES - 1));
  terminates \true;
  exits \false;
  assigns a[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==>
    -(MLDSA_GAMMA1 - 1) <= a[i] <= MLDSA_GAMMA1 &&
    a[i] == MldsaDecodeZ20Coeff(in, i);
*/
void mldsa_unpack_z20(int32_t a[256], const uint8_t in[640]);

/*@
  requires \valid(out + (0 .. MLDSA_HINT_BYTES - 1));
  requires \valid_read(h + (0 .. MLDSA_K - 1));
  requires \separated(out + (0 .. MLDSA_HINT_BYTES - 1), h + (0 .. MLDSA_K - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. MLDSA_HINT_BYTES - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==> MldsaValidHintEncoding(out);
*/
int mldsa_pack_hint(uint8_t out[83], const uint8_t h[8][256]);

/*@
  requires \valid(h + (0 .. MLDSA_K - 1));
  requires \valid_read(in + (0 .. MLDSA_HINT_BYTES - 1));
  requires \separated(h + (0 .. MLDSA_K - 1), in + (0 .. MLDSA_HINT_BYTES - 1));
  terminates \true;
  exits \false;
  assigns h[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 <==> MldsaValidHintEncoding(in);
  ensures \forall integer i, j; 0 <= i < MLDSA_K && 0 <= j < MLDSA_N ==>
    h[i][j] == 0 || h[i][j] == 1;
  ensures \result == 0 ==>
    (\forall integer i, j; 0 <= i < MLDSA_K && 0 <= j < MLDSA_N ==>
      (h[i][j] == 1 <==>
        (\exists integer p; MldsaHintStart(in, i) <= p < MldsaHintEnd(in, i) && in[p] == j)));
*/
int mldsa_unpack_hint(uint8_t h[8][256], const uint8_t in[83]);

/*@
  requires \valid(t1 + (0 .. MLDSA_N - 1));
  requires \valid(t0 + (0 .. MLDSA_N - 1));
  requires \valid_read(t + (0 .. MLDSA_N - 1));
  requires \separated(t1 + (0 .. MLDSA_N - 1), t0 + (0 .. MLDSA_N - 1));
  requires \separated(t1 + (0 .. MLDSA_N - 1), t + (0 .. MLDSA_N - 1));
  requires \separated(t0 + (0 .. MLDSA_N - 1), t + (0 .. MLDSA_N - 1));
  terminates \true;
  exits \false;
  assigns t1[0 .. MLDSA_N - 1], t0[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==>
    0 <= t1[i] <= 1023 && -4095 <= t0[i] <= 4096 &&
    t1[i] == MldsaPower2RoundR1(MldsaModQ((integer)t[i])) &&
    t0[i] == MldsaPower2RoundR0(MldsaModQ((integer)t[i])) &&
    MldsaModQ((integer)t[i]) == (integer)t1[i] * 8192 + (integer)t0[i];
*/
void mldsa_poly_power2round(int32_t t1[256], int32_t t0[256], const int32_t t[256]);

/*@
  requires \valid(r1 + (0 .. MLDSA_N - 1));
  requires \valid(r0 + (0 .. MLDSA_N - 1));
  requires \valid_read(r + (0 .. MLDSA_N - 1));
  requires \separated(r1 + (0 .. MLDSA_N - 1), r0 + (0 .. MLDSA_N - 1));
  requires \separated(r1 + (0 .. MLDSA_N - 1), r + (0 .. MLDSA_N - 1));
  requires \separated(r0 + (0 .. MLDSA_N - 1), r + (0 .. MLDSA_N - 1));
  terminates \true;
  exits \false;
  assigns r1[0 .. MLDSA_N - 1], r0[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==>
    0 <= r1[i] < 16 && -261888 <= r0[i] <= 261888 &&
    r1[i] == MldsaDecomposeR1(MldsaModQ((integer)r[i])) &&
    r0[i] == MldsaDecomposeR0(MldsaModQ((integer)r[i])) &&
    ((integer)r1[i] * 523776 + (integer)r0[i] - MldsaModQ((integer)r[i])) % 8380417 == 0;
*/
void mldsa_poly_decompose(int32_t r1[256], int32_t r0[256], const int32_t r[256]);

/*@
  requires \valid(h + (0 .. MLDSA_N - 1));
  requires \valid_read(z + (0 .. MLDSA_N - 1));
  requires \valid_read(r + (0 .. MLDSA_N - 1));
  requires \separated(h + (0 .. MLDSA_N - 1), z + (0 .. MLDSA_N - 1));
  requires \separated(h + (0 .. MLDSA_N - 1), r + (0 .. MLDSA_N - 1));
  terminates \true;
  exits \false;
  assigns h[0 .. MLDSA_N - 1];
  ensures \result <= MLDSA_N;
  ensures \forall integer i; 0 <= i < MLDSA_N ==>
    (h[i] == 0 || h[i] == 1) &&
    h[i] == ((MldsaDecomposeR1(MldsaModQ((integer)r[i])) !=
              MldsaDecomposeR1(MldsaModQ((integer)r[i] + (integer)z[i]))) ? 1 : 0);
*/
uint32_t mldsa_poly_make_hint(uint8_t h[256], const int32_t z[256], const int32_t r[256]);

/*@
  requires \valid(w1 + (0 .. MLDSA_N - 1));
  requires \valid_read(h + (0 .. MLDSA_N - 1));
  requires \valid_read(r + (0 .. MLDSA_N - 1));
  requires \separated(w1 + (0 .. MLDSA_N - 1), h + (0 .. MLDSA_N - 1));
  requires \separated(w1 + (0 .. MLDSA_N - 1), r + (0 .. MLDSA_N - 1));
  requires \forall integer i; 0 <= i < MLDSA_N ==> h[i] <= 1;
  terminates \true;
  exits \false;
  assigns w1[0 .. MLDSA_N - 1];
  ensures \forall integer i; 0 <= i < MLDSA_N ==>
    0 <= w1[i] < MLDSA_DECOMPOSE_M &&
    (h[i] == 0 ==> w1[i] == MldsaDecomposeR1(MldsaModQ((integer)r[i]))) &&
    (h[i] == 1 && MldsaDecomposeR0(MldsaModQ((integer)r[i])) > 0 ==>
      w1[i] == (MldsaDecomposeR1(MldsaModQ((integer)r[i])) + 1) % 16) &&
    (h[i] == 1 && MldsaDecomposeR0(MldsaModQ((integer)r[i])) <= 0 ==>
      w1[i] == (MldsaDecomposeR1(MldsaModQ((integer)r[i])) + 15) % 16);
*/
void mldsa_poly_use_hint(int32_t w1[256], const uint8_t h[256], const int32_t r[256]);

/*@
  requires \valid(a + (0 .. MLDSA_N - 1));
  requires \valid_read(rho + (0 .. MLDSA_SEED_BYTES - 1));
  requires \separated(a + (0 .. MLDSA_N - 1), rho + (0 .. MLDSA_SEED_BYTES - 1));
  terminates \true;
  exits \false;
  assigns a[0 .. MLDSA_N - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==>
    (\forall integer k; 0 <= k < MLDSA_N ==> 0 <= a[k] < 8380417);
*/
int mldsa_rej_ntt_poly(int32_t a[256], const uint8_t rho[32], uint8_t s, uint8_t r);

/*@
  requires \valid(a + (0 .. MLDSA_N - 1));
  requires \valid_read(rho_prime + (0 .. MLDSA_CRH_BYTES - 1));
  requires \separated(a + (0 .. MLDSA_N - 1), rho_prime + (0 .. MLDSA_CRH_BYTES - 1));
  terminates \true;
  exits \false;
  assigns a[0 .. MLDSA_N - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==>
    (\forall integer k; 0 <= k < MLDSA_N ==> -2 <= a[k] <= 2);
*/
int mldsa_rej_bounded_poly(int32_t a[256], const uint8_t rho_prime[64], uint16_t nonce);

/*@
  requires \valid(y + (0 .. MLDSA_N - 1));
  requires \valid_read(rho_pp + (0 .. MLDSA_CRH_BYTES - 1));
  requires \separated(y + (0 .. MLDSA_N - 1), rho_pp + (0 .. MLDSA_CRH_BYTES - 1));
  terminates \true;
  exits \false;
  assigns y[0 .. MLDSA_N - 1];
  ensures \forall integer k; 0 <= k < MLDSA_N ==>
    -(MLDSA_GAMMA1 - 1) <= y[k] <= MLDSA_GAMMA1;
*/
void mldsa_expand_mask_poly(int32_t y[256], const uint8_t rho_pp[64], uint16_t nonce);

/*@
  requires \valid(c + (0 .. MLDSA_N - 1));
  requires \valid_read(c_tilde + (0 .. MLDSA_CTILDE_BYTES - 1));
  requires \separated(c + (0 .. MLDSA_N - 1), c_tilde + (0 .. MLDSA_CTILDE_BYTES - 1));
  terminates \true;
  exits \false;
  assigns c[0 .. MLDSA_N - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==>
    (\forall integer k; 0 <= k < MLDSA_N ==> -1 <= c[k] <= 1);
*/
int mldsa_sample_in_ball(int32_t c[256], const uint8_t c_tilde[64]);

#endif /* MLDSA87_CODEC_SPEC_H */
