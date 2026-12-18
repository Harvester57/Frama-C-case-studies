/*
 * mlkem1024_codec_spec.h -- Fully closed ACSL specification and C99 API for
 * FIPS 203 ML-KEM-1024 division-free Compress_d/Decompress_d (d in {1, 5, 11}),
 * ByteEncode_d/ByteDecode_d (d in {1, 5, 11, 12}), strict modulus-validated
 * ByteDecode_12, polynomial compress/decompress/msg codecs, SampleNTT (Alg 7),
 * SamplePolyCBD_2 (Alg 8), and PRF_{eta2} (SHAKE256).
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero UB, zero axioms.
 */
#ifndef MLKEM1024_CODEC_SPEC_H
#define MLKEM1024_CODEC_SPEC_H

#include "mlkem1024_types.h"

/*@
  // Exact FIPS 203 Eq. 4.7 Compress_d(x) for d in {1, 5, 11}
  logic integer MlkemCompressSpec(integer d, integer x) =
    (d == 1) ? ((((x * 2) + 1664) / 3329) % 2) :
    ((d == 5) ? ((((x * 32) + 1664) / 3329) % 32) :
                ((((x * 2048) + 1664) / 3329) % 2048));

  // Exact FIPS 203 Eq. 4.8 Decompress_d(y) for d in {1, 5, 11}
  logic integer MlkemDecompressSpec(integer d, integer y) =
    (d == 1) ? (((y * 3329) + 1) / 2) :
    ((d == 5) ? (((y * 3329) + 16) / 32) :
                (((y * 3329) + 1024) / 2048));

  // Unreduced 12-bit decoded coefficient k in [0, 255] from 384-byte buffer
  logic integer MlkemDecode12Raw{L}(uint8_t *in, integer k) =
    (k % 2 == 0)
      ? ((integer)in[3 * (k / 2)] + 256 * ((integer)in[3 * (k / 2) + 1] % 16))
      : (((integer)in[3 * (k / 2) + 1] / 16) + 16 * (integer)in[3 * (k / 2) + 2]);

  // Bit extractor for a single byte b at position pos in 0..7
  logic integer MlkemBit(uint8_t b, integer pos) =
    (pos == 0) ? ((integer)b % 2) :
    ((pos == 1) ? (((integer)b / 2) % 2) :
    ((pos == 2) ? (((integer)b / 4) % 2) :
    ((pos == 3) ? (((integer)b / 8) % 2) :
    ((pos == 4) ? (((integer)b / 16) % 2) :
    ((pos == 5) ? (((integer)b / 32) % 2) :
    ((pos == 6) ? (((integer)b / 64) % 2) :
                  (((integer)b / 128) % 2)))))));

  // Exact FIPS 203 Algorithm 8 CBD_2 coefficient k in [0, 255] from 128-byte buffer
  logic integer MlkemCbd2Coeff{L}(uint8_t *buf, integer k) =
    (k % 2 == 0)
      ? ((MlkemBit(buf[k / 2], 0) + MlkemBit(buf[k / 2], 1)) -
         (MlkemBit(buf[k / 2], 2) + MlkemBit(buf[k / 2], 3)))
      : ((MlkemBit(buf[k / 2], 4) + MlkemBit(buf[k / 2], 5)) -
         (MlkemBit(buf[k / 2], 6) + MlkemBit(buf[k / 2], 7)));
*/

/*@
  requires 0 <= x < MLKEM_Q;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == MlkemCompressSpec(1, (integer)x);
  ensures 0 <= \result < 2;
*/
uint16_t mlkem_compress_1(int16_t x);

/*@
  requires 0 <= x < MLKEM_Q;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == MlkemCompressSpec(5, (integer)x);
  ensures 0 <= \result < 32;
*/
uint16_t mlkem_compress_5(int16_t x);

/*@
  requires 0 <= x < MLKEM_Q;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == MlkemCompressSpec(11, (integer)x);
  ensures 0 <= \result < 2048;
*/
uint16_t mlkem_compress_11(int16_t x);

/*@
  requires y < 2;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == MlkemDecompressSpec(1, (integer)y);
  ensures 0 <= \result < MLKEM_Q;
*/
int16_t mlkem_decompress_1(uint16_t y);

/*@
  requires y < 32;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == MlkemDecompressSpec(5, (integer)y);
  ensures 0 <= \result < MLKEM_Q;
*/
int16_t mlkem_decompress_5(uint16_t y);

/*@
  requires y < 2048;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == MlkemDecompressSpec(11, (integer)y);
  ensures 0 <= \result < MLKEM_Q;
*/
int16_t mlkem_decompress_11(uint16_t y);

/*@
  requires \valid_read(f + (0 .. MLKEM_N - 1));
  requires \valid(out + (0 .. MLKEM_POLY_BYTES - 1));
  requires \separated(f + (0 .. MLKEM_N - 1), out + (0 .. MLKEM_POLY_BYTES - 1));
  requires \forall integer i; 0 <= i < MLKEM_N ==> 0 <= f[i] < MLKEM_Q;
  terminates \true;
  exits \false;
  assigns out[0 .. MLKEM_POLY_BYTES - 1];
*/
void mlkem_byte_encode_12(const int16_t f[256], uint8_t out[384]);

/*@
  requires \valid_read(in + (0 .. MLKEM_POLY_BYTES - 1));
  requires \valid(f + (0 .. MLKEM_N - 1));
  requires \separated(in + (0 .. MLKEM_POLY_BYTES - 1), f + (0 .. MLKEM_N - 1));
  terminates \true;
  exits \false;
  assigns f[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> 0 <= f[i] < MLKEM_Q;
*/
void mlkem_byte_decode_12(const uint8_t in[384], int16_t f[256]);

/*@
  requires \valid_read(in + (0 .. MLKEM_POLY_BYTES - 1));
  requires \valid(f + (0 .. MLKEM_N - 1));
  requires \separated(in + (0 .. MLKEM_POLY_BYTES - 1), f + (0 .. MLKEM_N - 1));
  terminates \true;
  exits \false;
  assigns f[0 .. MLKEM_N - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 <==>
    (\forall integer k; 0 <= k < MLKEM_N ==> MlkemDecode12Raw(in, k) < MLKEM_Q);
  ensures \result == 0 ==>
    (\forall integer k; 0 <= k < MLKEM_N ==>
      f[k] == MlkemDecode12Raw(in, k) && 0 <= f[k] < MLKEM_Q);
*/
int mlkem_byte_decode_12_strict(const uint8_t in[384], int16_t f[256]);

/*@
  requires \valid_read(f + (0 .. MLKEM_N - 1));
  requires \valid(out + (0 .. MLKEM_POLY_U_BYTES - 1));
  requires \separated(f + (0 .. MLKEM_N - 1), out + (0 .. MLKEM_POLY_U_BYTES - 1));
  requires \forall integer i; 0 <= i < MLKEM_N ==> f[i] < 2048;
  terminates \true;
  exits \false;
  assigns out[0 .. MLKEM_POLY_U_BYTES - 1];
*/
void mlkem_byte_encode_11(const uint16_t f[256], uint8_t out[352]);

/*@
  requires \valid_read(in + (0 .. MLKEM_POLY_U_BYTES - 1));
  requires \valid(f + (0 .. MLKEM_N - 1));
  requires \separated(in + (0 .. MLKEM_POLY_U_BYTES - 1), f + (0 .. MLKEM_N - 1));
  terminates \true;
  exits \false;
  assigns f[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> f[i] < 2048;
*/
void mlkem_byte_decode_11(const uint8_t in[352], uint16_t f[256]);

/*@
  requires \valid_read(f + (0 .. MLKEM_N - 1));
  requires \valid(out + (0 .. MLKEM_POLY_V_BYTES - 1));
  requires \separated(f + (0 .. MLKEM_N - 1), out + (0 .. MLKEM_POLY_V_BYTES - 1));
  requires \forall integer i; 0 <= i < MLKEM_N ==> f[i] < 32;
  terminates \true;
  exits \false;
  assigns out[0 .. MLKEM_POLY_V_BYTES - 1];
*/
void mlkem_byte_encode_5(const uint16_t f[256], uint8_t out[160]);

/*@
  requires \valid_read(in + (0 .. MLKEM_POLY_V_BYTES - 1));
  requires \valid(f + (0 .. MLKEM_N - 1));
  requires \separated(in + (0 .. MLKEM_POLY_V_BYTES - 1), f + (0 .. MLKEM_N - 1));
  terminates \true;
  exits \false;
  assigns f[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> f[i] < 32;
*/
void mlkem_byte_decode_5(const uint8_t in[160], uint16_t f[256]);

/*@
  requires \valid_read(f + (0 .. MLKEM_N - 1));
  requires \valid(out + (0 .. MLKEM_SEED_BYTES - 1));
  requires \separated(f + (0 .. MLKEM_N - 1), out + (0 .. MLKEM_SEED_BYTES - 1));
  requires \forall integer i; 0 <= i < MLKEM_N ==> f[i] < 2;
  terminates \true;
  exits \false;
  assigns out[0 .. MLKEM_SEED_BYTES - 1];
*/
void mlkem_byte_encode_1(const uint16_t f[256], uint8_t out[32]);

/*@
  requires \valid_read(in + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid(f + (0 .. MLKEM_N - 1));
  requires \separated(in + (0 .. MLKEM_SEED_BYTES - 1), f + (0 .. MLKEM_N - 1));
  terminates \true;
  exits \false;
  assigns f[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> f[i] < 2;
*/
void mlkem_byte_decode_1(const uint8_t in[32], uint16_t f[256]);

/*@
  requires \valid_read(a + (0 .. MLKEM_N - 1));
  requires \valid(out + (0 .. MLKEM_POLY_U_BYTES - 1));
  requires \separated(a + (0 .. MLKEM_N - 1), out + (0 .. MLKEM_POLY_U_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. MLKEM_POLY_U_BYTES - 1];
*/
void mlkem_poly_compress_u(const int16_t a[256], uint8_t out[352]);

/*@
  requires \valid_read(in + (0 .. MLKEM_POLY_U_BYTES - 1));
  requires \valid(r + (0 .. MLKEM_N - 1));
  requires \separated(in + (0 .. MLKEM_POLY_U_BYTES - 1), r + (0 .. MLKEM_N - 1));
  terminates \true;
  exits \false;
  assigns r[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> 0 <= r[i] < MLKEM_Q;
*/
void mlkem_poly_decompress_u(const uint8_t in[352], int16_t r[256]);

/*@
  requires \valid_read(a + (0 .. MLKEM_N - 1));
  requires \valid(out + (0 .. MLKEM_POLY_V_BYTES - 1));
  requires \separated(a + (0 .. MLKEM_N - 1), out + (0 .. MLKEM_POLY_V_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. MLKEM_POLY_V_BYTES - 1];
*/
void mlkem_poly_compress_v(const int16_t a[256], uint8_t out[160]);

/*@
  requires \valid_read(in + (0 .. MLKEM_POLY_V_BYTES - 1));
  requires \valid(r + (0 .. MLKEM_N - 1));
  requires \separated(in + (0 .. MLKEM_POLY_V_BYTES - 1), r + (0 .. MLKEM_N - 1));
  terminates \true;
  exits \false;
  assigns r[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> 0 <= r[i] < MLKEM_Q;
*/
void mlkem_poly_decompress_v(const uint8_t in[160], int16_t r[256]);

/*@
  requires \valid_read(msg + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid(r + (0 .. MLKEM_N - 1));
  requires \separated(msg + (0 .. MLKEM_SEED_BYTES - 1), r + (0 .. MLKEM_N - 1));
  terminates \true;
  exits \false;
  assigns r[0 .. MLKEM_N - 1];
  ensures \forall integer i; 0 <= i < MLKEM_N ==> 0 <= r[i] < MLKEM_Q;
*/
void mlkem_poly_frommsg(const uint8_t msg[32], int16_t r[256]);

/*@
  requires \valid_read(a + (0 .. MLKEM_N - 1));
  requires \valid(msg + (0 .. MLKEM_SEED_BYTES - 1));
  requires \separated(a + (0 .. MLKEM_N - 1), msg + (0 .. MLKEM_SEED_BYTES - 1));
  terminates \true;
  exits \false;
  assigns msg[0 .. MLKEM_SEED_BYTES - 1];
*/
void mlkem_poly_tomsg(const int16_t a[256], uint8_t msg[32]);

/*@
  requires \valid_read(rho + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid(a_hat + (0 .. MLKEM_N - 1));
  requires \separated(rho + (0 .. MLKEM_SEED_BYTES - 1), a_hat + (0 .. MLKEM_N - 1));
  terminates \true;
  exits \false;
  assigns a_hat[0 .. MLKEM_N - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==>
    (\forall integer k; 0 <= k < MLKEM_N ==> 0 <= a_hat[k] < MLKEM_Q);
*/
int mlkem_sample_ntt(const uint8_t rho[32], uint8_t j, uint8_t i, int16_t a_hat[256]);

/*@
  requires \valid_read(buf + (0 .. MLKEM_PRF_ETA2_BYTES - 1));
  requires \valid(r + (0 .. MLKEM_N - 1));
  requires \separated(buf + (0 .. MLKEM_PRF_ETA2_BYTES - 1), r + (0 .. MLKEM_N - 1));
  terminates \true;
  exits \false;
  assigns r[0 .. MLKEM_N - 1];
  ensures \forall integer k; 0 <= k < MLKEM_N ==>
    r[k] == MlkemCbd2Coeff(buf, k) && -2 <= r[k] <= 2;
*/
void mlkem_sample_poly_cbd2(const uint8_t buf[128], int16_t r[256]);

/*@
  requires \valid_read(sigma + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid(out + (0 .. MLKEM_PRF_ETA2_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. MLKEM_PRF_ETA2_BYTES - 1];
*/
void mlkem_prf_eta2(const uint8_t sigma[32], uint8_t nonce, uint8_t out[128]);

#endif /* MLKEM1024_CODEC_SPEC_H */
