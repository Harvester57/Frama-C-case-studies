/*
 * mlkem1024_codec.c -- Pure ISO C99 constant-time FIPS 203 ML-KEM-1024
 * division-free Compress_d/Decompress_d (d in {1, 5, 11}), ByteEncode/ByteDecode
 * (d in {1, 5, 11, 12}), strict modulus-checked ByteDecode_12, polynomial
 * compress/decompress/msg codecs, SampleNTT (Alg 7), SamplePolyCBD_2 (Alg 8),
 * and PRF_{eta2} (SHAKE256).
 *
 * Verified against the fully closed ACSL specification in mlkem1024_codec_spec.h.
 * Zero dynamic allocation, zero pointer casts, zero short-circuit &&/|| in loop ifs.
 */
#include "mlkem1024_codec_spec.h"
#include "mlkem1024_ntt_spec.h"

uint16_t mlkem_compress_1(int16_t x) {
  uint64_t num = (((uint64_t)(uint16_t)x) * 2ULL) + MLKEM_COMPRESS_HALF_Q;
  uint64_t q_est = (num * MLKEM_COMPRESS_MUL) / (1ULL << MLKEM_COMPRESS_SHIFT);
  uint64_t masked = q_est % 2ULL;

  //@ assert (integer)num == ((integer)x * 2) + 1664;
  //@ assert 0 <= (integer)num <= 8320;
  //@ assert (integer)num == 3329 * ((integer)num / 3329) + ((integer)num % 3329);
  //@ assert (integer)num * 2580335 == ((integer)num / 3329) * 8589934592 + (623 * ((integer)num / 3329) + 2580335 * ((integer)num % 3329));
  //@ assert 0 <= 623 * ((integer)num / 3329) + 2580335 * ((integer)num % 3329) < 8589934592;
  //@ assert (integer)q_est == ((integer)num * 2580335) / 8589934592;
  //@ assert (integer)q_est == (integer)num / 3329;
  return (uint16_t)masked;
}

uint16_t mlkem_compress_5(int16_t x) {
  uint64_t num = (((uint64_t)(uint16_t)x) * 32ULL) + MLKEM_COMPRESS_HALF_Q;
  uint64_t q_est = (num * MLKEM_COMPRESS_MUL) / (1ULL << MLKEM_COMPRESS_SHIFT);
  uint64_t masked = q_est % 32ULL;

  //@ assert (integer)num == ((integer)x * 32) + 1664;
  //@ assert 0 <= (integer)num <= 108160;
  //@ assert (integer)num == 3329 * ((integer)num / 3329) + ((integer)num % 3329);
  //@ assert (integer)num * 2580335 == ((integer)num / 3329) * 8589934592 + (623 * ((integer)num / 3329) + 2580335 * ((integer)num % 3329));
  //@ assert 0 <= 623 * ((integer)num / 3329) + 2580335 * ((integer)num % 3329) < 8589934592;
  //@ assert (integer)q_est == ((integer)num * 2580335) / 8589934592;
  //@ assert (integer)q_est == (integer)num / 3329;
  return (uint16_t)masked;
}

uint16_t mlkem_compress_11(int16_t x) {
  uint64_t num = (((uint64_t)(uint16_t)x) * 2048ULL) + MLKEM_COMPRESS_HALF_Q;
  uint64_t q_est = (num * MLKEM_COMPRESS_MUL) / (1ULL << MLKEM_COMPRESS_SHIFT);
  uint64_t masked = q_est % 2048ULL;

  //@ assert (integer)num == ((integer)x * 2048) + 1664;
  //@ assert 0 <= (integer)num <= 6817408;
  //@ assert (integer)num == 3329 * ((integer)num / 3329) + ((integer)num % 3329);
  //@ assert (integer)num * 2580335 == ((integer)num / 3329) * 8589934592 + (623 * ((integer)num / 3329) + 2580335 * ((integer)num % 3329));
  //@ assert 0 <= 623 * ((integer)num / 3329) + 2580335 * ((integer)num % 3329) < 8589934592;
  //@ assert (integer)q_est == ((integer)num * 2580335) / 8589934592;
  //@ assert (integer)q_est == (integer)num / 3329;
  return (uint16_t)masked;
}

int16_t mlkem_decompress_1(uint16_t y) {
  uint32_t v = (((uint32_t)y * MLKEM_Q_U) + 1U) / 2U;
  return (int16_t)v;
}

int16_t mlkem_decompress_5(uint16_t y) {
  uint32_t v = (((uint32_t)y * MLKEM_Q_U) + 16U) / 32U;
  return (int16_t)v;
}

int16_t mlkem_decompress_11(uint16_t y) {
  uint32_t v = (((uint32_t)y * MLKEM_Q_U) + 1024U) / 2048U;
  return (int16_t)v;
}

void mlkem_byte_encode_12(const int16_t f[256], uint8_t out[384]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= 128;
    loop assigns i, out[0 .. MLKEM_POLY_BYTES - 1];
    loop variant 128 - i;
  */
  for (i = 0U; i < 128U; i++) {
    uint32_t t0 = (uint32_t)(uint16_t)f[2U * i];
    uint32_t t1 = (uint32_t)(uint16_t)f[(2U * i) + 1U];
    uint32_t o = 3U * i;
    out[o] = (uint8_t)(t0 & 0xFFU);
    out[o + 1U] = (uint8_t)(((t0 >> 8U) & 0x0FU) | ((t1 & 0x0FU) << 4U));
    out[o + 2U] = (uint8_t)((t1 >> 4U) & 0xFFU);
  }
}

void mlkem_byte_decode_12(const uint8_t in[384], int16_t f[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= 128;
    loop invariant \forall integer k; 0 <= k < 2 * i ==> 0 <= f[k] < MLKEM_Q;
    loop assigns i, f[0 .. MLKEM_N - 1];
    loop variant 128 - i;
  */
  for (i = 0U; i < 128U; i++) {
    uint32_t o = 3U * i;
    uint32_t b0 = (uint32_t)in[o];
    uint32_t b1 = (uint32_t)in[o + 1U];
    uint32_t b2 = (uint32_t)in[o + 2U];
    uint32_t d0 = b0 + (256U * (b1 % 16U));
    uint32_t d1 = (b1 / 16U) + (16U * b2);
    f[2U * i] = mlkem_csubq((int16_t)d0);
    f[(2U * i) + 1U] = mlkem_csubq((int16_t)d1);
  }
}

int mlkem_byte_decode_12_strict(const uint8_t in[384], int16_t f[256]) {
  uint32_t i = 0U;
  int invalid = 0;

  /*@
    loop invariant 0 <= i <= 128;
    loop invariant invalid == 0 || invalid == 1;
    loop invariant invalid == 0 <==>
      (\forall integer k; 0 <= k < 2 * i ==> MlkemDecode12Raw(in, k) < MLKEM_Q);
    loop invariant \forall integer k; 0 <= k < 2 * i ==>
      f[k] == MlkemDecode12Raw(in, k);
    loop assigns i, invalid, f[0 .. MLKEM_N - 1];
    loop variant 128 - i;
  */
  for (i = 0U; i < 128U; i++) {
    uint32_t o = 3U * i;
    uint32_t b0 = (uint32_t)in[o];
    uint32_t b1 = (uint32_t)in[o + 1U];
    uint32_t b2 = (uint32_t)in[o + 2U];
    uint32_t d0 = b0 + (256U * (b1 % 16U));
    uint32_t d1 = (b1 / 16U) + (16U * b2);

    //@ assert (integer)d0 == MlkemDecode12Raw(in, 2 * (integer)i);
    //@ assert (integer)d1 == MlkemDecode12Raw(in, (2 * (integer)i) + 1);

    if (d0 >= MLKEM_Q_U) {
      invalid = 1;
    }
    if (d1 >= MLKEM_Q_U) {
      invalid = 1;
    }

    f[2U * i] = (int16_t)d0;
    f[(2U * i) + 1U] = (int16_t)d1;
  }

  if (invalid != 0) {
    return -1;
  }
  return 0;
}

void mlkem_byte_encode_11(const uint16_t f[256], uint8_t out[352]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= 32;
    loop assigns i, out[0 .. MLKEM_POLY_U_BYTES - 1];
    loop variant 32 - i;
  */
  for (i = 0U; i < 32U; i++) {
    uint32_t fi = 8U * i;
    uint32_t oi = 11U * i;
    uint32_t t0 = (uint32_t)f[fi];
    uint32_t t1 = (uint32_t)f[fi + 1U];
    uint32_t t2 = (uint32_t)f[fi + 2U];
    uint32_t t3 = (uint32_t)f[fi + 3U];
    uint32_t t4 = (uint32_t)f[fi + 4U];
    uint32_t t5 = (uint32_t)f[fi + 5U];
    uint32_t t6 = (uint32_t)f[fi + 6U];
    uint32_t t7 = (uint32_t)f[fi + 7U];

    out[oi]       = (uint8_t)(t0 & 0xFFU);
    out[oi + 1U]  = (uint8_t)(((t0 >> 8U) & 0x07U) | ((t1 & 0x1FU) << 3U));
    out[oi + 2U]  = (uint8_t)(((t1 >> 5U) & 0x3FU) | ((t2 & 0x03U) << 6U));
    out[oi + 3U]  = (uint8_t)((t2 >> 2U) & 0xFFU);
    out[oi + 4U]  = (uint8_t)(((t2 >> 10U) & 0x01U) | ((t3 & 0x7FU) << 1U));
    out[oi + 5U]  = (uint8_t)(((t3 >> 7U) & 0x0FU) | ((t4 & 0x0FU) << 4U));
    out[oi + 6U]  = (uint8_t)(((t4 >> 4U) & 0x7FU) | ((t5 & 0x01U) << 7U));
    out[oi + 7U]  = (uint8_t)((t5 >> 1U) & 0xFFU);
    out[oi + 8U]  = (uint8_t)(((t5 >> 9U) & 0x03U) | ((t6 & 0x3FU) << 2U));
    out[oi + 9U]  = (uint8_t)(((t6 >> 6U) & 0x1FU) | ((t7 & 0x07U) << 5U));
    out[oi + 10U] = (uint8_t)((t7 >> 3U) & 0xFFU);
  }
}

void mlkem_byte_decode_11(const uint8_t in[352], uint16_t f[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= 32;
    loop invariant \forall integer k; 0 <= k < 8 * i ==> f[k] < 2048;
    loop assigns i, f[0 .. MLKEM_N - 1];
    loop variant 32 - i;
  */
  for (i = 0U; i < 32U; i++) {
    uint32_t fi = 8U * i;
    uint32_t ii = 11U * i;
    uint32_t b0  = (uint32_t)in[ii];
    uint32_t b1  = (uint32_t)in[ii + 1U];
    uint32_t b2  = (uint32_t)in[ii + 2U];
    uint32_t b3  = (uint32_t)in[ii + 3U];
    uint32_t b4  = (uint32_t)in[ii + 4U];
    uint32_t b5  = (uint32_t)in[ii + 5U];
    uint32_t b6  = (uint32_t)in[ii + 6U];
    uint32_t b7  = (uint32_t)in[ii + 7U];
    uint32_t b8  = (uint32_t)in[ii + 8U];
    uint32_t b9  = (uint32_t)in[ii + 9U];
    uint32_t b10 = (uint32_t)in[ii + 10U];

    f[fi]      = (uint16_t)(b0 + (256U * (b1 % 8U)));
    f[fi + 1U] = (uint16_t)((b1 / 8U) + (32U * (b2 % 64U)));
    f[fi + 2U] = (uint16_t)((b2 / 64U) + (4U * b3) + (1024U * (b4 % 2U)));
    f[fi + 3U] = (uint16_t)((b4 / 2U) + (128U * (b5 % 16U)));
    f[fi + 4U] = (uint16_t)((b5 / 16U) + (16U * (b6 % 128U)));
    f[fi + 5U] = (uint16_t)((b6 / 128U) + (2U * b7) + (512U * (b8 % 4U)));
    f[fi + 6U] = (uint16_t)((b8 / 4U) + (64U * (b9 % 32U)));
    f[fi + 7U] = (uint16_t)((b9 / 32U) + (8U * b10));
  }
}

void mlkem_byte_encode_5(const uint16_t f[256], uint8_t out[160]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= 32;
    loop assigns i, out[0 .. MLKEM_POLY_V_BYTES - 1];
    loop variant 32 - i;
  */
  for (i = 0U; i < 32U; i++) {
    uint32_t fi = 8U * i;
    uint32_t oi = 5U * i;
    uint32_t t0 = (uint32_t)f[fi];
    uint32_t t1 = (uint32_t)f[fi + 1U];
    uint32_t t2 = (uint32_t)f[fi + 2U];
    uint32_t t3 = (uint32_t)f[fi + 3U];
    uint32_t t4 = (uint32_t)f[fi + 4U];
    uint32_t t5 = (uint32_t)f[fi + 5U];
    uint32_t t6 = (uint32_t)f[fi + 6U];
    uint32_t t7 = (uint32_t)f[fi + 7U];

    out[oi]      = (uint8_t)((t0 & 0x1FU) | ((t1 & 0x07U) << 5U));
    out[oi + 1U] = (uint8_t)(((t1 >> 3U) & 0x03U) | ((t2 & 0x1FU) << 2U) | ((t3 & 0x01U) << 7U));
    out[oi + 2U] = (uint8_t)(((t3 >> 1U) & 0x0FU) | ((t4 & 0x0FU) << 4U));
    out[oi + 3U] = (uint8_t)(((t4 >> 4U) & 0x01U) | ((t5 & 0x1FU) << 1U) | ((t6 & 0x03U) << 6U));
    out[oi + 4U] = (uint8_t)(((t6 >> 2U) & 0x07U) | ((t7 & 0x1FU) << 3U));
  }
}

void mlkem_byte_decode_5(const uint8_t in[160], uint16_t f[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= 32;
    loop invariant \forall integer k; 0 <= k < 8 * i ==> f[k] < 32;
    loop assigns i, f[0 .. MLKEM_N - 1];
    loop variant 32 - i;
  */
  for (i = 0U; i < 32U; i++) {
    uint32_t fi = 8U * i;
    uint32_t ii = 5U * i;
    uint32_t b0 = (uint32_t)in[ii];
    uint32_t b1 = (uint32_t)in[ii + 1U];
    uint32_t b2 = (uint32_t)in[ii + 2U];
    uint32_t b3 = (uint32_t)in[ii + 3U];
    uint32_t b4 = (uint32_t)in[ii + 4U];

    f[fi]      = (uint16_t)(b0 % 32U);
    f[fi + 1U] = (uint16_t)((b0 / 32U) + (8U * (b1 % 4U)));
    f[fi + 2U] = (uint16_t)((b1 / 4U) % 32U);
    f[fi + 3U] = (uint16_t)((b1 / 128U) + (2U * (b2 % 16U)));
    f[fi + 4U] = (uint16_t)((b2 / 16U) + (16U * (b3 % 2U)));
    f[fi + 5U] = (uint16_t)((b3 / 2U) % 32U);
    f[fi + 6U] = (uint16_t)((b3 / 64U) + (4U * (b4 % 8U)));
    f[fi + 7U] = (uint16_t)(b4 / 8U);
  }
}

void mlkem_byte_encode_1(const uint16_t f[256], uint8_t out[32]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLKEM_SEED_BYTES;
    loop assigns i, out[0 .. MLKEM_SEED_BYTES - 1];
    loop variant MLKEM_SEED_BYTES - i;
  */
  for (i = 0U; i < MLKEM_SEED_BYTES; i++) {
    uint32_t fi = 8U * i;
    uint32_t byte_val =
      ((uint32_t)f[fi]) |
      (((uint32_t)f[fi + 1U]) << 1U) |
      (((uint32_t)f[fi + 2U]) << 2U) |
      (((uint32_t)f[fi + 3U]) << 3U) |
      (((uint32_t)f[fi + 4U]) << 4U) |
      (((uint32_t)f[fi + 5U]) << 5U) |
      (((uint32_t)f[fi + 6U]) << 6U) |
      (((uint32_t)f[fi + 7U]) << 7U);
    out[i] = (uint8_t)byte_val;
  }
}

void mlkem_byte_decode_1(const uint8_t in[32], uint16_t f[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLKEM_SEED_BYTES;
    loop invariant \forall integer k; 0 <= k < 8 * i ==> f[k] < 2;
    loop assigns i, f[0 .. MLKEM_N - 1];
    loop variant MLKEM_SEED_BYTES - i;
  */
  for (i = 0U; i < MLKEM_SEED_BYTES; i++) {
    uint32_t b = (uint32_t)in[i];
    uint32_t fi = 8U * i;
    f[fi]      = (uint16_t)(b % 2U);
    f[fi + 1U] = (uint16_t)((b / 2U) % 2U);
    f[fi + 2U] = (uint16_t)((b / 4U) % 2U);
    f[fi + 3U] = (uint16_t)((b / 8U) % 2U);
    f[fi + 4U] = (uint16_t)((b / 16U) % 2U);
    f[fi + 5U] = (uint16_t)((b / 32U) % 2U);
    f[fi + 6U] = (uint16_t)((b / 64U) % 2U);
    f[fi + 7U] = (uint16_t)((b / 128U) % 2U);
  }
}

void mlkem_poly_compress_u(const int16_t a[256], uint8_t out[352]) {
  uint16_t tmp[256] = { 0U };
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLKEM_N;
    loop invariant \forall integer k; 0 <= k < i ==> tmp[k] < 2048;
    loop assigns i, tmp[0 .. MLKEM_N - 1];
    loop variant MLKEM_N - i;
  */
  for (i = 0U; i < MLKEM_N; i++) {
    int16_t c = mlkem_freeze(a[i]);
    tmp[i] = mlkem_compress_11(c);
  }
  mlkem_byte_encode_11(tmp, out);
}

void mlkem_poly_decompress_u(const uint8_t in[352], int16_t r[256]) {
  uint16_t tmp[256] = { 0U };
  uint32_t i = 0U;

  mlkem_byte_decode_11(in, tmp);

  /*@
    loop invariant 0 <= i <= MLKEM_N;
    loop invariant \forall integer k; 0 <= k < i ==> 0 <= r[k] < MLKEM_Q;
    loop assigns i, r[0 .. MLKEM_N - 1];
    loop variant MLKEM_N - i;
  */
  for (i = 0U; i < MLKEM_N; i++) {
    r[i] = mlkem_decompress_11(tmp[i]);
  }
}

void mlkem_poly_compress_v(const int16_t a[256], uint8_t out[160]) {
  uint16_t tmp[256] = { 0U };
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLKEM_N;
    loop invariant \forall integer k; 0 <= k < i ==> tmp[k] < 32;
    loop assigns i, tmp[0 .. MLKEM_N - 1];
    loop variant MLKEM_N - i;
  */
  for (i = 0U; i < MLKEM_N; i++) {
    int16_t c = mlkem_freeze(a[i]);
    tmp[i] = mlkem_compress_5(c);
  }
  mlkem_byte_encode_5(tmp, out);
}

void mlkem_poly_decompress_v(const uint8_t in[160], int16_t r[256]) {
  uint16_t tmp[256] = { 0U };
  uint32_t i = 0U;

  mlkem_byte_decode_5(in, tmp);

  /*@
    loop invariant 0 <= i <= MLKEM_N;
    loop invariant \forall integer k; 0 <= k < i ==> 0 <= r[k] < MLKEM_Q;
    loop assigns i, r[0 .. MLKEM_N - 1];
    loop variant MLKEM_N - i;
  */
  for (i = 0U; i < MLKEM_N; i++) {
    r[i] = mlkem_decompress_5(tmp[i]);
  }
}

void mlkem_poly_frommsg(const uint8_t msg[32], int16_t r[256]) {
  uint16_t bits[256] = { 0U };
  uint32_t i = 0U;

  mlkem_byte_decode_1(msg, bits);

  /*@
    loop invariant 0 <= i <= MLKEM_N;
    loop invariant \forall integer k; 0 <= k < i ==> 0 <= r[k] < MLKEM_Q;
    loop assigns i, r[0 .. MLKEM_N - 1];
    loop variant MLKEM_N - i;
  */
  for (i = 0U; i < MLKEM_N; i++) {
    r[i] = mlkem_decompress_1(bits[i]);
  }
}

void mlkem_poly_tomsg(const int16_t a[256], uint8_t msg[32]) {
  uint16_t bits[256] = { 0U };
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLKEM_N;
    loop invariant \forall integer k; 0 <= k < i ==> bits[k] < 2;
    loop assigns i, bits[0 .. MLKEM_N - 1];
    loop variant MLKEM_N - i;
  */
  for (i = 0U; i < MLKEM_N; i++) {
    int16_t c = mlkem_freeze(a[i]);
    bits[i] = mlkem_compress_1(c);
  }
  mlkem_byte_encode_1(bits, msg);
}

int mlkem_sample_ntt(const uint8_t rho[32], uint8_t j, uint8_t i, int16_t a_hat[256]) {
  keccak_state_t st;
  uint8_t j_byte = j;
  uint8_t i_byte = i;
  uint8_t buf[SHAKE128_RATE] = { 0U };
  uint32_t blocks = 0U;
  uint32_t count = 0U;

  shake128_init(&st);
  keccak_absorb(&st, rho, MLKEM_SEED_BYTES);
  keccak_absorb(&st, &j_byte, 1U);
  keccak_absorb(&st, &i_byte, 1U);
  keccak_finalize(&st);

  /*@
    loop invariant 0 <= blocks <= MLKEM_XOF_MAX_BLOCKS;
    loop invariant 0 <= count <= MLKEM_N;
    loop invariant KeccakValidState(&st);
    loop invariant st.finalized == 1;
    loop invariant \forall integer k; 0 <= k < count ==> 0 <= a_hat[k] < MLKEM_Q;
    loop assigns blocks, count, st.lanes[0 .. KECCAK_STATE_LANES - 1], st.pos,
                 buf[0 .. SHAKE128_RATE - 1], a_hat[0 .. MLKEM_N - 1];
    loop variant MLKEM_XOF_MAX_BLOCKS - blocks;
  */
  for (blocks = 0U; blocks < MLKEM_XOF_MAX_BLOCKS; blocks++) {
    uint32_t pos = 0U;

    if (count >= MLKEM_N) {
      break;
    }

    keccak_squeeze(&st, buf, SHAKE128_RATE);

    /*@
      loop invariant 0 <= pos <= SHAKE128_RATE;
      loop invariant pos % 3 == 0;
      loop invariant 0 <= count <= MLKEM_N;
      loop invariant \forall integer k; 0 <= k < count ==> 0 <= a_hat[k] < MLKEM_Q;
      loop assigns pos, count, a_hat[0 .. MLKEM_N - 1];
      loop variant SHAKE128_RATE - pos;
    */
    for (pos = 0U; pos < SHAKE128_RATE; pos += 3U) {
      uint32_t b0 = (uint32_t)buf[pos];
      uint32_t b1 = (uint32_t)buf[pos + 1U];
      uint32_t b2 = (uint32_t)buf[pos + 2U];
      uint32_t d1 = b0 + (256U * (b1 % 16U));
      uint32_t d2 = (b1 / 16U) + (16U * b2);

      if (count < MLKEM_N) {
        if (d1 < MLKEM_Q_U) {
          a_hat[count] = (int16_t)d1;
          count++;
        }
      }
      if (count < MLKEM_N) {
        if (d2 < MLKEM_Q_U) {
          a_hat[count] = (int16_t)d2;
          count++;
        }
      }
    }
  }

  if (count < MLKEM_N) {
    return -1;
  }
  return 0;
}

void mlkem_sample_poly_cbd2(const uint8_t buf[128], int16_t r[256]) {
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLKEM_PRF_ETA2_BYTES;
    loop invariant \forall integer k; 0 <= k < 2 * i ==>
      r[k] == MlkemCbd2Coeff(buf, k) && -2 <= r[k] <= 2;
    loop assigns i, r[0 .. MLKEM_N - 1];
    loop variant MLKEM_PRF_ETA2_BYTES - i;
  */
  for (i = 0U; i < MLKEM_PRF_ETA2_BYTES; i++) {
    uint32_t b = (uint32_t)buf[i];
    int32_t a0 = (int32_t)(b % 2U) + (int32_t)((b / 2U) % 2U);
    int32_t b0 = (int32_t)((b / 4U) % 2U) + (int32_t)((b / 8U) % 2U);
    int32_t a1 = (int32_t)((b / 16U) % 2U) + (int32_t)((b / 32U) % 2U);
    int32_t b1 = (int32_t)((b / 64U) % 2U) + (int32_t)((b / 128U) % 2U);

    r[2U * i] = (int16_t)(a0 - b0);
    r[(2U * i) + 1U] = (int16_t)(a1 - b1);
  }
}

void mlkem_prf_eta2(const uint8_t sigma[32], uint8_t nonce, uint8_t out[128]) {
  uint8_t in_buf[33] = { 0U };
  uint32_t i = 0U;

  /*@
    loop invariant 0 <= i <= MLKEM_SEED_BYTES;
    loop invariant \forall integer k; 0 <= k < i ==> in_buf[k] == sigma[k];
    loop assigns i, in_buf[0 .. MLKEM_SEED_BYTES - 1];
    loop variant MLKEM_SEED_BYTES - i;
  */
  for (i = 0U; i < MLKEM_SEED_BYTES; i++) {
    in_buf[i] = sigma[i];
  }
  in_buf[MLKEM_SEED_BYTES] = nonce;

  shake256(in_buf, 33U, out, MLKEM_PRF_ETA2_BYTES);
}
