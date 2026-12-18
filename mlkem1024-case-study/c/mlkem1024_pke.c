/*
 * mlkem1024_pke.c -- Pure ISO C99 FIPS 203 Section 5 K-PKE implementation
 * for ML-KEM-1024 (k = 4, eta1 = 2, eta2 = 2, d_u = 11, d_v = 5).
 *
 * Zero dynamic allocation, zero pointer-aliasing casts, zero short-circuit
 * && / || inside loop if statements, zero-initialized local scratch arrays,
 * and complete local secret zeroization before return.
 */
#include "mlkem1024_pke_spec.h"

/*@
  requires len <= 1024U;
  requires len > 0 ==> \valid(buf + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> buf[i] == 0;
*/
static void pke_zero_u8(uint8_t *buf, uint32_t len) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant \forall integer k; 0 <= k < i ==> buf[k] == 0;
    loop assigns i, buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
    loop variant len - i;
  */
  for (i = 0U; i < len; i++) {
    buf[i] = 0U;
  }
}

/*@
  requires len <= 1024U;
  requires len > 0 ==> \valid(buf + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> buf[i] == 0;
*/
static void pke_zero_i16(int16_t *buf, uint32_t len) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant \forall integer k; 0 <= k < i ==> buf[k] == 0;
    loop assigns i, buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
    loop variant len - i;
  */
  for (i = 0U; i < len; i++) {
    buf[i] = 0;
  }
}

void mlkem1024_prepare_keygen_seed(const uint8_t d[32], uint8_t out[33]) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= MLKEM_SEED_BYTES;
    loop invariant \forall integer k; 0 <= k < i ==> out[k] == d[k];
    loop assigns i, out[0 .. MLKEM_SEED_BYTES - 1];
    loop variant MLKEM_SEED_BYTES - i;
  */
  for (i = 0U; i < MLKEM_SEED_BYTES; i++) {
    out[i] = d[i];
  }
  out[MLKEM_SEED_BYTES] = (uint8_t)MLKEM_K;
}

int mlkem1024_kpke_keygen(const uint8_t d[32],
                          uint8_t ek_pke[1568],
                          uint8_t dk_pke[1536]) {
  uint8_t seed_buf[33] = { 0U };
  uint8_t g_out[64] = { 0U };
  uint8_t prf_buf[MLKEM_PRF_ETA2_BYTES] = { 0U };
  int16_t s_hat[1024] = { 0 };
  int16_t a_ij[MLKEM_N] = { 0 };
  int16_t t_acc[MLKEM_N] = { 0 };
  int16_t e_i[MLKEM_N] = { 0 };
  int16_t t_i[MLKEM_N] = { 0 };
  uint32_t i;
  uint32_t j;
  uint32_t k;

  /* Step 1: (rho, sigma) = G(d || k) with k = 4 (FIPS 203 Section 6.1) */
  mlkem1024_prepare_keygen_seed(d, seed_buf);
  sha3_512(seed_buf, 33U, g_out);

  /* Step 2: Sample secret vector s[0..3] with nonces 0..3 and compute s_hat = NTT(s) */
  /*@
    loop invariant 0 <= j <= MLKEM_K;
    loop invariant \forall integer idx; 0 <= idx < (integer)j * 256 ==>
      -1664 <= s_hat[idx] <= 1664;
    loop assigns j, prf_buf[0 .. MLKEM_PRF_ETA2_BYTES - 1], s_hat[0 .. 1023];
    loop variant MLKEM_K - j;
  */
  for (j = 0U; j < MLKEM_K; j++) {
    mlkem_prf_eta2(g_out + MLKEM_SEED_BYTES, (uint8_t)j, prf_buf);
    mlkem_sample_poly_cbd2(prf_buf, s_hat + (j * MLKEM_N));
    mlkem_ntt(s_hat + (j * MLKEM_N));
  }

  /* Step 3: For each row i in 0..3, compute t_hat[i] = sum_j A_hat[i][j] o s_hat[j] + e_hat[i] */
  /*@
    loop invariant 0 <= i <= MLKEM_K;
    loop invariant \forall integer idx; 0 <= idx < 1024 ==>
      -1664 <= s_hat[idx] <= 1664;
    loop assigns i, j, a_ij[0 .. MLKEM_N - 1], t_acc[0 .. MLKEM_N - 1],
                 e_i[0 .. MLKEM_N - 1], t_i[0 .. MLKEM_N - 1],
                 prf_buf[0 .. MLKEM_PRF_ETA2_BYTES - 1],
                 ek_pke[0 .. MLKEM_DK_PKE_BYTES - 1];
    loop variant MLKEM_K - i;
  */
  for (i = 0U; i < MLKEM_K; i++) {
    pke_zero_i16(t_acc, MLKEM_N);

    /*@
      loop invariant 0 <= j <= MLKEM_K;
      loop invariant \forall integer c; 0 <= c < MLKEM_N ==>
        -1664 <= t_acc[c] <= 1664;
      loop assigns j, a_ij[0 .. MLKEM_N - 1], t_acc[0 .. MLKEM_N - 1];
      loop variant MLKEM_K - j;
    */
    for (j = 0U; j < MLKEM_K; j++) {
      if (mlkem_sample_ntt(g_out, (uint8_t)j, (uint8_t)i, a_ij) != 0) {
        pke_zero_u8(seed_buf, 33U);
        pke_zero_u8(g_out, 64U);
        pke_zero_u8(prf_buf, MLKEM_PRF_ETA2_BYTES);
        pke_zero_i16(s_hat, 1024U);
        pke_zero_i16(a_ij, MLKEM_N);
        pke_zero_i16(t_acc, MLKEM_N);
        pke_zero_i16(e_i, MLKEM_N);
        pke_zero_i16(t_i, MLKEM_N);
        return -1;
      }
      mlkem_poly_basemul_acc(t_acc, a_ij, s_hat + (j * MLKEM_N));
    }

    mlkem_prf_eta2(g_out + MLKEM_SEED_BYTES, (uint8_t)(MLKEM_K + i), prf_buf);
    mlkem_sample_poly_cbd2(prf_buf, e_i);
    mlkem_ntt(e_i);
    mlkem_poly_add(t_i, t_acc, e_i);
    mlkem_poly_canonicalize(t_i);
    mlkem_byte_encode_12(t_i, ek_pke + (i * MLKEM_POLY_BYTES));
  }

  /* Step 4: Append rho = g_out[0..31] to ek_pke[1536..1567] */
  /*@
    loop invariant 0 <= k <= MLKEM_SEED_BYTES;
    loop assigns k, ek_pke[MLKEM_DK_PKE_BYTES .. MLKEM_EK_BYTES - 1];
    loop variant MLKEM_SEED_BYTES - k;
  */
  for (k = 0U; k < MLKEM_SEED_BYTES; k++) {
    ek_pke[MLKEM_DK_PKE_BYTES + k] = g_out[k];
  }

  /* Step 5: Canonicalize and encode s_hat[0..3] into dk_pke[0..1535] */
  /*@
    loop invariant 0 <= i <= MLKEM_K;
    loop assigns i, s_hat[0 .. 1023], dk_pke[0 .. MLKEM_DK_PKE_BYTES - 1];
    loop variant MLKEM_K - i;
  */
  for (i = 0U; i < MLKEM_K; i++) {
    mlkem_poly_canonicalize(s_hat + (i * MLKEM_N));
    mlkem_byte_encode_12(s_hat + (i * MLKEM_N), dk_pke + (i * MLKEM_POLY_BYTES));
  }

  pke_zero_u8(seed_buf, 33U);
  pke_zero_u8(g_out, 64U);
  pke_zero_u8(prf_buf, MLKEM_PRF_ETA2_BYTES);
  pke_zero_i16(s_hat, 1024U);
  pke_zero_i16(a_ij, MLKEM_N);
  pke_zero_i16(t_acc, MLKEM_N);
  pke_zero_i16(e_i, MLKEM_N);
  pke_zero_i16(t_i, MLKEM_N);
  return 0;
}

int mlkem1024_kpke_encrypt(const uint8_t ek_pke[1568],
                           const uint8_t m[32],
                           const uint8_t r[32],
                           uint8_t ct[1568]) {
  uint8_t prf_buf[MLKEM_PRF_ETA2_BYTES] = { 0U };
  int16_t y_hat[1024] = { 0 };
  int16_t a_ji[MLKEM_N] = { 0 };
  int16_t acc[MLKEM_N] = { 0 };
  int16_t e1_i[MLKEM_N] = { 0 };
  int16_t u_i[MLKEM_N] = { 0 };
  int16_t t_j[MLKEM_N] = { 0 };
  int16_t e2[MLKEM_N] = { 0 };
  int16_t mu[MLKEM_N] = { 0 };
  int16_t v_tmp[MLKEM_N] = { 0 };
  int16_t v_poly[MLKEM_N] = { 0 };
  uint32_t i;
  uint32_t j;

  /* Step 1: Sample y[0..3] with nonces 0..3 and compute y_hat = NTT(y) */
  /*@
    loop invariant 0 <= j <= MLKEM_K;
    loop invariant \forall integer idx; 0 <= idx < (integer)j * 256 ==>
      -1664 <= y_hat[idx] <= 1664;
    loop assigns j, prf_buf[0 .. MLKEM_PRF_ETA2_BYTES - 1], y_hat[0 .. 1023];
    loop variant MLKEM_K - j;
  */
  for (j = 0U; j < MLKEM_K; j++) {
    mlkem_prf_eta2(r, (uint8_t)j, prf_buf);
    mlkem_sample_poly_cbd2(prf_buf, y_hat + (j * MLKEM_N));
    mlkem_ntt(y_hat + (j * MLKEM_N));
  }

  /* Step 2: Compute u[i] = InvNTT(sum_j A_hat^T[i][j] o y_hat[j]) + e1[i] */
  /*@
    loop invariant 0 <= i <= MLKEM_K;
    loop invariant \forall integer idx; 0 <= idx < 1024 ==>
      -1664 <= y_hat[idx] <= 1664;
    loop assigns i, j, a_ji[0 .. MLKEM_N - 1], acc[0 .. MLKEM_N - 1],
                 e1_i[0 .. MLKEM_N - 1], u_i[0 .. MLKEM_N - 1],
                 prf_buf[0 .. MLKEM_PRF_ETA2_BYTES - 1],
                 ct[0 .. MLKEM_K * MLKEM_POLY_U_BYTES - 1];
    loop variant MLKEM_K - i;
  */
  for (i = 0U; i < MLKEM_K; i++) {
    pke_zero_i16(acc, MLKEM_N);

    /*@
      loop invariant 0 <= j <= MLKEM_K;
      loop invariant \forall integer c; 0 <= c < MLKEM_N ==>
        -1664 <= acc[c] <= 1664;
      loop assigns j, a_ji[0 .. MLKEM_N - 1], acc[0 .. MLKEM_N - 1];
      loop variant MLKEM_K - j;
    */
    for (j = 0U; j < MLKEM_K; j++) {
      /* Transpose: A_hat^T[i][j] = A_hat[j][i] = SampleNTT(rho || i || j) */
      if (mlkem_sample_ntt(ek_pke + MLKEM_DK_PKE_BYTES, (uint8_t)i, (uint8_t)j, a_ji) != 0) {
        pke_zero_u8(prf_buf, MLKEM_PRF_ETA2_BYTES);
        pke_zero_i16(y_hat, 1024U);
        pke_zero_i16(a_ji, MLKEM_N);
        pke_zero_i16(acc, MLKEM_N);
        pke_zero_i16(e1_i, MLKEM_N);
        pke_zero_i16(u_i, MLKEM_N);
        return -1;
      }
      mlkem_poly_basemul_acc(acc, a_ji, y_hat + (j * MLKEM_N));
    }

    mlkem_invntt(acc);
    mlkem_prf_eta2(r, (uint8_t)(MLKEM_K + i), prf_buf);
    mlkem_sample_poly_cbd2(prf_buf, e1_i);
    mlkem_poly_add(u_i, acc, e1_i);
    mlkem_poly_canonicalize(u_i);
    mlkem_poly_compress_u(u_i, ct + (i * MLKEM_POLY_U_BYTES));
  }

  /* Step 3: Compute v = InvNTT(sum_j t_hat[j] o y_hat[j]) + e2 + Decompress_1(m) */
  pke_zero_i16(acc, MLKEM_N);

  /*@
    loop invariant 0 <= j <= MLKEM_K;
    loop invariant \forall integer c; 0 <= c < MLKEM_N ==>
      -1664 <= acc[c] <= 1664;
    loop invariant \forall integer idx; 0 <= idx < 1024 ==>
      -1664 <= y_hat[idx] <= 1664;
    loop assigns j, t_j[0 .. MLKEM_N - 1], acc[0 .. MLKEM_N - 1];
    loop variant MLKEM_K - j;
  */
  for (j = 0U; j < MLKEM_K; j++) {
    mlkem_byte_decode_12(ek_pke + (j * MLKEM_POLY_BYTES), t_j);
    mlkem_poly_reduce(t_j);
    mlkem_poly_basemul_acc(acc, t_j, y_hat + (j * MLKEM_N));
  }

  mlkem_invntt(acc);
  mlkem_prf_eta2(r, (uint8_t)(2U * MLKEM_K), prf_buf);
  mlkem_sample_poly_cbd2(prf_buf, e2);
  mlkem_poly_frommsg(m, mu);
  mlkem_poly_add(v_tmp, acc, e2);
  mlkem_poly_add(v_poly, v_tmp, mu);
  mlkem_poly_canonicalize(v_poly);
  mlkem_poly_compress_v(v_poly, ct + (MLKEM_K * MLKEM_POLY_U_BYTES));

  pke_zero_u8(prf_buf, MLKEM_PRF_ETA2_BYTES);
  pke_zero_i16(y_hat, 1024U);
  pke_zero_i16(a_ji, MLKEM_N);
  pke_zero_i16(acc, MLKEM_N);
  pke_zero_i16(e1_i, MLKEM_N);
  pke_zero_i16(u_i, MLKEM_N);
  pke_zero_i16(t_j, MLKEM_N);
  pke_zero_i16(e2, MLKEM_N);
  pke_zero_i16(mu, MLKEM_N);
  pke_zero_i16(v_tmp, MLKEM_N);
  pke_zero_i16(v_poly, MLKEM_N);
  return 0;
}

void mlkem1024_kpke_decrypt(const uint8_t dk_pke[1536],
                            const uint8_t ct[1568],
                            uint8_t m_out[32]) {
  int16_t u_j[MLKEM_N] = { 0 };
  int16_t s_j[MLKEM_N] = { 0 };
  int16_t acc[MLKEM_N] = { 0 };
  int16_t v_poly[MLKEM_N] = { 0 };
  int16_t w_poly[MLKEM_N] = { 0 };
  uint32_t j;

  pke_zero_i16(acc, MLKEM_N);

  /*@
    loop invariant 0 <= j <= MLKEM_K;
    loop invariant \forall integer c; 0 <= c < MLKEM_N ==>
      -1664 <= acc[c] <= 1664;
    loop assigns j, u_j[0 .. MLKEM_N - 1], s_j[0 .. MLKEM_N - 1], acc[0 .. MLKEM_N - 1];
    loop variant MLKEM_K - j;
  */
  for (j = 0U; j < MLKEM_K; j++) {
    mlkem_poly_decompress_u(ct + (j * MLKEM_POLY_U_BYTES), u_j);
    mlkem_ntt(u_j);
    mlkem_byte_decode_12(dk_pke + (j * MLKEM_POLY_BYTES), s_j);
    mlkem_poly_reduce(s_j);
    mlkem_poly_basemul_acc(acc, s_j, u_j);
  }

  mlkem_invntt(acc);
  mlkem_poly_decompress_v(ct + (MLKEM_K * MLKEM_POLY_U_BYTES), v_poly);
  mlkem_poly_sub(w_poly, v_poly, acc);
  mlkem_poly_canonicalize(w_poly);
  mlkem_poly_tomsg(w_poly, m_out);

  pke_zero_i16(u_j, MLKEM_N);
  pke_zero_i16(s_j, MLKEM_N);
  pke_zero_i16(acc, MLKEM_N);
  pke_zero_i16(v_poly, MLKEM_N);
  pke_zero_i16(w_poly, MLKEM_N);
}
