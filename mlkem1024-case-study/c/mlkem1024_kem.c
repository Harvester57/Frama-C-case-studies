/*
 * mlkem1024_kem.c -- Pure ISO C99 FIPS 203 Section 6 & 7 ML-KEM-1024
 * (k = 4, ek = 1568 B, dk = 3168 B, ct = 1568 B, ss = 32 B).
 *
 * Implements:
 *   - Branchless mlkem_ct_memeq, mlkem_ct_cmov, and mlkem_secure_zero
 *   - Section 7.2 / 7.3 key validation (mlkem1024_check_ek, mlkem1024_check_dk)
 *   - Algorithm 16 (mlkem1024_keygen_internal)
 *   - Algorithm 17 (mlkem1024_encaps_internal)
 *   - Algorithm 18 (mlkem1024_decaps_internal) with branchless FO implicit rejection
 */
#include "mlkem1024_kem_spec.h"

uint8_t mlkem_ct_memeq(const uint8_t *a, const uint8_t *b, uint32_t len) {
  uint32_t diff = 0U;
  uint32_t i;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant diff <= 255U;
    loop invariant (diff == 0U) <==> (\forall integer k; 0 <= k < i ==> a[k] == b[k]);
    loop assigns i, diff;
    loop variant len - i;
  */
  for (i = 0U; i < len; i++) {
    uint32_t prev_diff = diff;
    uint32_t x = (uint32_t)(a[i] ^ b[i]);
    /*@ assert (x == 0U) <==> (a[i] == b[i]); */
    /*@ assert 0U <= x <= 255U; */
    diff = prev_diff | x;
    /*@ assert 0U <= diff <= 255U; */
    /*@ assert (diff == 0U) <==> (prev_diff == 0U && x == 0U); */
  }

  /* Branchless zero test over diff in [0, 255]:
   * diff == 0 => (0U - 1U) == 0xFFFFFFFFU => >> 31U == 1U
   * 1..255    => (diff - 1U) in [0, 254]  => >> 31U == 0U
   */
  /*@ assert diff == 0U ==> ((uint32_t)(diff - 1U) >> 31U) == 1U; */
  /*@ assert 1U <= diff <= 255U ==> ((uint32_t)(diff - 1U) >> 31U) == 0U; */
  return (uint8_t)((diff - 1U) >> 31U);
}

void mlkem_ct_cmov(uint8_t *out,
                   const uint8_t *when_one,
                   const uint8_t *when_zero,
                   uint32_t len,
                   uint8_t cond) {
  uint8_t mask = (uint8_t)(0U - (uint32_t)cond);
  uint8_t nmask = (uint8_t)(0xFFU ^ (uint32_t)mask);
  uint32_t i;

  /*@ assert cond == 1 ==> mask == 0xFFU && nmask == 0x00U; */
  /*@ assert cond == 0 ==> mask == 0x00U && nmask == 0xFFU; */

  /*@
    loop invariant 0 <= i <= len;
    loop invariant \forall integer k; 0 <= k < i ==>
      out[k] == (cond == 1 ? when_one[k] : when_zero[k]);
    loop assigns i, out[0 .. (len > 0 ? (integer)len - 1 : -1)];
    loop variant len - i;
  */
  for (i = 0U; i < len; i++) {
    uint8_t a = when_one[i];
    uint8_t b = when_zero[i];
    uint8_t sel = (uint8_t)((a & mask) | (b & nmask));
    /*@ assert cond == 1 ==> (uint8_t)(a & 0xFFU) == a && (uint8_t)(b & 0x00U) == 0U; */
    /*@ assert cond == 0 ==> (uint8_t)(a & 0x00U) == 0U && (uint8_t)(b & 0xFFU) == b; */
    out[i] = sel;
  }
}

void mlkem_secure_zero(uint8_t *buf, uint32_t len) {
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

int mlkem1024_check_ek(const uint8_t ek[1568]) {
  int16_t poly[MLKEM_N] = { 0 };
  uint32_t i;
  int ok = 0;

  /*@
    loop invariant 0 <= i <= MLKEM_K;
    loop invariant ok == 0 || ok == -1;
    loop assigns i, ok, poly[0 .. MLKEM_N - 1];
    loop variant MLKEM_K - i;
  */
  for (i = 0U; i < MLKEM_K; i++) {
    if (mlkem_byte_decode_12_strict(ek + (i * MLKEM_POLY_BYTES), poly) != 0) {
      ok = -1;
    }
  }
  return ok;
}

int mlkem1024_check_dk(const uint8_t dk[3168]) {
  uint8_t h_computed[SHA3_256_DIGEST_LEN] = { 0U };
  uint8_t eq;

  if (mlkem1024_check_ek(dk + MLKEM_DK_PKE_BYTES) != 0) {
    return -1;
  }
  sha3_256(dk + MLKEM_DK_PKE_BYTES, MLKEM_EK_BYTES, h_computed);
  eq = mlkem_ct_memeq(h_computed,
                      dk + (MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES),
                      SHA3_256_DIGEST_LEN);
  mlkem_secure_zero(h_computed, SHA3_256_DIGEST_LEN);
  if (eq != 1U) {
    return -1;
  }
  return 0;
}

int mlkem1024_keygen_internal(const uint8_t d[32],
                              const uint8_t z[32],
                              uint8_t ek[1568],
                              uint8_t dk[3168]) {
  uint32_t i;

  /* dk[0 .. 1535] = dk_pke, ek[0 .. 1567] = ek_pke */
  if (mlkem1024_kpke_keygen(d, ek, dk) != 0) {
    mlkem_secure_zero(dk, MLKEM_DK_BYTES);
    return -1;
  }

  /* dk[1536 .. 3103] = ek */
  /*@
    loop invariant 0 <= i <= MLKEM_EK_BYTES;
    loop assigns i, dk[MLKEM_DK_PKE_BYTES .. MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES - 1];
    loop variant MLKEM_EK_BYTES - i;
  */
  for (i = 0U; i < MLKEM_EK_BYTES; i++) {
    dk[MLKEM_DK_PKE_BYTES + i] = ek[i];
  }

  /* dk[3104 .. 3135] = H(ek) = SHA3-256(ek) */
  sha3_256(ek, MLKEM_EK_BYTES, dk + (MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES));

  /* dk[3136 .. 3167] = z */
  /*@
    loop invariant 0 <= i <= MLKEM_SEED_BYTES;
    loop assigns i, dk[MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES + SHA3_256_DIGEST_LEN .. MLKEM_DK_BYTES - 1];
    loop variant MLKEM_SEED_BYTES - i;
  */
  for (i = 0U; i < MLKEM_SEED_BYTES; i++) {
    dk[MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES + SHA3_256_DIGEST_LEN + i] = z[i];
  }

  return 0;
}

int mlkem1024_encaps_internal(const uint8_t ek[1568],
                              const uint8_t m[32],
                              uint8_t ct[1568],
                              uint8_t ss[32]) {
  uint8_t g_in[64] = { 0U };
  uint8_t g_out[64] = { 0U };
  uint32_t i;
  int rc;

  if (mlkem1024_check_ek(ek) != 0) {
    return -1;
  }

  /*@
    loop invariant 0 <= i <= MLKEM_SEED_BYTES;
    loop assigns i, g_in[0 .. MLKEM_SEED_BYTES - 1];
    loop variant MLKEM_SEED_BYTES - i;
  */
  for (i = 0U; i < MLKEM_SEED_BYTES; i++) {
    g_in[i] = m[i];
  }
  sha3_256(ek, MLKEM_EK_BYTES, g_in + MLKEM_SEED_BYTES);

  /* (K, r) = G(m || H(ek)) */
  sha3_512(g_in, 64U, g_out);

  rc = mlkem1024_kpke_encrypt(ek, m, g_out + MLKEM_SS_BYTES, ct);
  if (rc == 0) {
    /*@
      loop invariant 0 <= i <= MLKEM_SS_BYTES;
      loop assigns i, ss[0 .. MLKEM_SS_BYTES - 1];
      loop variant MLKEM_SS_BYTES - i;
    */
    for (i = 0U; i < MLKEM_SS_BYTES; i++) {
      ss[i] = g_out[i];
    }
  }

  mlkem_secure_zero(g_in, 64U);
  mlkem_secure_zero(g_out, 64U);
  return rc;
}

int mlkem1024_decaps_internal(const uint8_t dk[3168],
                              const uint8_t ct[1568],
                              uint8_t ss[32]) {
  uint8_t m_prime[MLKEM_SEED_BYTES] = { 0U };
  uint8_t g_in[64] = { 0U };
  uint8_t g_out[64] = { 0U };
  uint8_t j_in[1600] = { 0U };
  uint8_t k_bar[MLKEM_SS_BYTES] = { 0U };
  uint8_t ct_prime[MLKEM_CT_BYTES] = { 0U };
  uint32_t i;
  uint8_t eq;
  int rc;

  if (mlkem1024_check_dk(dk) != 0) {
    return -1;
  }

  /* Step 1: m' = K-PKE.Decrypt(dk_pke, ct) */
  mlkem1024_kpke_decrypt(dk, ct, m_prime);

  /* Step 2: (K', r') = G(m' || h) */
  /*@
    loop invariant 0 <= i <= MLKEM_SEED_BYTES;
    loop assigns i, g_in[0 .. 63];
    loop variant MLKEM_SEED_BYTES - i;
  */
  for (i = 0U; i < MLKEM_SEED_BYTES; i++) {
    g_in[i] = m_prime[i];
    g_in[MLKEM_SEED_BYTES + i] = dk[MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES + i];
  }
  sha3_512(g_in, 64U, g_out);

  /* Step 3: K_bar = J(z || ct) = SHAKE256(z || ct, 32) */
  /*@
    loop invariant 0 <= i <= MLKEM_SEED_BYTES;
    loop assigns i, j_in[0 .. MLKEM_SEED_BYTES - 1];
    loop variant MLKEM_SEED_BYTES - i;
  */
  for (i = 0U; i < MLKEM_SEED_BYTES; i++) {
    j_in[i] = dk[MLKEM_DK_PKE_BYTES + MLKEM_EK_BYTES + SHA3_256_DIGEST_LEN + i];
  }
  /*@
    loop invariant 0 <= i <= MLKEM_CT_BYTES;
    loop assigns i, j_in[MLKEM_SEED_BYTES .. 1599];
    loop variant MLKEM_CT_BYTES - i;
  */
  for (i = 0U; i < MLKEM_CT_BYTES; i++) {
    j_in[MLKEM_SEED_BYTES + i] = ct[i];
  }
  shake256(j_in, 1600U, k_bar, MLKEM_SS_BYTES);

  /* Step 4: Re-encrypt ct' = K-PKE.Encrypt(ek, m', r') and branchless FO select */
  rc = mlkem1024_kpke_encrypt(dk + MLKEM_DK_PKE_BYTES, m_prime, g_out + MLKEM_SS_BYTES, ct_prime);
  if (rc == 0) {
    eq = mlkem_ct_memeq(ct, ct_prime, MLKEM_CT_BYTES);
    mlkem_ct_cmov(ss, g_out, k_bar, MLKEM_SS_BYTES, eq);
  }

  /* Step 5: Zeroize all temporary secret buffers */
  mlkem_secure_zero(m_prime, MLKEM_SEED_BYTES);
  mlkem_secure_zero(g_in, 64U);
  mlkem_secure_zero(g_out, 64U);
  mlkem_secure_zero(j_in, 1600U);
  mlkem_secure_zero(k_bar, MLKEM_SS_BYTES);
  mlkem_secure_zero(ct_prime, MLKEM_CT_BYTES);
  return rc;
}
