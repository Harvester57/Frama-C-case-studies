/*
 * mldsa87_keygen_spec.h -- Closed, zero-axiom ACSL specification and C99 API
 * for FIPS 204 ML-DSA-87 Layer 3 (k = 8, l = 7, pk = 2592 B, sk = 4896 B):
 *   - Branchless constant-time comparison (mldsa_ct_memeq)
 *   - DSE-proof secret buffer zeroization (mldsa_secure_zero, mldsa_secure_zero_i32)
 *   - KeyGen domain-separation seed prep (mldsa87_prepare_keygen_seed: xi || k || l)
 *   - Matrix/secret expansion (mldsa87_expand_a, mldsa87_expand_s)
 *   - Standard-domain NTT matrix-vector multiplication (mldsa87_mat_vec_mul)
 *   - Public/secret key encoding & strict decoding (pack/unpack pk, sk)
 *   - Algorithm 6 (mldsa87_keygen_internal)
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero axioms, zero nested C comments inside ACSL.
 */
#ifndef MLDSA87_KEYGEN_SPEC_H
#define MLDSA87_KEYGEN_SPEC_H

#include "mldsa87_types.h"
#include "mldsa87_ntt_spec.h"
#include "mldsa87_codec_spec.h"

/*@
  // Closed 7-column NTT inner product for row i, coefficient k
  logic integer MldsaRowDot7{L}(int32_t (*a_hat)[7][256],
                                int32_t (*v_hat)[256],
                                integer i, integer k) =
    (integer)a_hat[i][0][k] * (integer)v_hat[0][k] +
    (integer)a_hat[i][1][k] * (integer)v_hat[1][k] +
    (integer)a_hat[i][2][k] * (integer)v_hat[2][k] +
    (integer)a_hat[i][3][k] * (integer)v_hat[3][k] +
    (integer)a_hat[i][4][k] * (integer)v_hat[4][k] +
    (integer)a_hat[i][5][k] * (integer)v_hat[5][k] +
    (integer)a_hat[i][6][k] * (integer)v_hat[6][k];
*/

/*@
  requires len <= MLDSA_SK_BYTES;
  requires len > 0 ==> \valid_read(a + (0 .. len - 1));
  requires len > 0 ==> \valid_read(b + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures (\result == 1 <==> (\forall integer i; 0 <= i < len ==> a[i] == b[i]))
       && (\result == 0 || \result == 1);
*/
uint8_t mldsa_ct_memeq(const uint8_t *a, const uint8_t *b, uint32_t len);

/*@
  requires len <= MLDSA_SK_BYTES;
  requires len > 0 ==> \valid(buf + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> buf[i] == 0;
*/
void mldsa_secure_zero(uint8_t *buf, uint32_t len);

/*@
  requires len <= MLDSA_K * MLDSA_L * MLDSA_N;
  requires len > 0 ==> \valid(buf + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> buf[i] == 0;
*/
void mldsa_secure_zero_i32(int32_t *buf, uint32_t len);

/*@
  requires \valid(out + (0 .. MLDSA_SEED_BYTES + 1));
  requires \valid_read(xi + (0 .. MLDSA_SEED_BYTES - 1));
  requires \separated(out + (0 .. MLDSA_SEED_BYTES + 1),
                      xi + (0 .. MLDSA_SEED_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. MLDSA_SEED_BYTES + 1];
  ensures \forall integer i; 0 <= i < MLDSA_SEED_BYTES ==> out[i] == xi[i];
  ensures out[32] == MLDSA_K && out[33] == MLDSA_L;
*/
void mldsa87_prepare_keygen_seed(uint8_t out[34], const uint8_t xi[32]);

/*@
  requires a_hat == \null || \valid(a_hat + (0 .. MLDSA_K - 1));
  requires rho == \null || \valid_read(rho + (0 .. MLDSA_SEED_BYTES - 1));
  requires (a_hat != \null && rho != \null) ==>
    \separated(a_hat + (0 .. MLDSA_K - 1),
               rho + (0 .. MLDSA_SEED_BYTES - 1));
  terminates \true;
  exits \false;
  assigns a_hat[0 .. (a_hat != \null ? MLDSA_K - 1 : -1)][0 .. MLDSA_L - 1][0 .. MLDSA_N - 1];
  ensures \result == 0 || \result == -1;
  ensures (a_hat == \null || rho == \null) ==> \result == -1;
  ensures \result == 0 ==>
    (\forall integer i, j, k;
      0 <= i < MLDSA_K && 0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==>
        0 <= a_hat[i][j][k] < MLDSA_Q);
*/
int mldsa87_expand_a(int32_t a_hat[8][7][256], const uint8_t rho[32]);

/*@
  requires s1 == \null || \valid(s1 + (0 .. MLDSA_L - 1));
  requires s2 == \null || \valid(s2 + (0 .. MLDSA_K - 1));
  requires rho_prime == \null || \valid_read(rho_prime + (0 .. MLDSA_CRH_BYTES - 1));
  requires (s1 != \null && s2 != \null) ==>
    \separated(s1 + (0 .. MLDSA_L - 1), s2 + (0 .. MLDSA_K - 1));
  requires (s1 != \null && rho_prime != \null) ==>
    \separated(s1 + (0 .. MLDSA_L - 1),
               rho_prime + (0 .. MLDSA_CRH_BYTES - 1));
  requires (s2 != \null && rho_prime != \null) ==>
    \separated(s2 + (0 .. MLDSA_K - 1),
               rho_prime + (0 .. MLDSA_CRH_BYTES - 1));
  terminates \true;
  exits \false;
  assigns s1[0 .. (s1 != \null ? MLDSA_L - 1 : -1)][0 .. MLDSA_N - 1],
          s2[0 .. (s2 != \null ? MLDSA_K - 1 : -1)][0 .. MLDSA_N - 1];
  ensures \result == 0 || \result == -1;
  ensures (s1 == \null || s2 == \null || rho_prime == \null) ==> \result == -1;
  ensures \result == 0 ==>
    (\forall integer j, k; 0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==>
      -2 <= s1[j][k] <= 2);
  ensures \result == 0 ==>
    (\forall integer i, k; 0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==>
      -2 <= s2[i][k] <= 2);
*/
int mldsa87_expand_s(int32_t s1[7][256],
                     int32_t s2[8][256],
                     const uint8_t rho_prime[64]);

/*@
  requires \valid(out_hat + (0 .. MLDSA_K - 1));
  requires \valid_read(a_hat + (0 .. MLDSA_K - 1));
  requires \valid_read(v_hat + (0 .. MLDSA_L - 1));
  requires \separated(out_hat + (0 .. MLDSA_K - 1),
                      a_hat + (0 .. MLDSA_K - 1));
  requires \separated(out_hat + (0 .. MLDSA_K - 1),
                      v_hat + (0 .. MLDSA_L - 1));
  requires \forall integer i, j, k;
    0 <= i < MLDSA_K && 0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==>
      -8380416 <= a_hat[i][j][k] <= 8380416;
  requires \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==>
      -8380416 <= v_hat[j][k] <= 8380416;
  terminates \true;
  exits \false;
  assigns out_hat[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
  ensures \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==>
      -6291200 <= out_hat[i][k] <= 6291199 &&
      ((integer)out_hat[i][k] - MldsaRowDot7(a_hat, v_hat, i, k)) % 8380417 == 0;
*/
void mldsa87_mat_vec_mul(int32_t out_hat[8][256],
                         const int32_t a_hat[8][7][256],
                         const int32_t v_hat[7][256]);

/*@
  requires \valid(pk + (0 .. MLDSA_PK_BYTES - 1));
  requires \valid_read(rho + (0 .. MLDSA_SEED_BYTES - 1));
  requires \valid_read(t1 + (0 .. MLDSA_K - 1));
  requires \separated(pk + (0 .. MLDSA_PK_BYTES - 1),
                      rho + (0 .. MLDSA_SEED_BYTES - 1));
  requires \separated(pk + (0 .. MLDSA_PK_BYTES - 1),
                      t1 + (0 .. MLDSA_K - 1));
  requires \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> 0 <= t1[i][k] < 1024;
  terminates \true;
  exits \false;
  assigns pk[0 .. MLDSA_PK_BYTES - 1];
  ensures \forall integer k; 0 <= k < MLDSA_SEED_BYTES ==> pk[k] == rho[k];
*/
void mldsa87_pack_pk(uint8_t pk[2592],
                     const uint8_t rho[32],
                     const int32_t t1[8][256]);

/*@
  requires \valid(rho + (0 .. MLDSA_SEED_BYTES - 1));
  requires \valid(t1 + (0 .. MLDSA_K - 1));
  requires \valid_read(pk + (0 .. MLDSA_PK_BYTES - 1));
  requires \separated(rho + (0 .. MLDSA_SEED_BYTES - 1),
                      t1 + (0 .. MLDSA_K - 1));
  requires \separated(rho + (0 .. MLDSA_SEED_BYTES - 1),
                      pk + (0 .. MLDSA_PK_BYTES - 1));
  requires \separated(t1 + (0 .. MLDSA_K - 1),
                      pk + (0 .. MLDSA_PK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns rho[0 .. MLDSA_SEED_BYTES - 1],
          t1[0 .. MLDSA_K - 1][0 .. MLDSA_N - 1];
  ensures \forall integer k; 0 <= k < MLDSA_SEED_BYTES ==> rho[k] == pk[k];
  ensures \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> 0 <= t1[i][k] < 1024;
*/
void mldsa87_unpack_pk(uint8_t rho[32],
                       int32_t t1[8][256],
                       const uint8_t pk[2592]);

/*@
  requires \valid(sk + (0 .. MLDSA_SK_BYTES - 1));
  requires \valid_read(rho + (0 .. MLDSA_SEED_BYTES - 1));
  requires \valid_read(k_key + (0 .. MLDSA_SEED_BYTES - 1));
  requires \valid_read(tr + (0 .. MLDSA_TR_BYTES - 1));
  requires \valid_read(s1 + (0 .. MLDSA_L - 1));
  requires \valid_read(s2 + (0 .. MLDSA_K - 1));
  requires \valid_read(t0 + (0 .. MLDSA_K - 1));
  requires \separated(sk + (0 .. MLDSA_SK_BYTES - 1),
                      rho + (0 .. MLDSA_SEED_BYTES - 1));
  requires \separated(sk + (0 .. MLDSA_SK_BYTES - 1),
                      k_key + (0 .. MLDSA_SEED_BYTES - 1));
  requires \separated(sk + (0 .. MLDSA_SK_BYTES - 1),
                      tr + (0 .. MLDSA_TR_BYTES - 1));
  requires \separated(sk + (0 .. MLDSA_SK_BYTES - 1),
                      s1 + (0 .. MLDSA_L - 1));
  requires \separated(sk + (0 .. MLDSA_SK_BYTES - 1),
                      s2 + (0 .. MLDSA_K - 1));
  requires \separated(sk + (0 .. MLDSA_SK_BYTES - 1),
                      t0 + (0 .. MLDSA_K - 1));
  requires \forall integer j, k;
    0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> -2 <= s1[j][k] <= 2;
  requires \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> -2 <= s2[i][k] <= 2;
  requires \forall integer i, k;
    0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> -4095 <= t0[i][k] <= 4096;
  terminates \true;
  exits \false;
  assigns sk[0 .. MLDSA_SK_BYTES - 1];
  ensures \forall integer k; 0 <= k < MLDSA_SEED_BYTES ==>
    sk[k] == rho[k] && sk[MLDSA_SEED_BYTES + k] == k_key[k];
  ensures \forall integer k; 0 <= k < MLDSA_TR_BYTES ==>
    sk[64 + k] == tr[k];
*/
void mldsa87_pack_sk(uint8_t sk[4896],
                     const uint8_t rho[32],
                     const uint8_t k_key[32],
                     const uint8_t tr[64],
                     const int32_t s1[7][256],
                     const int32_t s2[8][256],
                     const int32_t t0[8][256]);

/*@
  requires rho == \null || \valid(rho + (0 .. MLDSA_SEED_BYTES - 1));
  requires k_key == \null || \valid(k_key + (0 .. MLDSA_SEED_BYTES - 1));
  requires tr == \null || \valid(tr + (0 .. MLDSA_TR_BYTES - 1));
  requires s1 == \null || \valid(s1 + (0 .. MLDSA_L - 1));
  requires s2 == \null || \valid(s2 + (0 .. MLDSA_K - 1));
  requires t0 == \null || \valid(t0 + (0 .. MLDSA_K - 1));
  requires sk == \null || \valid_read(sk + (0 .. MLDSA_SK_BYTES - 1));
  requires (rho != \null && k_key != \null && tr != \null &&
            s1 != \null && s2 != \null && t0 != \null && sk != \null) ==>
    \separated(rho + (0 .. MLDSA_SEED_BYTES - 1),
               k_key + (0 .. MLDSA_SEED_BYTES - 1),
               tr + (0 .. MLDSA_TR_BYTES - 1),
               s1 + (0 .. MLDSA_L - 1),
               s2 + (0 .. MLDSA_K - 1),
               t0 + (0 .. MLDSA_K - 1),
               sk + (0 .. MLDSA_SK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns rho[0 .. (rho != \null ? MLDSA_SEED_BYTES - 1 : -1)],
          k_key[0 .. (k_key != \null ? MLDSA_SEED_BYTES - 1 : -1)],
          tr[0 .. (tr != \null ? MLDSA_TR_BYTES - 1 : -1)],
          s1[0 .. (s1 != \null ? MLDSA_L - 1 : -1)][0 .. MLDSA_N - 1],
          s2[0 .. (s2 != \null ? MLDSA_K - 1 : -1)][0 .. MLDSA_N - 1],
          t0[0 .. (t0 != \null ? MLDSA_K - 1 : -1)][0 .. MLDSA_N - 1];
  ensures \result == 0 || \result == -1;
  ensures (rho == \null || k_key == \null || tr == \null ||
           s1 == \null || s2 == \null || t0 == \null || sk == \null) ==> \result == -1;
  ensures \result == 0 ==>
    ((\forall integer j, k; 0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==>
        MldsaDecodeEta2Raw(sk + (128 + j * MLDSA_POLYETA_PACKEDBYTES), k) <= 4) &&
     (\forall integer i, k; 0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==>
        MldsaDecodeEta2Raw(sk + (128 + MLDSA_L * MLDSA_POLYETA_PACKEDBYTES + i * MLDSA_POLYETA_PACKEDBYTES), k) <= 4));
  ensures (rho != \null && k_key != \null && tr != \null &&
           s1 != \null && s2 != \null && t0 != \null && sk != \null &&
           (\forall integer j, k; 0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==>
              MldsaDecodeEta2Raw(sk + (128 + j * MLDSA_POLYETA_PACKEDBYTES), k) <= 4) &&
           (\forall integer i, k; 0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==>
              MldsaDecodeEta2Raw(sk + (128 + MLDSA_L * MLDSA_POLYETA_PACKEDBYTES + i * MLDSA_POLYETA_PACKEDBYTES), k) <= 4)) ==>
    \result == 0;
  ensures \result == 0 ==>
    (\forall integer k; 0 <= k < MLDSA_SEED_BYTES ==>
      rho[k] == sk[k] && k_key[k] == sk[MLDSA_SEED_BYTES + k]);
  ensures \result == 0 ==>
    (\forall integer k; 0 <= k < MLDSA_TR_BYTES ==> tr[k] == sk[64 + k]);
  ensures \result == 0 ==>
    (\forall integer j, k; 0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==>
      -2 <= s1[j][k] <= 2 &&
      s1[j][k] == 2 - MldsaDecodeEta2Raw(sk + (128 + j * MLDSA_POLYETA_PACKEDBYTES), k));
  ensures \result == 0 ==>
    (\forall integer i, k; 0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==>
      -2 <= s2[i][k] <= 2 &&
      s2[i][k] == 2 - MldsaDecodeEta2Raw(sk + (128 + MLDSA_L * MLDSA_POLYETA_PACKEDBYTES + i * MLDSA_POLYETA_PACKEDBYTES), k));
  ensures \result == 0 ==>
    (\forall integer i, k; 0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==>
      -4095 <= t0[i][k] <= 4096);
  ensures (rho != \null && k_key != \null && tr != \null &&
           s1 != \null && s2 != \null && t0 != \null && sk != \null &&
           \result == -1) ==>
    ((\forall integer k; 0 <= k < MLDSA_SEED_BYTES ==> rho[k] == 0 && k_key[k] == 0) &&
     (\forall integer k; 0 <= k < MLDSA_TR_BYTES ==> tr[k] == 0) &&
     (\forall integer j, k; 0 <= j < MLDSA_L && 0 <= k < MLDSA_N ==> s1[j][k] == 0) &&
     (\forall integer i, k; 0 <= i < MLDSA_K && 0 <= k < MLDSA_N ==> s2[i][k] == 0 && t0[i][k] == 0));
*/
int mldsa87_unpack_sk(uint8_t rho[32],
                      uint8_t k_key[32],
                      uint8_t tr[64],
                      int32_t s1[7][256],
                      int32_t s2[8][256],
                      int32_t t0[8][256],
                      const uint8_t sk[4896]);

/*
 * FIPS 204 Section 6 WARNING (ACVP / Internal API):
 * mldsa87_keygen_internal is the deterministic internal key-generation algorithm
 * (FIPS 204 Algorithm 6) exposed for ACVP testing and callers that manage their
 * own NIST SP 800-90A/B/C RBG. Production callers MUST supply a fresh,
 * high-entropy 32-byte seed xi from an approved random bit generator and MUST
 * NOT reuse xi across key pairs.
 */
/*@
  requires pk == \null || \valid(pk + (0 .. MLDSA_PK_BYTES - 1));
  requires sk == \null || \valid(sk + (0 .. MLDSA_SK_BYTES - 1));
  requires xi == \null || \valid_read(xi + (0 .. MLDSA_SEED_BYTES - 1));
  requires (pk != \null && sk != \null) ==>
    \separated(pk + (0 .. MLDSA_PK_BYTES - 1),
               sk + (0 .. MLDSA_SK_BYTES - 1));
  requires (pk != \null && xi != \null) ==>
    \separated(pk + (0 .. MLDSA_PK_BYTES - 1),
               xi + (0 .. MLDSA_SEED_BYTES - 1));
  requires (sk != \null && xi != \null) ==>
    \separated(sk + (0 .. MLDSA_SK_BYTES - 1),
               xi + (0 .. MLDSA_SEED_BYTES - 1));
  terminates \true;
  exits \false;
  assigns pk[0 .. (pk != \null ? MLDSA_PK_BYTES - 1 : -1)],
          sk[0 .. (sk != \null ? MLDSA_SK_BYTES - 1 : -1)];
  ensures \result == 0 || \result == -1;
  ensures (pk == \null || sk == \null || xi == \null) ==> \result == -1;
*/
int mldsa87_keygen_internal(uint8_t pk[2592],
                            uint8_t sk[4896],
                            const uint8_t xi[32]);

#endif /* MLDSA87_KEYGEN_SPEC_H */
