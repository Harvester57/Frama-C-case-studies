/*
 * mldsa87_sign_spec.h -- Closed, zero-axiom ACSL specification and C99 API
 * for FIPS 204 ML-DSA-87 Layer 4 (signing & verification, sig = 4627 B):
 *   - Pure domain-separation prefix (mldsa87_prepare_pure_prefix: {0x00, ctx_len})
 *   - Streaming message representative mu = H(tr || M', 64) (mldsa87_compute_mu)
 *   - Exact z infinity-norm bound check (mldsa87_check_z_bound: ||z||_inf < gamma1 - beta)
 *   - Algorithms 7 & 2 (mldsa87_sign_internal_mu, mldsa87_sign_internal, mldsa87_sign)
 *   - Algorithms 8 & 3 (mldsa87_verify_internal_mu, mldsa87_verify_internal, mldsa87_verify)
 *
 * Public message/context lengths use size_t and are bounds-checked against
 * MLDSA_MAX_MSG_LEN (65536) and MLDSA_MAX_CTX_LEN (255) before narrowing.
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero axioms, zero nested C comments inside ACSL.
 */
#ifndef MLDSA87_SIGN_SPEC_H
#define MLDSA87_SIGN_SPEC_H

#include "mldsa87_keygen_spec.h"

/*@
  requires \valid(prefix + (0 .. 1));
  terminates \true;
  exits \false;
  assigns prefix[0 .. 1];
  ensures prefix[0] == 0 && prefix[1] == ctx_len;
*/
void mldsa87_prepare_pure_prefix(uint8_t prefix[2], uint8_t ctx_len);

/*@
  requires mu == \null || \valid(mu + (0 .. MLDSA_CRH_BYTES - 1));
  requires tr == \null || \valid_read(tr + (0 .. MLDSA_TR_BYTES - 1));
  requires (msg_len > 0 && msg_len <= MLDSA_MAX_MSG_LEN && msg != \null) ==>
    \valid_read(msg + (0 .. msg_len - 1));
  requires (is_internal == 0 && ctx_len > 0 && ctx_len <= MLDSA_MAX_CTX_LEN && ctx != \null) ==>
    \valid_read(ctx + (0 .. ctx_len - 1));
  terminates \true;
  exits \false;
  assigns mu[0 .. (mu != \null ? MLDSA_CRH_BYTES - 1 : -1)];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 <==>
    (mu != \null && tr != \null &&
     msg_len <= MLDSA_MAX_MSG_LEN &&
     (msg_len == 0 || msg != \null) &&
     (is_internal != 0 || (ctx_len <= MLDSA_MAX_CTX_LEN && (ctx_len == 0 || ctx != \null))));
  ensures (is_internal == 0 && ctx_len > MLDSA_MAX_CTX_LEN) ==> \result == -1;
  ensures (msg_len > MLDSA_MAX_MSG_LEN) ==> \result == -1;
*/
int mldsa87_compute_mu(uint8_t mu[64],
                       const uint8_t tr[64],
                       const uint8_t *msg,
                       size_t msg_len,
                       const uint8_t *ctx,
                       size_t ctx_len,
                       uint8_t is_internal);

/*@
  requires \valid_read(z + (0 .. MLDSA_L - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == 1;
  ensures \result == 0 <==>
    (\forall integer j, i; 0 <= j < MLDSA_L && 0 <= i < MLDSA_N ==>
      -(MLDSA_GAMMA1 - MLDSA_BETA) < z[j][i] < (MLDSA_GAMMA1 - MLDSA_BETA));
*/
int32_t mldsa87_check_z_bound(const int32_t z[7][256]);

/*
 * FIPS 204 Section 6 WARNING (ACVP / Internal / externalMu API):
 * mldsa87_sign_internal_mu and mldsa87_sign_internal expose FIPS 204 Algorithm 7
 * (externalMu and raw-M' signing) for ACVP testing and callers that pre-compute
 * mu = H(tr || M', 64) externally. Production applications should prefer
 * mldsa87_sign with fresh 32-byte randomness rnd from an approved RBG (or all-zero
 * rnd only when deterministic ML-DSA signing is explicitly required).
 */
/*@
  requires sig == \null || \valid(sig + (0 .. MLDSA_SIG_BYTES - 1));
  requires sk == \null || \valid_read(sk + (0 .. MLDSA_SK_BYTES - 1));
  requires mu == \null || \valid_read(mu + (0 .. MLDSA_CRH_BYTES - 1));
  requires rnd == \null || \valid_read(rnd + (0 .. MLDSA_RNDBYTES - 1));
  requires (sig != \null && sk != \null) ==>
    \separated(sig + (0 .. MLDSA_SIG_BYTES - 1),
               sk + (0 .. MLDSA_SK_BYTES - 1));
  requires (sig != \null && mu != \null) ==>
    \separated(sig + (0 .. MLDSA_SIG_BYTES - 1),
               mu + (0 .. MLDSA_CRH_BYTES - 1));
  requires (sig != \null && rnd != \null) ==>
    \separated(sig + (0 .. MLDSA_SIG_BYTES - 1),
               rnd + (0 .. MLDSA_RNDBYTES - 1));
  terminates \true;
  exits \false;
  assigns sig[0 .. (sig != \null ? MLDSA_SIG_BYTES - 1 : -1)];
  ensures \result == 0 || \result == -1;
  ensures (sig == \null || sk == \null || mu == \null || rnd == \null) ==> \result == -1;
  ensures (sig != \null && sk != \null && mu != \null && rnd != \null && \result == -1) ==>
    (\forall integer i; 0 <= i < MLDSA_SIG_BYTES ==> sig[i] == 0);
*/
int mldsa87_sign_internal_mu(uint8_t sig[4627],
                             const uint8_t sk[4896],
                             const uint8_t mu[64],
                             const uint8_t rnd[32]);

/*@
  requires sig == \null || \valid(sig + (0 .. MLDSA_SIG_BYTES - 1));
  requires sk == \null || \valid_read(sk + (0 .. MLDSA_SK_BYTES - 1));
  requires (msg_len > 0 && msg_len <= MLDSA_MAX_MSG_LEN && msg != \null) ==>
    \valid_read(msg + (0 .. msg_len - 1));
  requires rnd == \null || \valid_read(rnd + (0 .. MLDSA_RNDBYTES - 1));
  requires (sig != \null && sk != \null) ==>
    \separated(sig + (0 .. MLDSA_SIG_BYTES - 1),
               sk + (0 .. MLDSA_SK_BYTES - 1));
  requires (sig != \null && rnd != \null) ==>
    \separated(sig + (0 .. MLDSA_SIG_BYTES - 1),
               rnd + (0 .. MLDSA_RNDBYTES - 1));
  requires (sig != \null && msg_len > 0 && msg_len <= MLDSA_MAX_MSG_LEN && msg != \null) ==>
    \separated(sig + (0 .. MLDSA_SIG_BYTES - 1),
               msg + (0 .. msg_len - 1));
  terminates \true;
  exits \false;
  assigns sig[0 .. (sig != \null ? MLDSA_SIG_BYTES - 1 : -1)];
  ensures \result == 0 || \result == -1;
  ensures (sig == \null || sk == \null || rnd == \null ||
           msg_len > MLDSA_MAX_MSG_LEN || (msg_len > 0 && msg == \null)) ==> \result == -1;
*/
int mldsa87_sign_internal(uint8_t sig[4627],
                          const uint8_t sk[4896],
                          const uint8_t *msg,
                          size_t msg_len,
                          const uint8_t rnd[32]);

/*@
  requires sig == \null || \valid(sig + (0 .. MLDSA_SIG_BYTES - 1));
  requires sk == \null || \valid_read(sk + (0 .. MLDSA_SK_BYTES - 1));
  requires (msg_len > 0 && msg_len <= MLDSA_MAX_MSG_LEN && msg != \null) ==>
    \valid_read(msg + (0 .. msg_len - 1));
  requires (ctx_len > 0 && ctx_len <= MLDSA_MAX_CTX_LEN && ctx != \null) ==>
    \valid_read(ctx + (0 .. ctx_len - 1));
  requires rnd == \null || \valid_read(rnd + (0 .. MLDSA_RNDBYTES - 1));
  requires (sig != \null && sk != \null) ==>
    \separated(sig + (0 .. MLDSA_SIG_BYTES - 1),
               sk + (0 .. MLDSA_SK_BYTES - 1));
  requires (sig != \null && rnd != \null) ==>
    \separated(sig + (0 .. MLDSA_SIG_BYTES - 1),
               rnd + (0 .. MLDSA_RNDBYTES - 1));
  requires (sig != \null && msg_len > 0 && msg_len <= MLDSA_MAX_MSG_LEN && msg != \null) ==>
    \separated(sig + (0 .. MLDSA_SIG_BYTES - 1),
               msg + (0 .. msg_len - 1));
  requires (sig != \null && ctx_len > 0 && ctx_len <= MLDSA_MAX_CTX_LEN && ctx != \null) ==>
    \separated(sig + (0 .. MLDSA_SIG_BYTES - 1),
               ctx + (0 .. ctx_len - 1));
  terminates \true;
  exits \false;
  assigns sig[0 .. (sig != \null ? MLDSA_SIG_BYTES - 1 : -1)];
  ensures \result == 0 || \result == -1;
  ensures (sig == \null || sk == \null || rnd == \null ||
           ctx_len > MLDSA_MAX_CTX_LEN || msg_len > MLDSA_MAX_MSG_LEN ||
           (msg_len > 0 && msg == \null) || (ctx_len > 0 && ctx == \null)) ==>
    \result == -1;
*/
int mldsa87_sign(uint8_t sig[4627],
                 const uint8_t sk[4896],
                 const uint8_t *msg,
                 size_t msg_len,
                 const uint8_t *ctx,
                 size_t ctx_len,
                 const uint8_t rnd[32]);

/*
 * FIPS 204 Section 6 WARNING (ACVP / Internal / externalMu API):
 * mldsa87_verify_internal_mu and mldsa87_verify_internal expose FIPS 204
 * Algorithm 8 (externalMu and raw-M' verification) for ACVP testing and
 * external pre-hashing workflows. Production callers verifying pure FIPS 204
 * signatures should call mldsa87_verify.
 */
/*@
  requires pk == \null || \valid_read(pk + (0 .. MLDSA_PK_BYTES - 1));
  requires mu == \null || \valid_read(mu + (0 .. MLDSA_CRH_BYTES - 1));
  requires sig == \null || \valid_read(sig + (0 .. MLDSA_SIG_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == -1;
  ensures (pk == \null || mu == \null || sig == \null) ==> \result == -1;
  ensures (pk != \null && mu != \null && sig != \null &&
           !MldsaValidHintEncoding{Pre}(sig + MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES)) ==>
    \result == -1;
  ensures (pk != \null && mu != \null && sig != \null &&
           (\exists integer j, k; 0 <= j < MLDSA_L && 0 <= k < MLDSA_N &&
             (MldsaDecodeZ20Coeff{Pre}(sig + MLDSA_CTILDE_BYTES + j * MLDSA_POLYZ_PACKEDBYTES, k) <= -(MLDSA_GAMMA1 - MLDSA_BETA) ||
              MldsaDecodeZ20Coeff{Pre}(sig + MLDSA_CTILDE_BYTES + j * MLDSA_POLYZ_PACKEDBYTES, k) >= (MLDSA_GAMMA1 - MLDSA_BETA)))) ==>
    \result == -1;
*/
int mldsa87_verify_internal_mu(const uint8_t pk[2592],
                               const uint8_t mu[64],
                               const uint8_t sig[4627]);

/*@
  requires pk == \null || \valid_read(pk + (0 .. MLDSA_PK_BYTES - 1));
  requires (msg_len > 0 && msg_len <= MLDSA_MAX_MSG_LEN && msg != \null) ==>
    \valid_read(msg + (0 .. msg_len - 1));
  requires sig == \null || \valid_read(sig + (0 .. MLDSA_SIG_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == -1;
  ensures (pk == \null || sig == \null ||
           msg_len > MLDSA_MAX_MSG_LEN || (msg_len > 0 && msg == \null)) ==> \result == -1;
  ensures (pk != \null && sig != \null &&
           !MldsaValidHintEncoding{Pre}(sig + MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES)) ==>
    \result == -1;
  ensures (pk != \null && sig != \null &&
           (\exists integer j, k; 0 <= j < MLDSA_L && 0 <= k < MLDSA_N &&
             (MldsaDecodeZ20Coeff{Pre}(sig + MLDSA_CTILDE_BYTES + j * MLDSA_POLYZ_PACKEDBYTES, k) <= -(MLDSA_GAMMA1 - MLDSA_BETA) ||
              MldsaDecodeZ20Coeff{Pre}(sig + MLDSA_CTILDE_BYTES + j * MLDSA_POLYZ_PACKEDBYTES, k) >= (MLDSA_GAMMA1 - MLDSA_BETA)))) ==>
    \result == -1;
*/
int mldsa87_verify_internal(const uint8_t pk[2592],
                            const uint8_t *msg,
                            size_t msg_len,
                            const uint8_t sig[4627]);

/*@
  requires pk == \null || \valid_read(pk + (0 .. MLDSA_PK_BYTES - 1));
  requires (msg_len > 0 && msg_len <= MLDSA_MAX_MSG_LEN && msg != \null) ==>
    \valid_read(msg + (0 .. msg_len - 1));
  requires (ctx_len > 0 && ctx_len <= MLDSA_MAX_CTX_LEN && ctx != \null) ==>
    \valid_read(ctx + (0 .. ctx_len - 1));
  requires sig == \null || \valid_read(sig + (0 .. MLDSA_SIG_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == -1;
  ensures (pk == \null || sig == \null ||
           ctx_len > MLDSA_MAX_CTX_LEN || msg_len > MLDSA_MAX_MSG_LEN ||
           (msg_len > 0 && msg == \null) || (ctx_len > 0 && ctx == \null)) ==>
    \result == -1;
  ensures (pk != \null && sig != \null &&
           !MldsaValidHintEncoding{Pre}(sig + MLDSA_CTILDE_BYTES + MLDSA_L * MLDSA_POLYZ_PACKEDBYTES)) ==>
    \result == -1;
  ensures (pk != \null && sig != \null &&
           (\exists integer j, k; 0 <= j < MLDSA_L && 0 <= k < MLDSA_N &&
             (MldsaDecodeZ20Coeff{Pre}(sig + MLDSA_CTILDE_BYTES + j * MLDSA_POLYZ_PACKEDBYTES, k) <= -(MLDSA_GAMMA1 - MLDSA_BETA) ||
              MldsaDecodeZ20Coeff{Pre}(sig + MLDSA_CTILDE_BYTES + j * MLDSA_POLYZ_PACKEDBYTES, k) >= (MLDSA_GAMMA1 - MLDSA_BETA)))) ==>
    \result == -1;
*/
int mldsa87_verify(const uint8_t pk[2592],
                   const uint8_t *msg,
                   size_t msg_len,
                   const uint8_t *ctx,
                   size_t ctx_len,
                   const uint8_t sig[4627]);

#endif /* MLDSA87_SIGN_SPEC_H */
