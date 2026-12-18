/*
 * mlkem1024_pke_spec.h -- Closed, zero-axiom ACSL specification and C99 API
 * for FIPS 203 Section 5 K-PKE (ML-KEM-1024 parameter set, k = 4):
 *   - Algorithm 13 (K-PKE.KeyGen) with Section 6.1 domain separation byte k=4
 *   - Algorithm 14 (K-PKE.Encrypt)
 *   - Algorithm 15 (K-PKE.Decrypt)
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero axioms, zero nested C comments inside ACSL.
 */
#ifndef MLKEM1024_PKE_SPEC_H
#define MLKEM1024_PKE_SPEC_H

#include "mlkem1024_types.h"
#include "mlkem1024_ntt_spec.h"
#include "mlkem1024_codec_spec.h"

/*@
  requires \valid_read(d + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid(out + (0 .. MLKEM_SEED_BYTES));
  requires \separated(d + (0 .. MLKEM_SEED_BYTES - 1),
                      out + (0 .. MLKEM_SEED_BYTES));
  terminates \true;
  exits \false;
  assigns out[0 .. MLKEM_SEED_BYTES];
  ensures (\forall integer i; 0 <= i < 32 ==> out[i] == d[i])
       && out[32] == 4;
*/
void mlkem1024_prepare_keygen_seed(const uint8_t d[32], uint8_t out[33]);

/*@
  requires \valid_read(d + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid(ek_pke + (0 .. MLKEM_EK_BYTES - 1));
  requires \valid(dk_pke + (0 .. MLKEM_DK_PKE_BYTES - 1));
  requires \separated(d + (0 .. MLKEM_SEED_BYTES - 1),
                      ek_pke + (0 .. MLKEM_EK_BYTES - 1),
                      dk_pke + (0 .. MLKEM_DK_PKE_BYTES - 1));
  terminates \true;
  exits \false;
  assigns ek_pke[0 .. MLKEM_EK_BYTES - 1],
          dk_pke[0 .. MLKEM_DK_PKE_BYTES - 1];
  ensures \result == 0 || \result == -1;
*/
int mlkem1024_kpke_keygen(const uint8_t d[32],
                          uint8_t ek_pke[1568],
                          uint8_t dk_pke[1536]);

/*@
  requires \valid_read(ek_pke + (0 .. MLKEM_EK_BYTES - 1));
  requires \valid_read(m + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid_read(r + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid(ct + (0 .. MLKEM_CT_BYTES - 1));
  requires \separated(ek_pke + (0 .. MLKEM_EK_BYTES - 1),
                      ct + (0 .. MLKEM_CT_BYTES - 1));
  requires \separated(m + (0 .. MLKEM_SEED_BYTES - 1),
                      ct + (0 .. MLKEM_CT_BYTES - 1));
  requires \separated(r + (0 .. MLKEM_SEED_BYTES - 1),
                      ct + (0 .. MLKEM_CT_BYTES - 1));
  terminates \true;
  exits \false;
  assigns ct[0 .. MLKEM_CT_BYTES - 1];
  ensures \result == 0 || \result == -1;
*/
int mlkem1024_kpke_encrypt(const uint8_t ek_pke[1568],
                           const uint8_t m[32],
                           const uint8_t r[32],
                           uint8_t ct[1568]);

/*@
  requires \valid_read(dk_pke + (0 .. MLKEM_DK_PKE_BYTES - 1));
  requires \valid_read(ct + (0 .. MLKEM_CT_BYTES - 1));
  requires \valid(m_out + (0 .. MLKEM_SEED_BYTES - 1));
  requires \separated(dk_pke + (0 .. MLKEM_DK_PKE_BYTES - 1),
                      m_out + (0 .. MLKEM_SEED_BYTES - 1));
  requires \separated(ct + (0 .. MLKEM_CT_BYTES - 1),
                      m_out + (0 .. MLKEM_SEED_BYTES - 1));
  terminates \true;
  exits \false;
  assigns m_out[0 .. MLKEM_SEED_BYTES - 1];
*/
void mlkem1024_kpke_decrypt(const uint8_t dk_pke[1536],
                            const uint8_t ct[1568],
                            uint8_t m_out[32]);

#endif /* MLKEM1024_PKE_SPEC_H */
