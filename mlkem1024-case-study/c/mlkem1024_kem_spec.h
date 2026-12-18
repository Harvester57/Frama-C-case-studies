/*
 * mlkem1024_kem_spec.h -- Closed, zero-axiom ACSL specification and C99 API
 * for FIPS 203 Section 6 & 7 ML-KEM-1024 (k = 4):
 *   - Branchless constant-time helpers (mlkem_ct_memeq, mlkem_ct_cmov, mlkem_secure_zero)
 *   - Section 7.2 / 7.3 key validation (mlkem1024_check_ek, mlkem1024_check_dk)
 *   - Algorithm 16 (ML-KEM.KeyGen_internal)
 *   - Algorithm 17 (ML-KEM.Encaps_internal)
 *   - Algorithm 18 (ML-KEM.Decaps_internal) with Fujisaki-Okamoto implicit rejection
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero axioms, zero nested C comments inside ACSL.
 */
#ifndef MLKEM1024_KEM_SPEC_H
#define MLKEM1024_KEM_SPEC_H

#include "mlkem1024_pke_spec.h"

/*@
  requires len <= MLKEM_CT_BYTES;
  requires len > 0 ==> \valid_read(a + (0 .. len - 1));
  requires len > 0 ==> \valid_read(b + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures (\result == 1 <==> (\forall integer i; 0 <= i < len ==> a[i] == b[i]))
       && (\result == 0 || \result == 1);
*/
uint8_t mlkem_ct_memeq(const uint8_t *a, const uint8_t *b, uint32_t len);

/*@
  requires cond == 0 || cond == 1;
  requires len <= MLKEM_SS_BYTES;
  requires len > 0 ==> \valid(out + (0 .. len - 1));
  requires len > 0 ==> \valid_read(when_one + (0 .. len - 1));
  requires len > 0 ==> \valid_read(when_zero + (0 .. len - 1));
  requires len > 0 ==> \separated(out + (0 .. len - 1), when_one + (0 .. len - 1));
  requires len > 0 ==> \separated(out + (0 .. len - 1), when_zero + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==>
    out[i] == (cond == 1 ? when_one[i] : when_zero[i]);
*/
void mlkem_ct_cmov(uint8_t *out,
                   const uint8_t *when_one,
                   const uint8_t *when_zero,
                   uint32_t len,
                   uint8_t cond);

/*@
  requires len <= MLKEM_DK_BYTES;
  requires len > 0 ==> \valid(buf + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> buf[i] == 0;
*/
void mlkem_secure_zero(uint8_t *buf, uint32_t len);

/*@
  requires \valid_read(ek + (0 .. MLKEM_EK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == -1;
*/
int mlkem1024_check_ek(const uint8_t ek[1568]);

/*@
  requires \valid_read(dk + (0 .. MLKEM_DK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == -1;
*/
int mlkem1024_check_dk(const uint8_t dk[3168]);

/*@
  requires \valid_read(d + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid_read(z + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid(ek + (0 .. MLKEM_EK_BYTES - 1));
  requires \valid(dk + (0 .. MLKEM_DK_BYTES - 1));
  requires \separated(d + (0 .. MLKEM_SEED_BYTES - 1),
                      ek + (0 .. MLKEM_EK_BYTES - 1),
                      dk + (0 .. MLKEM_DK_BYTES - 1));
  requires \separated(z + (0 .. MLKEM_SEED_BYTES - 1),
                      ek + (0 .. MLKEM_EK_BYTES - 1),
                      dk + (0 .. MLKEM_DK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns ek[0 .. MLKEM_EK_BYTES - 1], dk[0 .. MLKEM_DK_BYTES - 1];
  ensures \result == 0 || \result == -1;
*/
int mlkem1024_keygen_internal(const uint8_t d[32],
                              const uint8_t z[32],
                              uint8_t ek[1568],
                              uint8_t dk[3168]);

/*@
  requires \valid_read(ek + (0 .. MLKEM_EK_BYTES - 1));
  requires \valid_read(m + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid(ct + (0 .. MLKEM_CT_BYTES - 1));
  requires \valid(ss + (0 .. MLKEM_SS_BYTES - 1));
  requires \separated(ek + (0 .. MLKEM_EK_BYTES - 1),
                      ct + (0 .. MLKEM_CT_BYTES - 1),
                      ss + (0 .. MLKEM_SS_BYTES - 1));
  requires \separated(m + (0 .. MLKEM_SEED_BYTES - 1),
                      ct + (0 .. MLKEM_CT_BYTES - 1),
                      ss + (0 .. MLKEM_SS_BYTES - 1));
  terminates \true;
  exits \false;
  assigns ct[0 .. MLKEM_CT_BYTES - 1], ss[0 .. MLKEM_SS_BYTES - 1];
  ensures \result == 0 || \result == -1;
*/
int mlkem1024_encaps_internal(const uint8_t ek[1568],
                              const uint8_t m[32],
                              uint8_t ct[1568],
                              uint8_t ss[32]);

/*@
  requires \valid_read(dk + (0 .. MLKEM_DK_BYTES - 1));
  requires \valid_read(ct + (0 .. MLKEM_CT_BYTES - 1));
  requires \valid(ss + (0 .. MLKEM_SS_BYTES - 1));
  requires \separated(dk + (0 .. MLKEM_DK_BYTES - 1),
                      ss + (0 .. MLKEM_SS_BYTES - 1));
  requires \separated(ct + (0 .. MLKEM_CT_BYTES - 1),
                      ss + (0 .. MLKEM_SS_BYTES - 1));
  terminates \true;
  exits \false;
  assigns ss[0 .. MLKEM_SS_BYTES - 1];
  ensures \result == 0 || \result == -1;
*/
int mlkem1024_decaps_internal(const uint8_t dk[3168],
                              const uint8_t ct[1568],
                              uint8_t ss[32]);

#endif /* MLKEM1024_KEM_SPEC_H */
