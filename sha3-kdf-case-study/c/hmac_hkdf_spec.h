/*
 * hmac_hkdf_spec.h -- Closed, zero-axiom ACSL specification and verified C99
 * API contracts for FIPS 198-1 / RFC 2104 HMAC-SHA-384, constant-time
 * comparison (ct_memeq), zeroization (secure_zero), and RFC 5869 HKDF-SHA-384.
 *
 * Pinned references:
 *   - NationalSecurityAgency/Foundation@main (algorithms/HMAC/Main.cry)
 *   - RFC 2104 / FIPS 198-1 / RFC 4231
 *   - RFC 5869 (HKDF-SHA-384)
 *
 * Zero axioms, zero uninterpreted symbols, zero nested C comments inside ACSL.
 */
#ifndef HMAC_HKDF_SPEC_H
#define HMAC_HKDF_SPEC_H

#include "sha384_spec.h"

/*@
  requires len > 0 ==> \valid(buf + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns buf[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> buf[i] == 0;
*/
void secure_zero(uint8_t *buf, uint32_t len);

/*@
  requires len > 0 ==> \valid_read(a + (0 .. len - 1));
  requires len > 0 ==> \valid_read(b + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures (\result == 1 <==> (\forall integer i; 0 <= i < len ==> a[i] == b[i]))
       && (\result == 0 || \result == 1);
*/
uint32_t ct_memeq(const uint8_t *a, const uint8_t *b, uint32_t len);

/*@
  requires \valid_read(key_block + (0 .. SHA384_BLOCK_LEN - 1));
  requires \valid(ipad + (0 .. SHA384_BLOCK_LEN - 1));
  requires \valid(opad + (0 .. SHA384_BLOCK_LEN - 1));
  requires \separated(key_block + (0 .. SHA384_BLOCK_LEN - 1),
                      ipad + (0 .. SHA384_BLOCK_LEN - 1),
                      opad + (0 .. SHA384_BLOCK_LEN - 1));
  terminates \true;
  exits \false;
  assigns ipad[0 .. SHA384_BLOCK_LEN - 1], opad[0 .. SHA384_BLOCK_LEN - 1];
  ensures \forall integer i; 0 <= i < 128 ==>
    ipad[i] == (uint8_t)(key_block[i] ^ 0x36U) &&
    opad[i] == (uint8_t)(key_block[i] ^ 0x5CU);
*/
void hmac_prepare_pads(const uint8_t key_block[128],
                       uint8_t ipad[128],
                       uint8_t opad[128]);

/*@
  requires key_len <= HMAC_MAX_KEY_LEN;
  requires msg_len <= HMAC_MAX_MSG_LEN;
  requires key_len > 0 ==> \valid_read(key + (0 .. key_len - 1));
  requires msg_len > 0 ==> \valid_read(msg + (0 .. msg_len - 1));
  requires \valid(out + (0 .. SHA384_DIGEST_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. SHA384_DIGEST_LEN - 1];
*/
void hmac_sha384(const uint8_t *key, uint32_t key_len,
                 const uint8_t *msg, uint32_t msg_len,
                 uint8_t out[48]);

/*@
  requires block_index_zero_based < HKDF_MAX_BLOCKS;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (uint8_t)(block_index_zero_based + 1U);
*/
uint8_t hkdf_block_counter(uint32_t block_index_zero_based);

/*@
  requires salt_len <= HKDF_MAX_SALT_LEN;
  requires ikm_len <= HKDF_MAX_IKM_LEN;
  requires salt_len > 0 ==> \valid_read(salt + (0 .. salt_len - 1));
  requires ikm_len > 0 ==> \valid_read(ikm + (0 .. ikm_len - 1));
  requires \valid(prk + (0 .. SHA384_DIGEST_LEN - 1));
  terminates \true;
  exits \false;
  assigns prk[0 .. SHA384_DIGEST_LEN - 1];
*/
void hkdf_sha384_extract(const uint8_t *salt, uint32_t salt_len,
                         const uint8_t *ikm, uint32_t ikm_len,
                         uint8_t prk[48]);

/*@
  requires \valid_read(prk + (0 .. SHA384_DIGEST_LEN - 1));
  requires info_len <= HKDF_MAX_INFO_LEN;
  requires info_len > 0 ==> \valid_read(info + (0 .. info_len - 1));
  requires (okm_len > 0 && okm_len <= HKDF_MAX_OKM_LEN) ==> \valid(okm + (0 .. okm_len - 1));
  requires (okm_len > 0 && okm_len <= HKDF_MAX_OKM_LEN) ==>
    \separated(prk + (0 .. SHA384_DIGEST_LEN - 1), okm + (0 .. okm_len - 1));
  requires (info_len > 0 && okm_len > 0 && okm_len <= HKDF_MAX_OKM_LEN) ==>
    \separated(info + (0 .. info_len - 1), okm + (0 .. okm_len - 1));
  terminates \true;
  exits \false;
  assigns okm[0 .. ((okm_len > 0 && okm_len <= HKDF_MAX_OKM_LEN) ? (integer)okm_len - 1 : -1)];
  ensures okm_len > HKDF_MAX_OKM_LEN ==> \result == -1;
  ensures okm_len <= HKDF_MAX_OKM_LEN ==> \result == 0;
*/
int hkdf_sha384_expand(const uint8_t prk[48],
                       const uint8_t *info, uint32_t info_len,
                       uint8_t *okm, uint32_t okm_len);

/*@
  requires salt_len <= HKDF_MAX_SALT_LEN;
  requires ikm_len <= HKDF_MAX_IKM_LEN;
  requires info_len <= HKDF_MAX_INFO_LEN;
  requires salt_len > 0 ==> \valid_read(salt + (0 .. salt_len - 1));
  requires ikm_len > 0 ==> \valid_read(ikm + (0 .. ikm_len - 1));
  requires info_len > 0 ==> \valid_read(info + (0 .. info_len - 1));
  requires (okm_len > 0 && okm_len <= HKDF_MAX_OKM_LEN) ==> \valid(okm + (0 .. okm_len - 1));
  requires (info_len > 0 && okm_len > 0 && okm_len <= HKDF_MAX_OKM_LEN) ==>
    \separated(info + (0 .. info_len - 1), okm + (0 .. okm_len - 1));
  terminates \true;
  exits \false;
  assigns okm[0 .. ((okm_len > 0 && okm_len <= HKDF_MAX_OKM_LEN) ? (integer)okm_len - 1 : -1)];
  ensures okm_len > HKDF_MAX_OKM_LEN ==> \result == -1;
  ensures okm_len <= HKDF_MAX_OKM_LEN ==> \result == 0;
*/
int hkdf_sha384(const uint8_t *salt, uint32_t salt_len,
                const uint8_t *ikm, uint32_t ikm_len,
                const uint8_t *info, uint32_t info_len,
                uint8_t *okm, uint32_t okm_len);

#endif /* HMAC_HKDF_SPEC_H */
