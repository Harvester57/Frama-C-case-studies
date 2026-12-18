/*
 * hmac_hkdf.c -- Pure ISO C99 FIPS 198-1 / RFC 2104 HMAC-SHA-384,
 * branchless ct_memeq, secure_zero, and RFC 5869 HKDF-SHA-384.
 *
 * Zero dynamic allocation, zero uint64_t* <-> uint8_t* casts, zero
 * short-circuit && / || inside loop if statements, zero-initialized local
 * scratch arrays, and fail-closed L <= 12240 HKDF-Expand guard.
 *
 * Verified against closed, zero-axiom ACSL contracts in hmac_hkdf_spec.h
 * and sha384_spec.h.
 */
#include "hmac_hkdf_spec.h"

void secure_zero(uint8_t *buf, uint32_t len) {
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

uint32_t ct_memeq(const uint8_t *a, const uint8_t *b, uint32_t len) {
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
   * diff == 0   => (0U - 1U) == 0xFFFFFFFFU => >> 31U == 1U
   * 1..255      => (diff - 1U) in [0, 254]  => >> 31U == 0U
   */
  /*@ assert diff == 0U ==> ((uint32_t)(diff - 1U) >> 31U) == 1U; */
  /*@ assert 1U <= diff <= 255U ==> ((uint32_t)(diff - 1U) >> 31U) == 0U; */
  return (diff - 1U) >> 31U;
}

void hmac_prepare_pads(const uint8_t key_block[128],
                       uint8_t ipad[128],
                       uint8_t opad[128]) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= SHA384_BLOCK_LEN;
    loop invariant \forall integer k; 0 <= k < i ==>
      ipad[k] == (uint8_t)(key_block[k] ^ 0x36U) &&
      opad[k] == (uint8_t)(key_block[k] ^ 0x5CU);
    loop assigns i, ipad[0 .. SHA384_BLOCK_LEN - 1], opad[0 .. SHA384_BLOCK_LEN - 1];
    loop variant SHA384_BLOCK_LEN - i;
  */
  for (i = 0U; i < SHA384_BLOCK_LEN; i++) {
    ipad[i] = (uint8_t)(key_block[i] ^ HMAC_IPAD_BYTE);
    opad[i] = (uint8_t)(key_block[i] ^ HMAC_OPAD_BYTE);
  }
}

void hmac_sha384(const uint8_t *key, uint32_t key_len,
                 const uint8_t *msg, uint32_t msg_len,
                 uint8_t out[48]) {
  uint8_t key_block[SHA384_BLOCK_LEN] = { 0U };
  uint8_t ipad[SHA384_BLOCK_LEN] = { 0U };
  uint8_t opad[SHA384_BLOCK_LEN] = { 0U };
  uint8_t inner_digest[SHA384_DIGEST_LEN] = { 0U };
  sha384_state_t st;
  uint32_t i;

  if (key_len > SHA384_BLOCK_LEN) {
    sha384_hash(key, key_len, key_block);
  } else {
    /*@
      loop invariant 0 <= i <= key_len;
      loop assigns i, key_block[0 .. SHA384_BLOCK_LEN - 1];
      loop variant key_len - i;
    */
    for (i = 0U; i < key_len; i++) {
      key_block[i] = key[i];
    }
  }

  hmac_prepare_pads(key_block, ipad, opad);

  sha384_init(&st);
  sha384_update(&st, ipad, SHA384_BLOCK_LEN);
  if (msg_len > 0U) {
    sha384_update(&st, msg, msg_len);
  }
  sha384_final(&st, inner_digest);

  sha384_init(&st);
  sha384_update(&st, opad, SHA384_BLOCK_LEN);
  sha384_update(&st, inner_digest, SHA384_DIGEST_LEN);
  sha384_final(&st, out);

  secure_zero(key_block, SHA384_BLOCK_LEN);
  secure_zero(ipad, SHA384_BLOCK_LEN);
  secure_zero(opad, SHA384_BLOCK_LEN);
  secure_zero(inner_digest, SHA384_DIGEST_LEN);
}

uint8_t hkdf_block_counter(uint32_t block_index_zero_based) {
  return (uint8_t)(block_index_zero_based + 1U);
}

void hkdf_sha384_extract(const uint8_t *salt, uint32_t salt_len,
                         const uint8_t *ikm, uint32_t ikm_len,
                         uint8_t prk[48]) {
  uint8_t zero_salt[SHA384_DIGEST_LEN] = { 0U };

  if (salt_len == 0U) {
    hmac_sha384(zero_salt, SHA384_DIGEST_LEN, ikm, ikm_len, prk);
  } else {
    hmac_sha384(salt, salt_len, ikm, ikm_len, prk);
  }
}

int hkdf_sha384_expand(const uint8_t prk[48],
                       const uint8_t *info, uint32_t info_len,
                       uint8_t *okm, uint32_t okm_len) {
  uint8_t key_block[SHA384_BLOCK_LEN] = { 0U };
  uint8_t ipad[SHA384_BLOCK_LEN] = { 0U };
  uint8_t opad[SHA384_BLOCK_LEN] = { 0U };
  uint8_t inner_digest[SHA384_DIGEST_LEN] = { 0U };
  uint8_t t_block[SHA384_DIGEST_LEN] = { 0U };
  sha384_state_t st;
  uint32_t n_blocks;
  uint32_t block_idx;
  uint32_t out_pos = 0U;
  uint32_t i;

  if (okm_len > HKDF_MAX_OKM_LEN) {
    return -1;
  }
  if (okm_len == 0U) {
    return 0;
  }

  /*@
    loop invariant 0 <= i <= SHA384_DIGEST_LEN;
    loop assigns i, key_block[0 .. SHA384_DIGEST_LEN - 1];
    loop variant SHA384_DIGEST_LEN - i;
  */
  for (i = 0U; i < SHA384_DIGEST_LEN; i++) {
    key_block[i] = prk[i];
  }

  hmac_prepare_pads(key_block, ipad, opad);

  n_blocks = (okm_len + SHA384_DIGEST_LEN - 1U) / SHA384_DIGEST_LEN;

  /*@
    loop invariant 0 <= block_idx <= n_blocks;
    loop invariant 1 <= n_blocks <= HKDF_MAX_BLOCKS;
    loop invariant 0 <= out_pos <= okm_len;
    loop invariant block_idx < n_blocks ==> out_pos == block_idx * SHA384_DIGEST_LEN;
    loop invariant block_idx < n_blocks ==> out_pos < okm_len;
    loop assigns block_idx, out_pos, st, inner_digest[0 .. SHA384_DIGEST_LEN - 1],
                 t_block[0 .. SHA384_DIGEST_LEN - 1],
                 okm[0 .. (integer)okm_len - 1];
    loop variant n_blocks - block_idx;
  */
  for (block_idx = 0U; block_idx < n_blocks; block_idx++) {
    uint8_t ctr = hkdf_block_counter(block_idx);
    uint32_t rem;
    uint32_t copy_len;
    uint32_t j;

    sha384_init(&st);
    sha384_update(&st, ipad, SHA384_BLOCK_LEN);
    if (block_idx > 0U) {
      sha384_update(&st, t_block, SHA384_DIGEST_LEN);
    }
    if (info_len > 0U) {
      sha384_update(&st, info, info_len);
    }
    sha384_update(&st, &ctr, 1U);
    sha384_final(&st, inner_digest);

    sha384_init(&st);
    sha384_update(&st, opad, SHA384_BLOCK_LEN);
    sha384_update(&st, inner_digest, SHA384_DIGEST_LEN);
    sha384_final(&st, t_block);

    rem = okm_len - out_pos;
    if (rem < SHA384_DIGEST_LEN) {
      copy_len = rem;
    } else {
      copy_len = SHA384_DIGEST_LEN;
    }

    /*@
      loop invariant 0 <= j <= copy_len;
      loop invariant out_pos + copy_len <= okm_len;
      loop assigns j, okm[out_pos .. out_pos + copy_len - 1];
      loop variant copy_len - j;
    */
    for (j = 0U; j < copy_len; j++) {
      okm[out_pos + j] = t_block[j];
    }
    out_pos += copy_len;
  }

  secure_zero(key_block, SHA384_BLOCK_LEN);
  secure_zero(ipad, SHA384_BLOCK_LEN);
  secure_zero(opad, SHA384_BLOCK_LEN);
  secure_zero(inner_digest, SHA384_DIGEST_LEN);
  secure_zero(t_block, SHA384_DIGEST_LEN);

  return 0;
}

int hkdf_sha384(const uint8_t *salt, uint32_t salt_len,
                const uint8_t *ikm, uint32_t ikm_len,
                const uint8_t *info, uint32_t info_len,
                uint8_t *okm, uint32_t okm_len) {
  uint8_t prk[SHA384_DIGEST_LEN] = { 0U };
  int rc;

  if (okm_len > HKDF_MAX_OKM_LEN) {
    return -1;
  }

  hkdf_sha384_extract(salt, salt_len, ikm, ikm_len, prk);
  rc = hkdf_sha384_expand(prk, info, info_len, okm, okm_len);
  secure_zero(prk, SHA384_DIGEST_LEN);

  return rc;
}
