/*
 * aes256_gcm.c -- Pure ISO C99 implementation of Layer 3:
 * NIST SP 800-38D AES-256-GCM authenticated encryption (branchless ct_memeq,
 * 96-bit and general J0 derivation, GCTR, seal, and fail-closed open).
 *
 * Uses table-free constant-time AES-256 (aes256_key_expand_ct and
 * aes256_encrypt_block_ct) and branchless CT GF(2^128) GHASH: zero
 * secret-indexed table lookups, zero dynamic allocation, zero pointer casts.
 *
 * Verified against closed, zero-axiom ACSL specification in aes256_gcm_spec.h.
 */
#include "aes256_gcm_spec.h"

/* ============================================================================
 * Ghost Lemma Functions (0 axioms; proved by WP Qed/SMT)
 * ============================================================================ */

/*@ ghost
/@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures GCM_Add32Block(b, 0) == b;
@/
static void ghost_gcm_add32_zero(aes256_block_t b) {
  //@ assert \let ctr = GCM_BE32(b.c3.b0, b.c3.b1, b.c3.b2, b.c3.b3); 0 <= ctr < 4294967296;
  //@ assert \let ctr = GCM_BE32(b.c3.b0, b.c3.b1, b.c3.b2, b.c3.b3); ctr % 4294967296 == ctr;
  //@ assert \let ctr = GCM_BE32(b.c3.b0, b.c3.b1, b.c3.b2, b.c3.b3); (ctr / 16777216) % 256 == b.c3.b0;
  //@ assert \let ctr = GCM_BE32(b.c3.b0, b.c3.b1, b.c3.b2, b.c3.b3); (ctr / 65536)    % 256 == b.c3.b1;
  //@ assert \let ctr = GCM_BE32(b.c3.b0, b.c3.b1, b.c3.b2, b.c3.b3); (ctr / 256)      % 256 == b.c3.b2;
  //@ assert \let ctr = GCM_BE32(b.c3.b0, b.c3.b1, b.c3.b2, b.c3.b3);  ctr             % 256 == b.c3.b3;
  (void)b;
}

/@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures GCM_Inc32Block(GCM_Add32Block(b, (integer)k)) == GCM_Add32Block(b, (integer)k + 1);
@/
static void ghost_gcm_add32_succ(aes256_block_t b, uint32_t k) {
  //@ assert \let c1 = (GCM_BE32(b.c3.b0, b.c3.b1, b.c3.b2, b.c3.b3) + (integer)k) % 4294967296; 0 <= c1 < 4294967296;
  //@ assert \let c1 = (GCM_BE32(b.c3.b0, b.c3.b1, b.c3.b2, b.c3.b3) + (integer)k) % 4294967296; \let bk = GCM_Add32Block(b, (integer)k); bk.c3.b0 == (c1 / 16777216) % 256 && bk.c3.b1 == (c1 / 65536) % 256 && bk.c3.b2 == (c1 / 256) % 256 && bk.c3.b3 == c1 % 256;
  //@ assert \let c1 = (GCM_BE32(b.c3.b0, b.c3.b1, b.c3.b2, b.c3.b3) + (integer)k) % 4294967296; (c1 / 16777216) % 256 == c1 / 16777216;
  //@ assert \let c1 = (GCM_BE32(b.c3.b0, b.c3.b1, b.c3.b2, b.c3.b3) + (integer)k) % 4294967296; \let bk = GCM_Add32Block(b, (integer)k); GCM_BE32(bk.c3.b0, bk.c3.b1, bk.c3.b2, bk.c3.b3) == c1;
  //@ assert \let c0 = GCM_BE32(b.c3.b0, b.c3.b1, b.c3.b2, b.c3.b3); (((c0 + (integer)k) % 4294967296) + 1) % 4294967296 == (c0 + ((integer)k + 1)) % 4294967296;
  (void)b;
  (void)k;
}

/@
  requires next_cb.c0.b0 == cur_cb.c0.b0 && next_cb.c0.b1 == cur_cb.c0.b1 &&
           next_cb.c0.b2 == cur_cb.c0.b2 && next_cb.c0.b3 == cur_cb.c0.b3;
  requires next_cb.c1.b0 == cur_cb.c1.b0 && next_cb.c1.b1 == cur_cb.c1.b1 &&
           next_cb.c1.b2 == cur_cb.c1.b2 && next_cb.c1.b3 == cur_cb.c1.b3;
  requires next_cb.c2.b0 == cur_cb.c2.b0 && next_cb.c2.b1 == cur_cb.c2.b1 &&
           next_cb.c2.b2 == cur_cb.c2.b2 && next_cb.c2.b3 == cur_cb.c2.b3;
  requires GCM_BE32(next_cb.c3.b0, next_cb.c3.b1, next_cb.c3.b2, next_cb.c3.b3) ==
           (GCM_BE32(cur_cb.c3.b0, cur_cb.c3.b1, cur_cb.c3.b2, cur_cb.c3.b3) + 1) % 4294967296;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures next_cb == GCM_Inc32Block(cur_cb);
@/
static void ghost_gcm_inc32_eq(aes256_block_t cur_cb, aes256_block_t next_cb) {
  //@ assert next_cb.c0 == cur_cb.c0;
  //@ assert next_cb.c1 == cur_cb.c1;
  //@ assert next_cb.c2 == cur_cb.c2;
  //@ assert \let ctr = (GCM_BE32(cur_cb.c3.b0, cur_cb.c3.b1, cur_cb.c3.b2, cur_cb.c3.b3) + 1) % 4294967296; next_cb.c3.b0 == (ctr / 16777216) % 256;
  //@ assert \let ctr = (GCM_BE32(cur_cb.c3.b0, cur_cb.c3.b1, cur_cb.c3.b2, cur_cb.c3.b3) + 1) % 4294967296; next_cb.c3.b1 == (ctr / 65536)    % 256;
  //@ assert \let ctr = (GCM_BE32(cur_cb.c3.b0, cur_cb.c3.b1, cur_cb.c3.b2, cur_cb.c3.b3) + 1) % 4294967296; next_cb.c3.b2 == (ctr / 256)      % 256;
  //@ assert \let ctr = (GCM_BE32(cur_cb.c3.b0, cur_cb.c3.b1, cur_cb.c3.b2, cur_cb.c3.b3) + 1) % 4294967296; next_cb.c3.b3 ==  ctr             % 256;
  (void)cur_cb;
  (void)next_cb;
}

/@
  requires \valid_read(rk);
  requires AES256_KeyExpand(key, rk);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \forall aes256_block_t pt; AES256_EncryptRK(pt, rk) == AES256_Encrypt(pt, key);
@/
static void ghost_encrypt_rk_eq_all(aes256_key_t key, const aes256_rk_t *rk) {
  //@ assert \forall aes256_block_t pt; AES256_KeyBlock0(pt, key) == rk->rk[0];
  //@ assert \forall aes256_block_t pt; AES256_KeyBlock1(pt, key) == rk->rk[1];
  (void)key;
  (void)rk;
}
*/

int aes256_ct_memeq(const uint8_t *a, const uint8_t *b, size_t len) {
  uint32_t diff = 0U;
  size_t i;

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
  return (int)((diff - 1U) >> 31U);
}

int aes256_gcm_derive_j0(const uint8_t h[16],
                         const uint8_t *iv,
                         uint32_t iv_len,
                         uint8_t j0[16]) {
  uint32_t i;

  if (iv_len == 0U || iv_len > GCM_MAX_IV_BYTES) {
    aes256_secure_zero(j0, (size_t)AES256_BLOCK_BYTES);
    return -1;
  }

  if (iv_len == GCM_IV96_BYTES) {
    /*@
      loop invariant 0 <= i <= GCM_IV96_BYTES;
      loop invariant \forall integer k; 0 <= k < i ==> j0[k] == iv[k];
      loop assigns i, j0[0 .. GCM_IV96_BYTES - 1];
      loop variant GCM_IV96_BYTES - i;
    */
    for (i = 0U; i < GCM_IV96_BYTES; i++) {
      j0[i] = iv[i];
    }
    j0[12] = 0U;
    j0[13] = 0U;
    j0[14] = 0U;
    j0[15] = 1U;
    return 0;
  }

  /* General non-96-bit IV: SP 800-38D Section 7.1 J0 = GHASH(H, {}, IV) */
  ghash_compute(h, iv, 0U, iv, iv_len, j0);
  return 0;
}

void aes256_gcm_gctr(const aes256_rk_t *rk,
                     const uint8_t icb[16],
                     const uint8_t *in,
                     uint32_t len,
                     uint8_t *out) {
  uint8_t cb[AES256_BLOCK_BYTES];
  uint8_t ks_bytes[AES256_BLOCK_BYTES];
  uint32_t offset = 0U;
  uint32_t blk_idx = 0U;
  uint32_t i;
  aes256_block_t icb_blk;

  (void)blk_idx;
  if (len == 0U) {
    return;
  }

  icb_blk = aes256_block_from_bytes(icb);
  aes256_block_to_bytes(icb_blk, cb);
  /*@ ghost ghost_gcm_add32_zero(icb_blk); */
  /*@ assert AES256_BlockFromBytes{Here}(&cb[0]) == icb_blk; */

  /*@
    loop invariant 0 <= offset <= len;
    loop invariant offset < len ==> offset == blk_idx * 16;
    loop invariant offset < len ==>
      AES256_BlockFromBytes{Here}(&cb[0]) == GCM_Add32Block(icb_blk, (integer)blk_idx);
    loop invariant \forall integer r; 0 <= r <= 14 ==>
      rk->rk[r].c0.b0 == \at(rk->rk[r].c0.b0, Pre) && rk->rk[r].c0.b1 == \at(rk->rk[r].c0.b1, Pre) &&
      rk->rk[r].c0.b2 == \at(rk->rk[r].c0.b2, Pre) && rk->rk[r].c0.b3 == \at(rk->rk[r].c0.b3, Pre) &&
      rk->rk[r].c1.b0 == \at(rk->rk[r].c1.b0, Pre) && rk->rk[r].c1.b1 == \at(rk->rk[r].c1.b1, Pre) &&
      rk->rk[r].c1.b2 == \at(rk->rk[r].c1.b2, Pre) && rk->rk[r].c1.b3 == \at(rk->rk[r].c1.b3, Pre) &&
      rk->rk[r].c2.b0 == \at(rk->rk[r].c2.b0, Pre) && rk->rk[r].c2.b1 == \at(rk->rk[r].c2.b1, Pre) &&
      rk->rk[r].c2.b2 == \at(rk->rk[r].c2.b2, Pre) && rk->rk[r].c2.b3 == \at(rk->rk[r].c2.b3, Pre) &&
      rk->rk[r].c3.b0 == \at(rk->rk[r].c3.b0, Pre) && rk->rk[r].c3.b1 == \at(rk->rk[r].c3.b1, Pre) &&
      rk->rk[r].c3.b2 == \at(rk->rk[r].c3.b2, Pre) && rk->rk[r].c3.b3 == \at(rk->rk[r].c3.b3, Pre);
    loop invariant \forall integer k; 0 <= k < offset ==>
      out[k] == GCM_GctrByteRK{Pre}(rk, icb_blk, in, k);
    loop invariant \forall integer k; offset <= k < len ==>
      in[k] == \at(in[k], Pre);
    loop assigns offset, blk_idx, i, cb[0 .. AES256_BLOCK_BYTES - 1],
                 ks_bytes[0 .. AES256_BLOCK_BYTES - 1],
                 out[0 .. (integer)len - 1];
    loop variant len - offset;
  */
  while (offset < len) {
    uint32_t rem = len - offset;
    uint32_t chunk = (rem < AES256_BLOCK_BYTES) ? rem : AES256_BLOCK_BYTES;
    aes256_block_t cb_blk = aes256_block_from_bytes(cb);
    aes256_block_t ks_blk = aes256_encrypt_block_ct(rk, cb_blk);
    aes256_block_t next_cb;
    aes256_block_to_bytes(ks_blk, ks_bytes);

    /*@ assert \forall integer r; 0 <= r <= 14 ==> rk->rk[r] == \at(rk->rk[r], Pre); */
    /*@ assert cb_blk == GCM_Add32Block(icb_blk, (integer)blk_idx); */
    /*@ assert ks_blk == AES256_EncryptRK{Pre}(GCM_Add32Block(icb_blk, (integer)blk_idx), rk); */

    /*@
      loop invariant 0 <= i <= chunk;
      loop invariant offset + chunk <= len;
      loop invariant \forall integer k; 0 <= k < offset + i ==>
        out[k] == GCM_GctrByteRK{Pre}(rk, icb_blk, in, k);
      loop invariant \forall integer k; offset + i <= k < len ==>
        in[k] == \at(in[k], Pre);
      loop assigns i, out[0 .. (integer)len - 1];
      loop variant chunk - i;
    */
    for (i = 0U; i < chunk; i++) {
      /*@ assert ((integer)(offset + i)) / 16 == (integer)blk_idx; */
      /*@ assert ((integer)(offset + i)) % 16 == (integer)i; */
      out[offset + i] = (uint8_t)(in[offset + i] ^ ks_bytes[i]);
    }

    gcm_inc32(cb, cb);
    /*@ assert cb[0]  == cb_blk.c0.b0 && cb[1]  == cb_blk.c0.b1 && cb[2]  == cb_blk.c0.b2 && cb[3]  == cb_blk.c0.b3; */
    /*@ assert cb[4]  == cb_blk.c1.b0 && cb[5]  == cb_blk.c1.b1 && cb[6]  == cb_blk.c1.b2 && cb[7]  == cb_blk.c1.b3; */
    /*@ assert cb[8]  == cb_blk.c2.b0 && cb[9]  == cb_blk.c2.b1 && cb[10] == cb_blk.c2.b2 && cb[11] == cb_blk.c2.b3; */
    next_cb = aes256_block_from_bytes(cb);
    /*@ ghost
      ghost_gcm_inc32_eq(cb_blk, next_cb);
      ghost_gcm_add32_succ(icb_blk, blk_idx);
    */
    (void)next_cb;
    blk_idx++;
    offset += chunk;
  }

  aes256_secure_zero(cb, (size_t)AES256_BLOCK_BYTES);
  aes256_secure_zero(ks_bytes, (size_t)AES256_BLOCK_BYTES);
}

/* ============================================================================
 * Internal Verified Modular Helpers (KeyExpand, H/J0, inc32 GCTR, Tag)
 * ============================================================================ */

/*@
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid(rk);
  requires \separated(key + (0 .. AES256_KEY_BYTES - 1), rk);
  terminates \true;
  exits \false;
  assigns *rk;
  ensures \forall aes256_block_t blk;
    AES256_EncryptRK{Here}(blk, rk) == AES256_Encrypt(blk, AES256_KeyFromBytes{Pre}(key));
*/
static void aes256_gcm_expand_key(const uint8_t key[32], aes256_rk_t *rk) {
  aes256_key_t k_struct = aes256_key_from_bytes(key);
  aes256_key_expand_ct(k_struct, rk);
  /*@ ghost ghost_encrypt_rk_eq_all(k_struct, rk); */
}

/*@
  requires \valid_read(rk);
  requires \valid_read(h_bytes + (0 .. AES256_BLOCK_BYTES - 1));
  requires 1 <= iv_len <= GCM_MAX_IV_BYTES;
  requires \valid_read(iv + (0 .. iv_len - 1));
  requires \valid(j0 + (0 .. AES256_BLOCK_BYTES - 1));
  requires \separated(h_bytes + (0 .. AES256_BLOCK_BYTES - 1), j0 + (0 .. AES256_BLOCK_BYTES - 1));
  requires \separated(iv + (0 .. iv_len - 1), j0 + (0 .. AES256_BLOCK_BYTES - 1));
  requires \separated(rk, j0 + (0 .. AES256_BLOCK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns j0[0 .. AES256_BLOCK_BYTES - 1];
  ensures \forall integer i; 0 <= i < 16 ==>
    j0[i] == GCM_J0_Byte{Pre}(
      { GF128_SPEC_ZERO \with .hi = GF128_LoadU64BE{Pre}(h_bytes),
                              .lo = GF128_LoadU64BE{Pre}(h_bytes + 8) },
      iv, iv_len, i);
  ensures \forall integer r; 0 <= r <= 14 ==> rk->rk[r] == \at(rk->rk[r], Pre);
*/
static void aes256_gcm_derive_j0_rk(const aes256_rk_t *rk,
                                    const uint8_t h_bytes[16],
                                    const uint8_t *iv,
                                    uint32_t iv_len,
                                    uint8_t j0[16]) {
  int rc = aes256_gcm_derive_j0(h_bytes, iv, iv_len, j0);
  (void)rk;
  (void)rc;
}

/*@
  requires \valid_read(rk);
  requires \forall aes256_block_t blk; AES256_EncryptRK(blk, rk) == AES256_Encrypt(blk, k_struct);
  requires 1 <= iv_len <= GCM_MAX_IV_BYTES;
  requires \valid_read(iv + (0 .. iv_len - 1));
  requires \valid(h_bytes + (0 .. AES256_BLOCK_BYTES - 1));
  requires \valid(j0 + (0 .. AES256_BLOCK_BYTES - 1));
  requires \separated(h_bytes + (0 .. AES256_BLOCK_BYTES - 1),
                      j0 + (0 .. AES256_BLOCK_BYTES - 1));
  requires \separated(h_bytes + (0 .. AES256_BLOCK_BYTES - 1),
                      iv + (0 .. iv_len - 1));
  requires \separated(h_bytes + (0 .. AES256_BLOCK_BYTES - 1), rk);
  requires \separated(j0 + (0 .. AES256_BLOCK_BYTES - 1),
                      iv + (0 .. iv_len - 1));
  requires \separated(j0 + (0 .. AES256_BLOCK_BYTES - 1), rk);
  terminates \true;
  exits \false;
  assigns h_bytes[0 .. AES256_BLOCK_BYTES - 1],
          j0[0 .. AES256_BLOCK_BYTES - 1];
  ensures GF128_LoadU64BE{Here}(h_bytes)     == GCM_HashSubkeyVal(k_struct).hi;
  ensures GF128_LoadU64BE{Here}(h_bytes + 8) == GCM_HashSubkeyVal(k_struct).lo;
  ensures AES256_BlockFromBytes{Here}(j0)    == GCM_KeyJ0BlockVal{Pre}(k_struct, iv, iv_len);
  ensures \forall aes256_block_t blk; AES256_EncryptRK{Here}(blk, rk) == AES256_Encrypt(blk, k_struct);
*/
static void aes256_gcm_init_h_j0(aes256_key_t k_struct,
                                 const aes256_rk_t *rk,
                                 const uint8_t *iv,
                                 uint32_t iv_len,
                                 uint8_t h_bytes[16],
                                 uint8_t j0[16]) {
  aes256_block_t zero_blk;
  aes256_block_t h_blk;
  int rc;

  (void)k_struct;
  zero_blk.c0.b0 = 0U; zero_blk.c0.b1 = 0U; zero_blk.c0.b2 = 0U; zero_blk.c0.b3 = 0U;
  zero_blk.c1.b0 = 0U; zero_blk.c1.b1 = 0U; zero_blk.c1.b2 = 0U; zero_blk.c1.b3 = 0U;
  zero_blk.c2.b0 = 0U; zero_blk.c2.b1 = 0U; zero_blk.c2.b2 = 0U; zero_blk.c2.b3 = 0U;
  zero_blk.c3.b0 = 0U; zero_blk.c3.b1 = 0U; zero_blk.c3.b2 = 0U; zero_blk.c3.b3 = 0U;
  /*@ assert zero_blk == AES256_ZeroBlock; */
  h_blk = aes256_encrypt_block_ct(rk, zero_blk);
  /*@ assert h_blk == AES256_Encrypt(AES256_ZeroBlock, k_struct); */
  /*@ assert \separated(rk, h_bytes + (0 .. 15)); */
  aes256_block_to_bytes(h_blk, h_bytes);
  /*@ ghost AfterH: ; */
  /*@ assert GF128_LoadU64BE{AfterH}(h_bytes)     == AES256_BlockHiU64(h_blk); */
  /*@ assert GF128_LoadU64BE{AfterH}(h_bytes + 8) == AES256_BlockLoU64(h_blk); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c0.b0 == \at(rk->rk[r].c0.b0, Pre) && rk->rk[r].c0.b1 == \at(rk->rk[r].c0.b1, Pre) && rk->rk[r].c0.b2 == \at(rk->rk[r].c0.b2, Pre) && rk->rk[r].c0.b3 == \at(rk->rk[r].c0.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c1.b0 == \at(rk->rk[r].c1.b0, Pre) && rk->rk[r].c1.b1 == \at(rk->rk[r].c1.b1, Pre) && rk->rk[r].c1.b2 == \at(rk->rk[r].c1.b2, Pre) && rk->rk[r].c1.b3 == \at(rk->rk[r].c1.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c2.b0 == \at(rk->rk[r].c2.b0, Pre) && rk->rk[r].c2.b1 == \at(rk->rk[r].c2.b1, Pre) && rk->rk[r].c2.b2 == \at(rk->rk[r].c2.b2, Pre) && rk->rk[r].c2.b3 == \at(rk->rk[r].c2.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c3.b0 == \at(rk->rk[r].c3.b0, Pre) && rk->rk[r].c3.b1 == \at(rk->rk[r].c3.b1, Pre) && rk->rk[r].c3.b2 == \at(rk->rk[r].c3.b2, Pre) && rk->rk[r].c3.b3 == \at(rk->rk[r].c3.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> rk->rk[r] == \at(rk->rk[r], Pre); */
  /*@ assert \forall integer k; 0 <= k < iv_len ==> iv[k] == \at(iv[k], Pre); */

  /*@ ghost
    uint32_t niv = (iv_len / 16U) + (((iv_len % 16U) != 0U) ? 1U : 0U);
    uint32_t gi;
    /@
      loop invariant 0 <= gi <= niv;
      loop invariant \forall gf128_t h_g, y_g;
        GHASH_Absorb{Pre}(h_g, y_g, iv, iv_len, gi) ==
        GHASH_Absorb{Here}(h_g, y_g, iv, iv_len, gi);
      loop assigns gi;
      loop variant niv - gi;
    @/
    for (gi = 0U; gi < niv; gi++) {
      /@ assert GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 0) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 0) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 1) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 1) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 2) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 2) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 3) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 3) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 4) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 4) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 5) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 5) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 6) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 6) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 7) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 7); @/
      /@ assert GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 8) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 8) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 9) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 9) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 10) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 10) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 11) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 11) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 12) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 12) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 13) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 13) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 14) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 14) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi * 16 + 15) == GHASH_PaddedByte{Here}(iv, iv_len, (integer)gi * 16 + 15); @/
      /@ assert GHASH_PaddedU64BE{Pre}(iv, iv_len, (integer)gi * 16) ==
                GHASH_PaddedU64BE{Here}(iv, iv_len, (integer)gi * 16); @/
      /@ assert GHASH_PaddedU64BE{Pre}(iv, iv_len, (integer)gi * 16 + 8) ==
                GHASH_PaddedU64BE{Here}(iv, iv_len, (integer)gi * 16 + 8); @/
      /@ assert \forall gf128_t h_g, y_g;
           GHASH_Absorb{Pre}(h_g, y_g, iv, iv_len, (integer)gi + 1) ==
           GHASH_Absorb{Here}(h_g, y_g, iv, iv_len, (integer)gi + 1); @/
    }
  */
  aes256_gcm_derive_j0_rk(rk, h_bytes, iv, iv_len, j0);
  rc = 0;
  (void)rc;
  /*@ assert \forall integer k; 0 <= k < 16 ==> h_bytes[k] == \at(h_bytes[k], AfterH); */
  /*@ assert GF128_LoadU64BE{AfterH}(h_bytes)     == GCM_HashSubkeyVal(k_struct).hi; */
  /*@ assert GF128_LoadU64BE{AfterH}(h_bytes + 8) == GCM_HashSubkeyVal(k_struct).lo; */
  /*@ assert \forall integer i; 0 <= i < 16 ==>
    j0[i] == GCM_J0_Byte{AfterH}(
      { GF128_SPEC_ZERO \with .hi = GF128_LoadU64BE{AfterH}(h_bytes),
                              .lo = GF128_LoadU64BE{AfterH}(h_bytes + 8) },
      iv, iv_len, i); */
  /*@ assert (integer)niv == GHASH_NumBlocks(iv_len); */
  /*@ assert \forall gf128_t h_g, y_g;
    GHASH_Absorb{Pre}(h_g, y_g, iv, iv_len, GHASH_NumBlocks(iv_len)) ==
    GHASH_Absorb{AfterH}(h_g, y_g, iv, iv_len, GHASH_NumBlocks(iv_len)); */
  /*@ assert \forall gf128_t h_g;
    \let y0 = GF128_Zero(h_g);
    GHASH_Absorb{Pre}(h_g, y0, iv, 0, 0) == y0 &&
    GHASH_Absorb{AfterH}(h_g, y0, iv, 0, 0) == y0; */
  /*@ assert \forall gf128_t h_g;
    \let y0 = GF128_Zero(h_g);
    \let y2p = GHASH_Absorb{Pre}(h_g, y0, iv, iv_len, GHASH_NumBlocks(iv_len));
    \let y2a = GHASH_Absorb{AfterH}(h_g, y0, iv, iv_len, GHASH_NumBlocks(iv_len));
    y2p == y2a; */
  /*@ assert \forall gf128_t h_g;
    GHASH_EvalH{Pre}(h_g, iv, 0, iv, iv_len) ==
    GHASH_EvalH{AfterH}(h_g, iv, 0, iv, iv_len); */
  /*@ assert \forall integer i; 0 <= i < 16 ==>
    j0[i] == GCM_J0_Byte{Pre}(GCM_HashSubkeyVal(k_struct), iv, iv_len, i); */
  /*@ assert AES256_BlockFromBytes{Here}(j0).c0 == GCM_KeyJ0BlockVal{Pre}(k_struct, iv, iv_len).c0; */
  /*@ assert AES256_BlockFromBytes{Here}(j0).c1 == GCM_KeyJ0BlockVal{Pre}(k_struct, iv, iv_len).c1; */
  /*@ assert AES256_BlockFromBytes{Here}(j0).c2 == GCM_KeyJ0BlockVal{Pre}(k_struct, iv, iv_len).c2; */
  /*@ assert AES256_BlockFromBytes{Here}(j0).c3 == GCM_KeyJ0BlockVal{Pre}(k_struct, iv, iv_len).c3; */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> rk->rk[r] == \at(rk->rk[r], AfterH); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> rk->rk[r] == \at(rk->rk[r], Pre); */
}

/*@
  requires \valid_read(rk);
  requires \forall aes256_block_t blk; AES256_EncryptRK(blk, rk) == AES256_Encrypt(blk, k_struct);
  requires \valid_read(j0 + (0 .. AES256_BLOCK_BYTES - 1));
  requires len <= GCM_MAX_PT_BYTES;
  requires len > 0 ==> \valid_read(in + (0 .. len - 1));
  requires len > 0 ==> \valid(out + (0 .. len - 1));
  requires len > 0 ==> \separated(rk, out + (0 .. len - 1));
  requires len > 0 ==> \separated(j0 + (0 .. AES256_BLOCK_BYTES - 1), out + (0 .. len - 1));
  requires len > 0 ==> (in == out || \separated(in + (0 .. len - 1), out + (0 .. len - 1)));
  terminates \true;
  exits \false;
  assigns out[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==>
    out[i] == GCM_GctrByteKey{Pre}(k_struct, GCM_Inc32Block(AES256_BlockFromBytes{Pre}(j0)), in, i);
  ensures \forall aes256_block_t blk; AES256_EncryptRK{Here}(blk, rk) == AES256_Encrypt(blk, k_struct);
*/
static void aes256_gcm_gctr_inc(aes256_key_t k_struct,
                                const aes256_rk_t *rk,
                                const uint8_t j0[16],
                                const uint8_t *in,
                                uint32_t len,
                                uint8_t *out) {
  uint8_t cb[AES256_BLOCK_BYTES];
  aes256_block_t j0_blk;
  aes256_block_t cb_blk;

  (void)k_struct;
  if (len == 0U) {
    return;
  }

  j0_blk = aes256_block_from_bytes(j0);
  gcm_inc32(j0, cb);
  /*@ assert cb[0]  == j0_blk.c0.b0 && cb[1]  == j0_blk.c0.b1 && cb[2]  == j0_blk.c0.b2 && cb[3]  == j0_blk.c0.b3; */
  /*@ assert cb[4]  == j0_blk.c1.b0 && cb[5]  == j0_blk.c1.b1 && cb[6]  == j0_blk.c1.b2 && cb[7]  == j0_blk.c1.b3; */
  /*@ assert cb[8]  == j0_blk.c2.b0 && cb[9]  == j0_blk.c2.b1 && cb[10] == j0_blk.c2.b2 && cb[11] == j0_blk.c2.b3; */
  cb_blk = aes256_block_from_bytes(cb);
  /*@ ghost ghost_gcm_inc32_eq(j0_blk, cb_blk); */
  (void)j0_blk;
  (void)cb_blk;
  /*@ ghost BeforeGctr: ; */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c0.b0 == \at(rk->rk[r].c0.b0, Pre) && rk->rk[r].c0.b1 == \at(rk->rk[r].c0.b1, Pre) && rk->rk[r].c0.b2 == \at(rk->rk[r].c0.b2, Pre) && rk->rk[r].c0.b3 == \at(rk->rk[r].c0.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c1.b0 == \at(rk->rk[r].c1.b0, Pre) && rk->rk[r].c1.b1 == \at(rk->rk[r].c1.b1, Pre) && rk->rk[r].c1.b2 == \at(rk->rk[r].c1.b2, Pre) && rk->rk[r].c1.b3 == \at(rk->rk[r].c1.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c2.b0 == \at(rk->rk[r].c2.b0, Pre) && rk->rk[r].c2.b1 == \at(rk->rk[r].c2.b1, Pre) && rk->rk[r].c2.b2 == \at(rk->rk[r].c2.b2, Pre) && rk->rk[r].c2.b3 == \at(rk->rk[r].c2.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c3.b0 == \at(rk->rk[r].c3.b0, Pre) && rk->rk[r].c3.b1 == \at(rk->rk[r].c3.b1, Pre) && rk->rk[r].c3.b2 == \at(rk->rk[r].c3.b2, Pre) && rk->rk[r].c3.b3 == \at(rk->rk[r].c3.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> rk->rk[r] == \at(rk->rk[r], Pre); */
  /*@ assert \forall integer k; 0 <= k < len ==> in[k] == \at(in[k], Pre); */
  /*@ assert AES256_BlockFromBytes{BeforeGctr}(&cb[0]) == GCM_Inc32Block(j0_blk); */
  aes256_gcm_gctr(rk, cb, in, len, out);
  /*@ assert \forall integer i; 0 <= i < len ==>
    out[i] == GCM_GctrByteRK{Pre}(rk, GCM_Inc32Block(j0_blk), in, i); */
  /*@ assert \forall integer i; 0 <= i < len ==>
    \let blk = GCM_Add32Block(GCM_Inc32Block(j0_blk), i / 16);
    AES256_EncryptRK{Pre}(blk, rk) == AES256_Encrypt(blk, k_struct); */
  /*@ assert \forall integer i; 0 <= i < len ==>
    GCM_GctrByteRK{Pre}(rk, GCM_Inc32Block(j0_blk), in, i) ==
    GCM_GctrByteKey{Pre}(k_struct, GCM_Inc32Block(j0_blk), in, i); */
  /*@ assert \forall integer i; 0 <= i < len ==>
    out[i] == GCM_GctrByteKey{Pre}(k_struct, GCM_Inc32Block(j0_blk), in, i); */
  aes256_secure_zero(cb, (size_t)AES256_BLOCK_BYTES);
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c0.b0 == \at(rk->rk[r].c0.b0, Pre) && rk->rk[r].c0.b1 == \at(rk->rk[r].c0.b1, Pre) && rk->rk[r].c0.b2 == \at(rk->rk[r].c0.b2, Pre) && rk->rk[r].c0.b3 == \at(rk->rk[r].c0.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c1.b0 == \at(rk->rk[r].c1.b0, Pre) && rk->rk[r].c1.b1 == \at(rk->rk[r].c1.b1, Pre) && rk->rk[r].c1.b2 == \at(rk->rk[r].c1.b2, Pre) && rk->rk[r].c1.b3 == \at(rk->rk[r].c1.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c2.b0 == \at(rk->rk[r].c2.b0, Pre) && rk->rk[r].c2.b1 == \at(rk->rk[r].c2.b1, Pre) && rk->rk[r].c2.b2 == \at(rk->rk[r].c2.b2, Pre) && rk->rk[r].c2.b3 == \at(rk->rk[r].c2.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c3.b0 == \at(rk->rk[r].c3.b0, Pre) && rk->rk[r].c3.b1 == \at(rk->rk[r].c3.b1, Pre) && rk->rk[r].c3.b2 == \at(rk->rk[r].c3.b2, Pre) && rk->rk[r].c3.b3 == \at(rk->rk[r].c3.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> rk->rk[r] == \at(rk->rk[r], Pre); */
}

/*@
  requires \valid_read(rk);
  requires \forall aes256_block_t blk; AES256_EncryptRK(blk, rk) == AES256_Encrypt(blk, k_struct);
  requires \valid_read(h_bytes + (0 .. AES256_BLOCK_BYTES - 1));
  requires \valid_read(j0 + (0 .. AES256_BLOCK_BYTES - 1));
  requires GF128_LoadU64BE(h_bytes)     == GCM_HashSubkeyVal(k_struct).hi;
  requires GF128_LoadU64BE(h_bytes + 8) == GCM_HashSubkeyVal(k_struct).lo;
  requires aad_len <= GCM_MAX_AAD_BYTES;
  requires ct_len  <= GCM_MAX_PT_BYTES;
  requires aad_len > 0 ==> \valid_read(aad + (0 .. aad_len - 1));
  requires ct_len  > 0 ==> \valid_read(ct  + (0 .. ct_len  - 1));
  requires \valid(tag + (0 .. GCM_TAG_BYTES - 1));
  requires \separated(tag + (0 .. GCM_TAG_BYTES - 1),
                      h_bytes + (0 .. AES256_BLOCK_BYTES - 1));
  requires \separated(tag + (0 .. GCM_TAG_BYTES - 1),
                      j0 + (0 .. AES256_BLOCK_BYTES - 1));
  requires \separated(tag + (0 .. GCM_TAG_BYTES - 1), rk);
  requires aad_len > 0 ==> \separated(tag + (0 .. GCM_TAG_BYTES - 1), aad + (0 .. aad_len - 1));
  requires ct_len  > 0 ==> \separated(tag + (0 .. GCM_TAG_BYTES - 1), ct  + (0 .. ct_len  - 1));
  terminates \true;
  exits \false;
  assigns tag[0 .. GCM_TAG_BYTES - 1];
  ensures \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    tag[i] == (uint8_t)(
      GF128_Byte(GHASH_EvalH{Pre}(GCM_HashSubkeyVal(k_struct), aad, aad_len, ct, ct_len), i) ^
      AES256_BlockByte(AES256_Encrypt(AES256_BlockFromBytes{Pre}(j0), k_struct), i));
  ensures \forall aes256_block_t blk; AES256_EncryptRK{Here}(blk, rk) == AES256_Encrypt(blk, k_struct);
*/
static void aes256_gcm_compute_tag(aes256_key_t k_struct,
                                   const aes256_rk_t *rk,
                                   const uint8_t h_bytes[16],
                                   const uint8_t j0[16],
                                   const uint8_t *aad, uint32_t aad_len,
                                   const uint8_t *ct,  uint32_t ct_len,
                                   uint8_t tag[16]) {
  uint8_t s_bytes[AES256_BLOCK_BYTES];
  aes256_block_t j0_blk = aes256_block_from_bytes(j0);
  /*@ ghost ghost_gcm_add32_zero(j0_blk); */

  (void)k_struct;
  (void)j0_blk;
  ghash_compute(h_bytes, aad, aad_len, ct, ct_len, s_bytes);
  /*@ ghost AfterTagGhash: ; */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c0.b0 == \at(rk->rk[r].c0.b0, Pre) && rk->rk[r].c0.b1 == \at(rk->rk[r].c0.b1, Pre) && rk->rk[r].c0.b2 == \at(rk->rk[r].c0.b2, Pre) && rk->rk[r].c0.b3 == \at(rk->rk[r].c0.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c1.b0 == \at(rk->rk[r].c1.b0, Pre) && rk->rk[r].c1.b1 == \at(rk->rk[r].c1.b1, Pre) && rk->rk[r].c1.b2 == \at(rk->rk[r].c1.b2, Pre) && rk->rk[r].c1.b3 == \at(rk->rk[r].c1.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c2.b0 == \at(rk->rk[r].c2.b0, Pre) && rk->rk[r].c2.b1 == \at(rk->rk[r].c2.b1, Pre) && rk->rk[r].c2.b2 == \at(rk->rk[r].c2.b2, Pre) && rk->rk[r].c2.b3 == \at(rk->rk[r].c2.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c3.b0 == \at(rk->rk[r].c3.b0, Pre) && rk->rk[r].c3.b1 == \at(rk->rk[r].c3.b1, Pre) && rk->rk[r].c3.b2 == \at(rk->rk[r].c3.b2, Pre) && rk->rk[r].c3.b3 == \at(rk->rk[r].c3.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> rk->rk[r] == \at(rk->rk[r], Pre); */
  /*@ assert \forall integer k; 0 <= k < 16 ==> j0[k] == \at(j0[k], Pre); */
  /*@ assert AES256_BlockFromBytes{AfterTagGhash}(j0) == j0_blk; */
  aes256_gcm_gctr(rk, j0, s_bytes, GCM_TAG_BYTES, tag);
  /*@ assert \forall integer i; 0 <= i < GCM_TAG_BYTES ==> (i / 16 == 0 && i % 16 == i); */
  /*@ assert \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    tag[i] == (uint8_t)(
      GF128_Byte(GHASH_Eval{Pre}(h_bytes, aad, aad_len, ct, ct_len), i) ^
      AES256_BlockByte(AES256_Encrypt(j0_blk, k_struct), i)); */
  aes256_secure_zero(s_bytes, (size_t)AES256_BLOCK_BYTES);
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c0.b0 == \at(rk->rk[r].c0.b0, Pre) && rk->rk[r].c0.b1 == \at(rk->rk[r].c0.b1, Pre) && rk->rk[r].c0.b2 == \at(rk->rk[r].c0.b2, Pre) && rk->rk[r].c0.b3 == \at(rk->rk[r].c0.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c1.b0 == \at(rk->rk[r].c1.b0, Pre) && rk->rk[r].c1.b1 == \at(rk->rk[r].c1.b1, Pre) && rk->rk[r].c1.b2 == \at(rk->rk[r].c1.b2, Pre) && rk->rk[r].c1.b3 == \at(rk->rk[r].c1.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c2.b0 == \at(rk->rk[r].c2.b0, Pre) && rk->rk[r].c2.b1 == \at(rk->rk[r].c2.b1, Pre) && rk->rk[r].c2.b2 == \at(rk->rk[r].c2.b2, Pre) && rk->rk[r].c2.b3 == \at(rk->rk[r].c2.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> (rk->rk[r].c3.b0 == \at(rk->rk[r].c3.b0, Pre) && rk->rk[r].c3.b1 == \at(rk->rk[r].c3.b1, Pre) && rk->rk[r].c3.b2 == \at(rk->rk[r].c3.b2, Pre) && rk->rk[r].c3.b3 == \at(rk->rk[r].c3.b3, Pre)); */
  /*@ assert \forall integer r; 0 <= r <= 14 ==> rk->rk[r] == \at(rk->rk[r], Pre); */
}

/* Pure zero-mutation helper to prove GHASH_Absorb frame preservation across
 * disjoint memory states using a tiny isolated WP context. */
/*@
  requires 1 <= iv_len <= GCM_MAX_IV_BYTES;
  requires aad_len <= GCM_MAX_AAD_BYTES;
  requires pt_len  <= GCM_MAX_PT_BYTES;
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv + (0 .. iv_len - 1));
  requires aad_len > 0 ==> \valid_read(aad + (0 .. aad_len - 1));
  requires pt_len  > 0 ==> \valid_read(pt  + (0 .. pt_len  - 1));
  requires pt_len  > 0 ==> \valid(ct + (0 .. pt_len - 1));
  requires \valid(tag + (0 .. GCM_TAG_BYTES - 1));
  requires \separated(key + (0 .. AES256_KEY_BYTES - 1), tag + (0 .. GCM_TAG_BYTES - 1));
  requires \separated(iv + (0 .. iv_len - 1), tag + (0 .. GCM_TAG_BYTES - 1));
  requires aad_len > 0 ==> \separated(aad + (0 .. aad_len - 1), tag + (0 .. GCM_TAG_BYTES - 1));
  requires pt_len  > 0 ==> \separated(pt  + (0 .. pt_len  - 1), tag + (0 .. GCM_TAG_BYTES - 1));
  requires pt_len  > 0 ==> \separated(ct + (0 .. pt_len - 1), key + (0 .. AES256_KEY_BYTES - 1), tag + (0 .. GCM_TAG_BYTES - 1));
  requires pt_len  > 0 ==> (ct == pt || \separated(ct + (0 .. pt_len - 1), pt + (0 .. pt_len - 1)));
  requires pt_len  > 0 ==> \separated(ct + (0 .. pt_len - 1), iv + (0 .. iv_len - 1));
  requires (pt_len > 0 && aad_len > 0) ==> \separated(ct + (0 .. pt_len - 1), aad + (0 .. aad_len - 1));
  terminates \true;
  exits \false;
  assigns ct[0 .. (pt_len > 0 ? (integer)pt_len - 1 : -1)],
          tag[0 .. GCM_TAG_BYTES - 1];
  ensures \let k_val = AES256_KeyFromBytes{Pre}(key);
          \let j0    = GCM_KeyJ0Block{Pre}(key, iv, iv_len);
          \forall integer i; 0 <= i < pt_len ==>
            ct[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), pt, i);
  ensures \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
            tag[i] == GCM_TagByte{Pre, Pre, Here}(key, iv, iv_len, aad, aad_len, ct, pt_len, i);
*/
static void aes256_gcm_seal_core(const uint8_t key[32],
                                 const uint8_t *iv, uint32_t iv_len,
                                 const uint8_t *aad, uint32_t aad_len,
                                 const uint8_t *pt, uint32_t pt_len,
                                 uint8_t *ct, uint8_t tag[16]) {
  aes256_rk_t rk;
  uint8_t h_bytes[AES256_BLOCK_BYTES];
  uint8_t j0[AES256_BLOCK_BYTES];
  aes256_key_t k_struct = aes256_key_from_bytes(key);

  aes256_gcm_expand_key(key, &rk);
  /*@ ghost AfterExp: ; */
  /*@ assert \forall integer k; 0 <= k < iv_len  ==> iv[k]  == \at(iv[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < aad_len ==> aad[k] == \at(aad[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < pt_len  ==> pt[k]  == \at(pt[k], Pre); */
  /*@ ghost
    uint32_t niv_e = (iv_len / 16U) + (((iv_len % 16U) != 0U) ? 1U : 0U);
    uint32_t gi_e;
    /@
      loop invariant 0 <= gi_e <= niv_e;
      loop invariant \forall gf128_t h_g, y_g;
        GHASH_Absorb{Pre}(h_g, y_g, iv, iv_len, gi_e) ==
        GHASH_Absorb{AfterExp}(h_g, y_g, iv, iv_len, gi_e);
      loop assigns gi_e;
      loop variant niv_e - gi_e;
    @/
    for (gi_e = 0U; gi_e < niv_e; gi_e++) {
      /@ assert GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 0) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 0) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 1) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 1) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 2) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 2) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 3) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 3) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 4) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 4) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 5) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 5) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 6) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 6) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 7) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 7); @/
      /@ assert GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 8) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 8) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 9) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 9) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 10) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 10) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 11) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 11) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 12) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 12) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 13) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 13) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 14) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 14) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_e * 16 + 15) == GHASH_PaddedByte{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 15); @/
      /@ assert GHASH_PaddedU64BE{Pre}(iv, iv_len, (integer)gi_e * 16) ==
                GHASH_PaddedU64BE{AfterExp}(iv, iv_len, (integer)gi_e * 16); @/
      /@ assert GHASH_PaddedU64BE{Pre}(iv, iv_len, (integer)gi_e * 16 + 8) ==
                GHASH_PaddedU64BE{AfterExp}(iv, iv_len, (integer)gi_e * 16 + 8); @/
      /@ assert \forall gf128_t h_g, y_g;
           GHASH_Absorb{Pre}(h_g, y_g, iv, iv_len, (integer)gi_e + 1) ==
           GHASH_Absorb{AfterExp}(h_g, y_g, iv, iv_len, (integer)gi_e + 1); @/
    }
  */
  /*@ assert (integer)niv_e == GHASH_NumBlocks(iv_len); */
  /*@ assert \let h_gf = GCM_HashSubkeyVal(k_struct); \let y0 = GF128_Zero(h_gf); GHASH_Absorb{Pre}(h_gf, y0, iv, 0, 0) == y0 && GHASH_Absorb{AfterExp}(h_gf, y0, iv, 0, 0) == y0; */
  /*@ assert \let h_gf = GCM_HashSubkeyVal(k_struct); GHASH_EvalH{Pre}(h_gf, iv, 0, iv, iv_len) == GHASH_EvalH{AfterExp}(h_gf, iv, 0, iv, iv_len); */
  /*@ assert \forall integer i; 0 <= i < 16 ==>
    GCM_J0_Byte{AfterExp}(GCM_HashSubkeyVal(k_struct), iv, iv_len, i) ==
    GCM_J0_Byte{Pre}(GCM_HashSubkeyVal(k_struct), iv, iv_len, i); */
  /*@ assert GCM_KeyJ0BlockVal{AfterExp}(k_struct, iv, iv_len).c0 == GCM_KeyJ0Block{Pre}(key, iv, iv_len).c0; */
  /*@ assert GCM_KeyJ0BlockVal{AfterExp}(k_struct, iv, iv_len).c1 == GCM_KeyJ0Block{Pre}(key, iv, iv_len).c1; */
  /*@ assert GCM_KeyJ0BlockVal{AfterExp}(k_struct, iv, iv_len).c2 == GCM_KeyJ0Block{Pre}(key, iv, iv_len).c2; */
  /*@ assert GCM_KeyJ0BlockVal{AfterExp}(k_struct, iv, iv_len).c3 == GCM_KeyJ0Block{Pre}(key, iv, iv_len).c3; */
  /*@ assert GCM_KeyJ0BlockVal{AfterExp}(k_struct, iv, iv_len) == GCM_KeyJ0Block{Pre}(key, iv, iv_len); */
  aes256_gcm_init_h_j0(k_struct, &rk, iv, iv_len, h_bytes, j0);
  /*@ ghost AfterInit: ; */
  /*@ assert \forall integer k; 0 <= k < aad_len ==> aad[k] == \at(aad[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < pt_len  ==> pt[k]  == \at(pt[k], Pre); */
  /*@ assert AES256_BlockFromBytes{AfterInit}(&j0[0]) == GCM_KeyJ0Block{Pre}(key, iv, iv_len); */
  aes256_gcm_gctr_inc(k_struct, &rk, j0, pt, pt_len, ct);
  /*@ ghost BeforeTag: ; */
  /*@ assert \forall integer k; 0 <= k < 16 ==> h_bytes[k] == \at(h_bytes[k], AfterInit); */
  /*@ assert \forall integer k; 0 <= k < 16 ==> j0[k] == \at(j0[k], AfterInit); */
  /*@ assert AES256_BlockFromBytes{BeforeTag}(&j0[0]) == AES256_BlockFromBytes{AfterInit}(&j0[0]); */
  /*@ assert AES256_BlockFromBytes{BeforeTag}(&j0[0]) == GCM_KeyJ0Block{Pre}(key, iv, iv_len); */
  /*@ assert GF128_LoadU64BE{BeforeTag}(&h_bytes[0]) == GF128_LoadU64BE{AfterInit}(&h_bytes[0]); */
  /*@ assert GF128_LoadU64BE{BeforeTag}(&h_bytes[8]) == GF128_LoadU64BE{AfterInit}(&h_bytes[8]); */
  /*@ assert GF128_LoadU64BE{BeforeTag}(&h_bytes[0]) == GCM_HashSubkeyVal(k_struct).hi; */
  /*@ assert GF128_LoadU64BE{BeforeTag}(&h_bytes[8]) == GCM_HashSubkeyVal(k_struct).lo; */
  /*@ assert \forall integer k; 0 <= k < aad_len ==> aad[k] == \at(aad[k], Pre); */
  /*@ ghost
    uint32_t na_s = (aad_len / 16U) + (((aad_len % 16U) != 0U) ? 1U : 0U);
    uint32_t gi_a;
    /@
      loop invariant 0 <= gi_a <= na_s;
      loop invariant \forall gf128_t h_g, y_g;
        GHASH_Absorb{Pre}(h_g, y_g, aad, aad_len, gi_a) ==
        GHASH_Absorb{BeforeTag}(h_g, y_g, aad, aad_len, gi_a);
      loop assigns gi_a;
      loop variant na_s - gi_a;
    @/
    for (gi_a = 0U; gi_a < na_s; gi_a++) {
      /@ assert GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 0) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 0) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 1) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 1) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 2) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 2) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 3) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 3) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 4) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 4) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 5) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 5) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 6) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 6) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 7) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 7); @/
      /@ assert GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 8) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 8) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 9) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 9) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 10) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 10) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 11) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 11) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 12) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 12) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 13) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 13) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 14) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 14) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_a * 16 + 15) == GHASH_PaddedByte{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 15); @/
      /@ assert GHASH_PaddedU64BE{Pre}(aad, aad_len, (integer)gi_a * 16) ==
                GHASH_PaddedU64BE{BeforeTag}(aad, aad_len, (integer)gi_a * 16); @/
      /@ assert GHASH_PaddedU64BE{Pre}(aad, aad_len, (integer)gi_a * 16 + 8) ==
                GHASH_PaddedU64BE{BeforeTag}(aad, aad_len, (integer)gi_a * 16 + 8); @/
      /@ assert \forall gf128_t h_g, y_g;
           GHASH_Absorb{Pre}(h_g, y_g, aad, aad_len, (integer)gi_a + 1) ==
           GHASH_Absorb{BeforeTag}(h_g, y_g, aad, aad_len, (integer)gi_a + 1); @/
    }
  */
  /*@ assert (integer)na_s == GHASH_NumBlocks(aad_len); */
  aes256_gcm_compute_tag(k_struct, &rk, h_bytes, j0, aad, aad_len, ct, pt_len, tag);
  /*@ ghost AfterTag: ; */
  /*@ assert \forall integer k; 0 <= k < pt_len ==> ct[k] == \at(ct[k], BeforeTag); */
  /*@ assert \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    tag[i] == (uint8_t)(
      GF128_Byte(GHASH_EvalH{BeforeTag}(GCM_HashSubkeyVal(k_struct), aad, aad_len, ct, pt_len), i) ^
      AES256_BlockByte(AES256_Encrypt(AES256_BlockFromBytes{BeforeTag}(&j0[0]), k_struct), i)); */
  /*@ assert \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    tag[i] == GCM_TagByte{Pre, BeforeTag, BeforeTag}(key, iv, iv_len, aad, aad_len, ct, pt_len, i); */
  aes256_secure_zero(h_bytes, (size_t)AES256_BLOCK_BYTES);
  /*@ assert \forall integer k; 0 <= k < pt_len ==> ct[k] == \at(ct[k], BeforeTag); */
  /*@ assert \forall integer k; 0 <= k < GCM_TAG_BYTES ==> tag[k] == \at(tag[k], AfterTag); */
  aes256_secure_zero(j0, (size_t)AES256_BLOCK_BYTES);
  /*@ assert \forall integer k; 0 <= k < pt_len ==> ct[k] == \at(ct[k], BeforeTag); */
  /*@ assert \forall integer k; 0 <= k < GCM_TAG_BYTES ==> tag[k] == \at(tag[k], AfterTag); */
  aes256_rk_zero(&rk);
  /*@ assert \forall integer k; 0 <= k < pt_len ==> ct[k] == \at(ct[k], BeforeTag); */
  /*@ assert \forall integer k; 0 <= k < GCM_TAG_BYTES ==> tag[k] == \at(tag[k], AfterTag); */
  /*@ ghost
    uint32_t nc_s2 = (pt_len / 16U) + (((pt_len % 16U) != 0U) ? 1U : 0U);
    uint32_t gi_c2;
    /@
      loop invariant 0 <= gi_c2 <= nc_s2;
      loop invariant \forall gf128_t h_g, y_g;
        GHASH_Absorb{BeforeTag}(h_g, y_g, ct, pt_len, gi_c2) ==
        GHASH_Absorb{Here}(h_g, y_g, ct, pt_len, gi_c2);
      loop assigns gi_c2;
      loop variant nc_s2 - gi_c2;
    @/
    for (gi_c2 = 0U; gi_c2 < nc_s2; gi_c2++) {
      /@ assert GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 0) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 0) && GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 1) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 1) && GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 2) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 2) && GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 3) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 3) && GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 4) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 4) && GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 5) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 5) && GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 6) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 6) && GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 7) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 7); @/
      /@ assert GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 8) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 8) && GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 9) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 9) && GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 10) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 10) && GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 11) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 11) && GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 12) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 12) && GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 13) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 13) && GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 14) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 14) && GHASH_PaddedByte{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 15) == GHASH_PaddedByte{Here}(ct, pt_len, (integer)gi_c2 * 16 + 15); @/
      /@ assert GHASH_PaddedU64BE{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16) ==
                GHASH_PaddedU64BE{Here}(ct, pt_len, (integer)gi_c2 * 16); @/
      /@ assert GHASH_PaddedU64BE{BeforeTag}(ct, pt_len, (integer)gi_c2 * 16 + 8) ==
                GHASH_PaddedU64BE{Here}(ct, pt_len, (integer)gi_c2 * 16 + 8); @/
      /@ assert \forall gf128_t h_g, y_g;
           GHASH_Absorb{BeforeTag}(h_g, y_g, ct, pt_len, (integer)gi_c2 + 1) ==
           GHASH_Absorb{Here}(h_g, y_g, ct, pt_len, (integer)gi_c2 + 1); @/
    }
  */
  /*@ assert (integer)nc_s2 == GHASH_NumBlocks(pt_len); */
  /*@ assert \let h_gf = GCM_HashSubkeyVal(k_struct);
    \let y0 = GF128_Zero(h_gf);
    \let y1p = GHASH_Absorb{Pre}(h_gf, y0, aad, aad_len, GHASH_NumBlocks(aad_len));
    \let y1b = GHASH_Absorb{BeforeTag}(h_gf, y0, aad, aad_len, GHASH_NumBlocks(aad_len));
    y1p == y1b &&
    GHASH_Absorb{BeforeTag}(h_gf, y1b, ct, pt_len, GHASH_NumBlocks(pt_len)) ==
    GHASH_Absorb{Here}(h_gf, y1p, ct, pt_len, GHASH_NumBlocks(pt_len)); */
  /*@ assert \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    tag[i] == GCM_TagByte{Pre, Pre, Here}(key, iv, iv_len, aad, aad_len, ct, pt_len, i); */
  /*@ assert \forall integer i; 0 <= i < pt_len ==>
    ct[i] == GCM_GctrByteKey{Pre}(AES256_KeyFromBytes{Pre}(key), GCM_Inc32Block(GCM_KeyJ0Block{Pre}(key, iv, iv_len)), pt, i); */
}

int aes256_gcm_seal(const uint8_t key[32],
                    const uint8_t *iv,
                    uint32_t iv_len,
                    const uint8_t *aad,
                    uint32_t aad_len,
                    const uint8_t *pt,
                    uint32_t pt_len,
                    uint8_t *ct,
                    uint8_t tag[16]) {
  if (iv_len == 0U || iv_len > GCM_MAX_IV_BYTES ||
      aad_len > GCM_MAX_AAD_BYTES || pt_len > GCM_MAX_PT_BYTES) {
    aes256_secure_zero(tag, (size_t)GCM_TAG_BYTES);
    if (pt_len > 0U && pt_len <= GCM_MAX_PT_BYTES) {
      aes256_secure_zero(ct, (size_t)pt_len);
    }
    return -1;
  }

  aes256_gcm_seal_core(key, iv, iv_len, aad, aad_len, pt, pt_len, ct, tag);
  return 0;
}

int aes256_gcm_open(const uint8_t key[32],
                    const uint8_t *iv,
                    uint32_t iv_len,
                    const uint8_t *aad,
                    uint32_t aad_len,
                    const uint8_t *ct,
                    uint32_t ct_len,
                    const uint8_t tag[16],
                    uint8_t *pt) {
  aes256_rk_t rk;
  uint8_t h_bytes[AES256_BLOCK_BYTES];
  uint8_t j0[AES256_BLOCK_BYTES];
  uint8_t expected_tag[GCM_TAG_BYTES];
  aes256_key_t k_struct;
  int tag_ok;

  if (iv_len == 0U || iv_len > GCM_MAX_IV_BYTES ||
      aad_len > GCM_MAX_AAD_BYTES || ct_len > GCM_MAX_PT_BYTES) {
    if (ct_len > 0U && ct_len <= GCM_MAX_PT_BYTES) {
      aes256_secure_zero(pt, (size_t)ct_len);
    }
    return -1;
  }

  k_struct = aes256_key_from_bytes(key);
  aes256_gcm_expand_key(key, &rk);
  /*@ ghost AfterOpenExp: ; */
  /*@ assert \forall integer k; 0 <= k < iv_len  ==> iv[k]  == \at(iv[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < aad_len ==> aad[k] == \at(aad[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < ct_len  ==> ct[k]  == \at(ct[k], Pre); */
  /*@ ghost
    uint32_t niv_o = (iv_len / 16U) + (((iv_len % 16U) != 0U) ? 1U : 0U);
    uint32_t gi_oe;
    /@
      loop invariant 0 <= gi_oe <= niv_o;
      loop invariant \forall gf128_t h_g, y_g;
        GHASH_Absorb{Pre}(h_g, y_g, iv, iv_len, gi_oe) ==
        GHASH_Absorb{AfterOpenExp}(h_g, y_g, iv, iv_len, gi_oe);
      loop assigns gi_oe;
      loop variant niv_o - gi_oe;
    @/
    for (gi_oe = 0U; gi_oe < niv_o; gi_oe++) {
      /@ assert GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 0) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 0) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 1) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 1) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 2) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 2) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 3) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 3) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 4) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 4) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 5) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 5) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 6) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 6) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 7) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 7); @/
      /@ assert GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 8) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 8) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 9) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 9) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 10) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 10) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 11) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 11) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 12) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 12) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 13) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 13) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 14) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 14) && GHASH_PaddedByte{Pre}(iv, iv_len, (integer)gi_oe * 16 + 15) == GHASH_PaddedByte{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 15); @/
      /@ assert GHASH_PaddedU64BE{Pre}(iv, iv_len, (integer)gi_oe * 16) ==
                GHASH_PaddedU64BE{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16); @/
      /@ assert GHASH_PaddedU64BE{Pre}(iv, iv_len, (integer)gi_oe * 16 + 8) ==
                GHASH_PaddedU64BE{AfterOpenExp}(iv, iv_len, (integer)gi_oe * 16 + 8); @/
      /@ assert \forall gf128_t h_g, y_g;
           GHASH_Absorb{Pre}(h_g, y_g, iv, iv_len, (integer)gi_oe + 1) ==
           GHASH_Absorb{AfterOpenExp}(h_g, y_g, iv, iv_len, (integer)gi_oe + 1); @/
    }
  */
  /*@ assert (integer)niv_o == GHASH_NumBlocks(iv_len); */
  /*@ assert \let h_gf = GCM_HashSubkeyVal(k_struct); \let y0 = GF128_Zero(h_gf); GHASH_Absorb{Pre}(h_gf, y0, iv, 0, 0) == y0 && GHASH_Absorb{AfterOpenExp}(h_gf, y0, iv, 0, 0) == y0; */
  /*@ assert \let h_gf = GCM_HashSubkeyVal(k_struct); GHASH_EvalH{Pre}(h_gf, iv, 0, iv, iv_len) == GHASH_EvalH{AfterOpenExp}(h_gf, iv, 0, iv, iv_len); */
  /*@ assert \forall integer i; 0 <= i < 16 ==>
    GCM_J0_Byte{AfterOpenExp}(GCM_HashSubkeyVal(k_struct), iv, iv_len, i) ==
    GCM_J0_Byte{Pre}(GCM_HashSubkeyVal(k_struct), iv, iv_len, i); */
  /*@ assert GCM_KeyJ0BlockVal{AfterOpenExp}(k_struct, iv, iv_len).c0 == GCM_KeyJ0Block{Pre}(key, iv, iv_len).c0; */
  /*@ assert GCM_KeyJ0BlockVal{AfterOpenExp}(k_struct, iv, iv_len).c1 == GCM_KeyJ0Block{Pre}(key, iv, iv_len).c1; */
  /*@ assert GCM_KeyJ0BlockVal{AfterOpenExp}(k_struct, iv, iv_len).c2 == GCM_KeyJ0Block{Pre}(key, iv, iv_len).c2; */
  /*@ assert GCM_KeyJ0BlockVal{AfterOpenExp}(k_struct, iv, iv_len).c3 == GCM_KeyJ0Block{Pre}(key, iv, iv_len).c3; */
  /*@ assert GCM_KeyJ0BlockVal{AfterOpenExp}(k_struct, iv, iv_len) == GCM_KeyJ0Block{Pre}(key, iv, iv_len); */
  aes256_gcm_init_h_j0(k_struct, &rk, iv, iv_len, h_bytes, j0);
  /*@ ghost BeforeOpenTag: ; */
  /*@ assert \forall integer k; 0 <= k < aad_len ==> aad[k] == \at(aad[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < ct_len  ==> ct[k]  == \at(ct[k], Pre); */
  /*@ ghost
    uint32_t na_o = (aad_len / 16U) + (((aad_len % 16U) != 0U) ? 1U : 0U);
    uint32_t gi_oa;
    /@
      loop invariant 0 <= gi_oa <= na_o;
      loop invariant \forall gf128_t h_g, y_g;
        GHASH_Absorb{Pre}(h_g, y_g, aad, aad_len, gi_oa) ==
        GHASH_Absorb{BeforeOpenTag}(h_g, y_g, aad, aad_len, gi_oa);
      loop assigns gi_oa;
      loop variant na_o - gi_oa;
    @/
    for (gi_oa = 0U; gi_oa < na_o; gi_oa++) {
      /@ assert GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 0) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 0) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 1) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 1) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 2) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 2) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 3) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 3) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 4) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 4) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 5) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 5) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 6) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 6) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 7) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 7); @/
      /@ assert GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 8) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 8) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 9) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 9) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 10) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 10) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 11) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 11) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 12) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 12) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 13) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 13) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 14) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 14) && GHASH_PaddedByte{Pre}(aad, aad_len, (integer)gi_oa * 16 + 15) == GHASH_PaddedByte{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 15); @/
      /@ assert GHASH_PaddedU64BE{Pre}(aad, aad_len, (integer)gi_oa * 16) ==
                GHASH_PaddedU64BE{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16); @/
      /@ assert GHASH_PaddedU64BE{Pre}(aad, aad_len, (integer)gi_oa * 16 + 8) ==
                GHASH_PaddedU64BE{BeforeOpenTag}(aad, aad_len, (integer)gi_oa * 16 + 8); @/
      /@ assert \forall gf128_t h_g, y_g;
           GHASH_Absorb{Pre}(h_g, y_g, aad, aad_len, (integer)gi_oa + 1) ==
           GHASH_Absorb{BeforeOpenTag}(h_g, y_g, aad, aad_len, (integer)gi_oa + 1); @/
    }
  */
  /*@ assert (integer)na_o == GHASH_NumBlocks(aad_len); */
  /*@ ghost
    uint32_t nc_o = (ct_len / 16U) + (((ct_len % 16U) != 0U) ? 1U : 0U);
    uint32_t gi_oc;
    /@
      loop invariant 0 <= gi_oc <= nc_o;
      loop invariant \forall gf128_t h_g, y_g;
        GHASH_Absorb{Pre}(h_g, y_g, ct, ct_len, gi_oc) ==
        GHASH_Absorb{BeforeOpenTag}(h_g, y_g, ct, ct_len, gi_oc);
      loop assigns gi_oc;
      loop variant nc_o - gi_oc;
    @/
    for (gi_oc = 0U; gi_oc < nc_o; gi_oc++) {
      /@ assert GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 0) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 0) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 1) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 1) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 2) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 2) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 3) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 3) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 4) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 4) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 5) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 5) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 6) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 6) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 7) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 7); @/
      /@ assert GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 8) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 8) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 9) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 9) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 10) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 10) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 11) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 11) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 12) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 12) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 13) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 13) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 14) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 14) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi_oc * 16 + 15) == GHASH_PaddedByte{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 15); @/
      /@ assert GHASH_PaddedU64BE{Pre}(ct, ct_len, (integer)gi_oc * 16) ==
                GHASH_PaddedU64BE{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16); @/
      /@ assert GHASH_PaddedU64BE{Pre}(ct, ct_len, (integer)gi_oc * 16 + 8) ==
                GHASH_PaddedU64BE{BeforeOpenTag}(ct, ct_len, (integer)gi_oc * 16 + 8); @/
      /@ assert \forall gf128_t h_g, y_g;
           GHASH_Absorb{Pre}(h_g, y_g, ct, ct_len, (integer)gi_oc + 1) ==
           GHASH_Absorb{BeforeOpenTag}(h_g, y_g, ct, ct_len, (integer)gi_oc + 1); @/
    }
  */
  /*@ assert (integer)nc_o == GHASH_NumBlocks(ct_len); */
  /* Authenticate ciphertext BEFORE any decryption into pt (fail-closed) */
  aes256_gcm_compute_tag(k_struct, &rk, h_bytes, j0, aad, aad_len, ct, ct_len, expected_tag);
  /*@ assert \let h_gf = GCM_HashSubkeyVal(k_struct);
    \let y0 = GF128_Zero(h_gf);
    \let y1p = GHASH_Absorb{Pre}(h_gf, y0, aad, aad_len, GHASH_NumBlocks(aad_len));
    \let y1b = GHASH_Absorb{BeforeOpenTag}(h_gf, y0, aad, aad_len, GHASH_NumBlocks(aad_len));
    y1p == y1b &&
    GHASH_Absorb{Pre}(h_gf, y1p, ct, ct_len, GHASH_NumBlocks(ct_len)) ==
    GHASH_Absorb{BeforeOpenTag}(h_gf, y1b, ct, ct_len, GHASH_NumBlocks(ct_len)); */
  /*@ assert GHASH_EvalH{BeforeOpenTag}(GCM_HashSubkeyVal(k_struct), aad, aad_len, ct, ct_len) ==
             GHASH_EvalH{Pre}(GCM_HashSubkeyVal(k_struct), aad, aad_len, ct, ct_len); */
  /*@ assert \forall integer i; 0 <= i < 16 ==>
    expected_tag[i] == GCM_TagByte{Pre, Pre, Pre}(key, iv, iv_len, aad, aad_len, ct, ct_len, i); */

  /*@ assert \forall integer k; 0 <= k < GCM_TAG_BYTES ==> tag[k] == \at(tag[k], Pre); */
  tag_ok = aes256_ct_memeq(expected_tag, tag, (size_t)GCM_TAG_BYTES);
  /*@ assert (tag_ok == 1) <==> (\forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    \at(tag[i], Pre) == GCM_TagByte{Pre, Pre, Pre}(key, iv, iv_len, aad, aad_len, ct, ct_len, i)); */
  if (tag_ok != 1) {
    aes256_secure_zero(h_bytes, (size_t)AES256_BLOCK_BYTES);
    aes256_secure_zero(j0, (size_t)AES256_BLOCK_BYTES);
    aes256_secure_zero(expected_tag, (size_t)GCM_TAG_BYTES);
    aes256_rk_zero(&rk);
    if (ct_len > 0U) {
      aes256_secure_zero(pt, (size_t)ct_len);
    }
    return -1;
  }

  /*@ assert AES256_BlockFromBytes{Here}(&j0[0]) == GCM_KeyJ0Block{Pre}(key, iv, iv_len); */
  /*@ assert \forall integer k; 0 <= k < ct_len ==> ct[k] == \at(ct[k], Pre); */
  aes256_gcm_gctr_inc(k_struct, &rk, j0, ct, ct_len, pt);
  /*@ ghost AfterOpenGctr: ; */
  /*@ assert \forall integer i; 0 <= i < ct_len ==>
    pt[i] == GCM_GctrByteKey{Pre}(AES256_KeyFromBytes{Pre}(key), GCM_Inc32Block(GCM_KeyJ0Block{Pre}(key, iv, iv_len)), ct, i); */
  aes256_secure_zero(h_bytes, (size_t)AES256_BLOCK_BYTES);
  /*@ assert \forall integer k; 0 <= k < ct_len ==> pt[k] == \at(pt[k], AfterOpenGctr); */
  aes256_secure_zero(j0, (size_t)AES256_BLOCK_BYTES);
  /*@ assert \forall integer k; 0 <= k < ct_len ==> pt[k] == \at(pt[k], AfterOpenGctr); */
  aes256_secure_zero(expected_tag, (size_t)GCM_TAG_BYTES);
  /*@ assert \forall integer k; 0 <= k < ct_len ==> pt[k] == \at(pt[k], AfterOpenGctr); */
  aes256_rk_zero(&rk);
  /*@ assert \forall integer k; 0 <= k < ct_len ==> pt[k] == \at(pt[k], AfterOpenGctr); */
  /*@ assert \forall integer i; 0 <= i < ct_len ==>
    pt[i] == GCM_GctrByteKey{Pre}(AES256_KeyFromBytes{Pre}(key), GCM_Inc32Block(GCM_KeyJ0Block{Pre}(key, iv, iv_len)), ct, i); */
  return 0;
}
