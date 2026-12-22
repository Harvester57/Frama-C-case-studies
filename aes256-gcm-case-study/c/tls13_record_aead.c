/*
 * tls13_record_aead.c -- Pure ISO C99 implementation of Layer 4:
 * IETF RFC 8446 Section 5.2 / 5.3 / 5.4 TLS 1.3 record protection
 * (TLS_AES_256_GCM_SHA384, 0x1302).
 *
 * Constant-time padding removal (fixed-iteration branchless backward scan +
 * fixed-bound branchless copy/zeroization over 0 .. inner_len - 1), exact
 * RFC 8446 Section 5.2 length limits (TLSInnerPlaintext <= 16385,
 * TLSPlaintext <= 16384, TLSCiphertext <= 16640), and DSE-resistant zeroization.
 *
 * Verified against closed, zero-axiom ACSL specification in
 * tls13_record_aead_spec.h.
 */
#include "tls13_record_aead_spec.h"

/* ============================================================================
 * Branchless Constant-Time Helpers for Padding Scan & Masked Copy
 * ============================================================================ */

/*@
  requires b <= 255U;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == ((b != 0U) ? 1U : 0U);
*/
static uint32_t tls13_ct_is_nonzero_u8(uint32_t b) {
  uint32_t neg = 0U - b;
  /*@ assert b == 0U ==> neg == 0U; */
  /*@ assert 1U <= b <= 255U ==> neg == 4294967296 - b; */
  return neg >> 31U;
}

/*@
  requires cond == 0U || cond == 1U;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == ((cond != 0U) ? when_one : when_zero);
*/
static uint32_t tls13_ct_select_u32(uint32_t cond, uint32_t when_one, uint32_t when_zero) {
  uint32_t mask = 0U - cond;
  /*@ assert cond == 0U ==> mask == 0U; */
  /*@ assert cond == 1U ==> mask == 0xFFFFFFFFU; */
  return (when_zero & (~mask)) | (when_one & mask);
}

/*@
  requires a <= TLS13_MAX_INNER_PLAINTEXT_BYTES;
  requires b <= TLS13_MAX_INNER_PLAINTEXT_BYTES;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == ((a < b) ? 1U : 0U);
*/
static uint32_t tls13_ct_lt_u32(uint32_t a, uint32_t b) {
  uint32_t diff = a - b;
  /*@ assert a < b  ==> diff == 4294967296 + (integer)a - (integer)b; */
  /*@ assert a >= b ==> diff == (integer)a - (integer)b; */
  return diff >> 31U;
}

/*@
  requires bit == 0U || bit == 1U;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == ((bit != 0U) ? val : (uint8_t)0);
*/
static uint8_t tls13_ct_mask_u8(uint32_t bit, uint8_t val) {
  uint8_t mask = (uint8_t)((0U - bit) & 0xFFU);
  /*@ assert bit == 0U ==> mask == 0U; */
  /*@ assert bit == 1U ==> mask == 0xFFU; */
  return (uint8_t)(val & mask);
}

/*@
  requires a == 0U || a == 1U;
  requires b == 0U || b == 1U;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == ((a == 1U && b == 1U) ? 1U : 0U);
*/
static uint32_t tls13_ct_and1(uint32_t a, uint32_t b) {
  return a & b;
}

/*@
  requires a == 0U || a == 1U;
  requires b == 0U || b == 1U;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == ((a == 1U || b == 1U) ? 1U : 0U);
*/
static uint32_t tls13_ct_or1(uint32_t a, uint32_t b) {
  return a | b;
}

/*@
  requires content_len <= TLS13_MAX_PLAINTEXT_BYTES;
  requires pad_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES - 1 - content_len;
  requires content_len > 0 ==> \valid_read(content + (0 .. content_len - 1));
  requires \valid(inner + (0 .. TLS13_MAX_INNER_PLAINTEXT_BYTES - 1));
  requires content_len > 0 ==>
    \separated(content + (0 .. content_len - 1),
               inner + (0 .. TLS13_MAX_INNER_PLAINTEXT_BYTES - 1));
  terminates \true;
  exits \false;
  assigns inner[0 .. TLS13_MAX_INNER_PLAINTEXT_BYTES - 1];
  ensures \forall integer k; 0 <= k < content_len + 1 + pad_len ==>
    inner[k] == TLS13_InnerByte{Pre}(content, content_len, content_type, k);
*/
static void tls13_build_inner(const uint8_t *content,
                              uint32_t content_len,
                              uint8_t content_type,
                              uint32_t pad_len,
                              uint8_t inner[TLS13_MAX_INNER_PLAINTEXT_BYTES]) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= content_len;
    loop invariant \forall integer k; 0 <= k < i ==> inner[k] == content[k];
    loop assigns i, inner[0 .. TLS13_MAX_INNER_PLAINTEXT_BYTES - 1];
    loop variant content_len - i;
  */
  for (i = 0U; i < content_len; i++) {
    inner[i] = content[i];
  }

  inner[content_len] = content_type;

  /*@
    loop invariant 0 <= i <= pad_len;
    loop invariant \forall integer k; 0 <= k < content_len ==> inner[k] == content[k];
    loop invariant inner[content_len] == content_type;
    loop invariant \forall integer k; content_len + 1 <= k < content_len + 1 + i ==> inner[k] == 0;
    loop assigns i, inner[0 .. TLS13_MAX_INNER_PLAINTEXT_BYTES - 1];
    loop variant pad_len - i;
  */
  for (i = 0U; i < pad_len; i++) {
    inner[content_len + 1U + i] = 0U;
  }
}

/*@
  requires 1 <= inner_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES;
  requires \valid_read(inner + (0 .. inner_len - 1));
  requires \valid(content_out + (0 .. inner_len - 1));
  requires \valid(content_len_out);
  requires \valid(content_type_out);
  requires \separated(inner + (0 .. inner_len - 1),
                      content_out + (0 .. inner_len - 1),
                      content_len_out,
                      content_type_out);
  terminates \true;
  exits \false;
  assigns content_out[0 .. inner_len - 1], *content_len_out, *content_type_out;
  ensures \result == 0 || \result == -1;
  ensures \result == 0 <==> (\exists integer k; 0 <= k < inner_len && inner[k] != 0);
  ensures \result == -1 ==>
    (*content_len_out == 0 &&
     *content_type_out == 0 &&
     (\forall integer k; 0 <= k < inner_len ==> content_out[k] == 0));
  ensures \result == 0 ==>
    (*content_len_out < inner_len &&
     *content_len_out <= TLS13_MAX_PLAINTEXT_BYTES &&
     *content_type_out != 0 &&
     *content_type_out == inner[*content_len_out] &&
     (\forall integer k; *content_len_out < k < inner_len ==> inner[k] == 0) &&
     (\forall integer k; 0 <= k < *content_len_out ==> content_out[k] == inner[k]) &&
     (\forall integer k; *content_len_out <= k < inner_len ==> content_out[k] == 0));
*/
static int tls13_strip_padding_ct(const uint8_t *inner,
                                  uint32_t inner_len,
                                  uint8_t *content_out,
                                  uint32_t *content_len_out,
                                  uint8_t *content_type_out) {
  uint32_t idx;
  uint32_t found = 0U;
  uint32_t ct_pos = 0U;
  uint32_t ct_val = 0U;
  uint32_t i;

  /* RFC 8446 Section 5.4: constant-time fixed-iteration backward scan over
   * inner[inner_len - 1 .. 0] (zero early exit, zero secret-dependent branch). */
  /*@
    loop invariant 0 <= idx <= inner_len;
    loop invariant found == 0U || found == 1U;
    loop invariant found == 0U ==>
      (ct_pos == 0U && ct_val == 0U &&
       (\forall integer k; idx <= k < inner_len ==> inner[k] == 0));
    loop invariant found == 1U ==>
      (idx <= ct_pos < inner_len &&
       ct_val == inner[ct_pos] &&
       inner[ct_pos] != 0 &&
       (\forall integer k; ct_pos < k < inner_len ==> inner[k] == 0));
    loop assigns idx, found, ct_pos, ct_val;
    loop variant idx;
  */
  for (idx = inner_len; idx > 0U; idx--) {
    uint32_t pos = idx - 1U;
    uint32_t b = (uint32_t)inner[pos];
    uint32_t nz = tls13_ct_is_nonzero_u8(b);
    uint32_t take = tls13_ct_and1(1U - found, nz);
    ct_pos = tls13_ct_select_u32(take, pos, ct_pos);
    ct_val = tls13_ct_select_u32(take, b, ct_val);
    found = tls13_ct_or1(found, take);
  }

  /* Constant-time fixed-bound copy of inner[0 .. ct_pos - 1] and zeroization of
   * content_out[ct_pos .. inner_len - 1] (zero secret-length-dependent branch).
   * When found == 0U, keep is 0 for every index so content_out is all-zero. */
  /*@
    loop invariant 0 <= i <= inner_len;
    loop invariant found == 0U ==>
      (\forall integer k; 0 <= k < i ==> content_out[k] == 0);
    loop invariant found == 1U ==>
      (\forall integer k; 0 <= k < i ==>
        content_out[k] == ((k < ct_pos) ? inner[k] : (uint8_t)0));
    loop assigns i, content_out[0 .. (integer)inner_len - 1];
    loop variant inner_len - i;
  */
  for (i = 0U; i < inner_len; i++) {
    uint32_t lt = tls13_ct_lt_u32(i, ct_pos);
    uint32_t keep = tls13_ct_and1(found, lt);
    content_out[i] = tls13_ct_mask_u8(keep, inner[i]);
  }

  if (found == 0U) {
    *content_len_out = 0U;
    *content_type_out = 0U;
    return -1;
  }

  *content_len_out = ct_pos;
  *content_type_out = (uint8_t)ct_val;
  return 0;
}

/* ============================================================================
 * Public RFC 8446 Section 5.2 / 5.3 / 5.4 Verified API
 * ============================================================================ */

void tls13_build_record_nonce(const uint8_t iv[12],
                              uint64_t seq,
                              uint8_t nonce[12]) {
  nonce[0]  = iv[0];
  nonce[1]  = iv[1];
  nonce[2]  = iv[2];
  nonce[3]  = iv[3];
  nonce[4]  = (uint8_t)(iv[4]  ^ (uint8_t)((seq >> 56U) & 0xFFULL));
  nonce[5]  = (uint8_t)(iv[5]  ^ (uint8_t)((seq >> 48U) & 0xFFULL));
  nonce[6]  = (uint8_t)(iv[6]  ^ (uint8_t)((seq >> 40U) & 0xFFULL));
  nonce[7]  = (uint8_t)(iv[7]  ^ (uint8_t)((seq >> 32U) & 0xFFULL));
  nonce[8]  = (uint8_t)(iv[8]  ^ (uint8_t)((seq >> 24U) & 0xFFULL));
  nonce[9]  = (uint8_t)(iv[9]  ^ (uint8_t)((seq >> 16U) & 0xFFULL));
  nonce[10] = (uint8_t)(iv[10] ^ (uint8_t)((seq >>  8U) & 0xFFULL));
  nonce[11] = (uint8_t)(iv[11] ^ (uint8_t)( seq         & 0xFFULL));
}

void tls13_build_record_aad(uint16_t enc_len, uint8_t aad[5]) {
  aad[0] = TLS13_CONTENT_TYPE_APPDATA;
  aad[1] = TLS13_LEGACY_VER_HI;
  aad[2] = TLS13_LEGACY_VER_LO;
  aad[3] = (uint8_t)(enc_len >> 8U);
  aad[4] = (uint8_t)(enc_len & 0xFFU);
}

/*@
  requires buf_len > 0;
  requires \valid(buf + (0 .. buf_len - 1));
  requires \valid_read(aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires 1 <= ct_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES;
  requires \valid_read(ct + (0 .. ct_len - 1));
  requires \separated(buf + (0 .. buf_len - 1),
                      aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \separated(buf + (0 .. buf_len - 1),
                      ct + (0 .. ct_len - 1));
  terminates \true;
  exits \false;
  assigns buf[0 .. buf_len - 1];
  ensures \forall integer i; 0 <= i < buf_len ==> buf[i] == 0;
  ensures \forall gf128_t h_g, y_g;
    GHASH_Absorb{Pre}(h_g, y_g, aad, TLS13_RECORD_AAD_BYTES, 1) ==
    GHASH_Absorb{Here}(h_g, y_g, aad, TLS13_RECORD_AAD_BYTES, 1);
  ensures \forall gf128_t h_g, y_g;
    GHASH_Absorb{Pre}(h_g, y_g, ct, ct_len, GHASH_NumBlocks(ct_len)) ==
    GHASH_Absorb{Here}(h_g, y_g, ct, ct_len, GHASH_NumBlocks(ct_len));
*/
static void tls13_scrub_preserve_ghash(uint8_t *buf,
                                       size_t buf_len,
                                       const uint8_t aad[5],
                                       const uint8_t *ct,
                                       uint32_t ct_len) {
  (void)aad;
  (void)ct;
  (void)ct_len;
  aes256_secure_zero(buf, buf_len);
  /*@ assert aad[0] == \at(aad[0], Pre) && aad[1] == \at(aad[1], Pre) &&
             aad[2] == \at(aad[2], Pre) && aad[3] == \at(aad[3], Pre) &&
             aad[4] == \at(aad[4], Pre); */
  /*@ assert \forall integer k; 0 <= k < ct_len ==> ct[k] == \at(ct[k], Pre); */
  /*@ assert GHASH_PaddedU64BE{Pre}(aad, TLS13_RECORD_AAD_BYTES, 0) ==
             GHASH_PaddedU64BE{Here}(aad, TLS13_RECORD_AAD_BYTES, 0); */
  /*@ assert GHASH_PaddedU64BE{Pre}(aad, TLS13_RECORD_AAD_BYTES, 8) ==
             GHASH_PaddedU64BE{Here}(aad, TLS13_RECORD_AAD_BYTES, 8); */
  /*@ assert \forall gf128_t h_g, y_g;
    GHASH_Absorb{Pre}(h_g, y_g, aad, TLS13_RECORD_AAD_BYTES, 0) == y_g &&
    GHASH_Absorb{Here}(h_g, y_g, aad, TLS13_RECORD_AAD_BYTES, 0) == y_g; */
  /*@ assert \forall gf128_t h_g, y_g;
    GHASH_Absorb{Pre}(h_g, y_g, aad, TLS13_RECORD_AAD_BYTES, 1) ==
    GHASH_Absorb{Here}(h_g, y_g, aad, TLS13_RECORD_AAD_BYTES, 1); */
  /*@ ghost
    uint32_t nc = (ct_len / 16U) + (((ct_len % 16U) != 0U) ? 1U : 0U);
    uint32_t gi;
    /@
      loop invariant 0 <= gi <= nc;
      loop invariant \forall gf128_t h_g, y_g;
        GHASH_Absorb{Pre}(h_g, y_g, ct, ct_len, gi) ==
        GHASH_Absorb{Here}(h_g, y_g, ct, ct_len, gi);
      loop assigns gi;
      loop variant nc - gi;
    @/
    for (gi = 0U; gi < nc; gi++) {
      /@ assert GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 0) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 0) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 1) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 1) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 2) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 2) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 3) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 3) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 4) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 4) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 5) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 5) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 6) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 6) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 7) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 7); @/
      /@ assert GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 8) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 8) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 9) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 9) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 10) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 10) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 11) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 11) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 12) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 12) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 13) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 13) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 14) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 14) && GHASH_PaddedByte{Pre}(ct, ct_len, (integer)gi * 16 + 15) == GHASH_PaddedByte{Here}(ct, ct_len, (integer)gi * 16 + 15); @/
      /@ assert GHASH_PaddedU64BE{Pre}(ct, ct_len, (integer)gi * 16) == GHASH_PaddedU64BE{Here}(ct, ct_len, (integer)gi * 16); @/
      /@ assert GHASH_PaddedU64BE{Pre}(ct, ct_len, (integer)gi * 16 + 8) == GHASH_PaddedU64BE{Here}(ct, ct_len, (integer)gi * 16 + 8); @/
      /@ assert \forall gf128_t h_g, y_g;
           GHASH_Absorb{Pre}(h_g, y_g, ct, ct_len, (integer)gi + 1) ==
           GHASH_Absorb{Here}(h_g, y_g, ct, ct_len, (integer)gi + 1); @/
    }
  */
  /*@ assert (integer)nc == GHASH_NumBlocks(ct_len); */
}

/*@
  requires 1 <= inner_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES;
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv + (0 .. GCM_IV96_BYTES - 1));
  requires \valid_read(aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid_read(inner + (0 .. inner_len - 1));
  requires \valid(enc_out + (0 .. inner_len + GCM_TAG_BYTES - 1));
  requires \separated(enc_out + (0 .. inner_len + GCM_TAG_BYTES - 1),
                      key + (0 .. AES256_KEY_BYTES - 1));
  requires \separated(enc_out + (0 .. inner_len + GCM_TAG_BYTES - 1),
                      iv + (0 .. GCM_IV96_BYTES - 1));
  requires \separated(enc_out + (0 .. inner_len + GCM_TAG_BYTES - 1),
                      aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \separated(enc_out + (0 .. inner_len + GCM_TAG_BYTES - 1),
                      inner + (0 .. inner_len - 1));
  terminates \true;
  exits \false;
  assigns enc_out[0 .. inner_len + GCM_TAG_BYTES - 1];
  ensures \let k_val = AES256_KeyFromBytes{Pre}(key);
          \let j0    = TLS13_NonceJ0Block{Pre}(iv, seq);
          \forall integer i; 0 <= i < inner_len ==>
            enc_out[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), inner, i);
  ensures \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
            enc_out[inner_len + i] ==
              TLS13_TagByte{Pre, Here}(key, iv, seq, aad, enc_out, inner_len, i);
*/
static void tls13_seal_record_core(const uint8_t key[32],
                                   const uint8_t iv[12],
                                   uint64_t seq,
                                   const uint8_t aad[5],
                                   const uint8_t *inner,
                                   uint32_t inner_len,
                                   uint8_t *enc_out) {
  uint8_t nonce[GCM_IV96_BYTES];
  int rc;

  tls13_build_record_nonce(iv, seq, nonce);
  /*@ ghost BeforeCoreSeal: ; */
  /*@ assert \forall integer k; 0 <= k < AES256_KEY_BYTES ==> key[k] == \at(key[k], Pre); */
  /*@ assert AES256_KeyFromBytes{BeforeCoreSeal}(key) == AES256_KeyFromBytes{Pre}(key); */
  /*@ assert \forall integer k; 0 <= k < GCM_IV96_BYTES ==>
    nonce[k] == TLS13_NonceByte{Pre}(iv, seq, k); */
  /*@ assert GCM_KeyJ0Block{BeforeCoreSeal}(key, &nonce[0], GCM_IV96_BYTES) ==
    TLS13_NonceJ0Block{Pre}(iv, seq); */
  /*@ assert \forall integer k; 0 <= k < inner_len ==> inner[k] == \at(inner[k], Pre); */
  rc = aes256_gcm_seal(key,
                       nonce,
                       GCM_IV96_BYTES,
                       aad,
                       TLS13_RECORD_AAD_BYTES,
                       inner,
                       inner_len,
                       enc_out,
                       enc_out + inner_len);
  (void)rc;
  /*@ ghost AfterCoreSeal: ; */
  /*@ assert aad[0] == \at(aad[0], BeforeCoreSeal) && aad[1] == \at(aad[1], BeforeCoreSeal) && aad[2] == \at(aad[2], BeforeCoreSeal) && aad[3] == \at(aad[3], BeforeCoreSeal) && aad[4] == \at(aad[4], BeforeCoreSeal); */
  /*@ assert GHASH_PaddedU64BE{BeforeCoreSeal}(aad, TLS13_RECORD_AAD_BYTES, 0) == GHASH_PaddedU64BE{AfterCoreSeal}(aad, TLS13_RECORD_AAD_BYTES, 0); */
  /*@ assert GHASH_PaddedU64BE{BeforeCoreSeal}(aad, TLS13_RECORD_AAD_BYTES, 8) == GHASH_PaddedU64BE{AfterCoreSeal}(aad, TLS13_RECORD_AAD_BYTES, 8); */
  /*@ assert \forall gf128_t h_g, y_g;
    GHASH_Absorb{BeforeCoreSeal}(h_g, y_g, aad, TLS13_RECORD_AAD_BYTES, 0) == y_g &&
    GHASH_Absorb{AfterCoreSeal}(h_g, y_g, aad, TLS13_RECORD_AAD_BYTES, 0) == y_g; */
  /*@ assert \forall gf128_t h_g, y_g;
    GHASH_Absorb{BeforeCoreSeal}(h_g, y_g, aad, TLS13_RECORD_AAD_BYTES, 1) ==
    GHASH_Absorb{AfterCoreSeal}(h_g, y_g, aad, TLS13_RECORD_AAD_BYTES, 1); */
  /*@ assert \forall integer i; 0 <= i < inner_len ==>
    enc_out[i] == GCM_GctrByteKey{Pre}(AES256_KeyFromBytes{Pre}(key),
                                       GCM_Inc32Block(TLS13_NonceJ0Block{Pre}(iv, seq)),
                                       inner, i); */
  /*@ assert \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    enc_out[inner_len + i] == GCM_TagByte{BeforeCoreSeal, BeforeCoreSeal, AfterCoreSeal}(
      key, &nonce[0], GCM_IV96_BYTES, aad, TLS13_RECORD_AAD_BYTES, enc_out, inner_len, i); */
  tls13_scrub_preserve_ghash(nonce, (size_t)GCM_IV96_BYTES, aad, enc_out, inner_len);
  /*@ assert \forall integer k; 0 <= k < inner_len + GCM_TAG_BYTES ==> enc_out[k] == \at(enc_out[k], AfterCoreSeal); */
  /*@ assert GHASH_NumBlocks(TLS13_RECORD_AAD_BYTES) == 1; */
  /*@ assert \let h_gf = GCM_HashSubkey{Pre}(key);
    \let y0 = GF128_Zero(h_gf);
    \let y1b = GHASH_Absorb{BeforeCoreSeal}(h_gf, y0, aad, TLS13_RECORD_AAD_BYTES, GHASH_NumBlocks(TLS13_RECORD_AAD_BYTES));
    \let y1h = GHASH_Absorb{Here}(h_gf, y0, aad, TLS13_RECORD_AAD_BYTES, GHASH_NumBlocks(TLS13_RECORD_AAD_BYTES));
    \let y2a = GHASH_Absorb{AfterCoreSeal}(h_gf, y1b, enc_out, inner_len, GHASH_NumBlocks(inner_len));
    \let y2h = GHASH_Absorb{Here}(h_gf, y1h, enc_out, inner_len, GHASH_NumBlocks(inner_len));
    y1b == y1h && y2a == y2h &&
    GHASH_AbsorbLenBlock(h_gf, y2a, TLS13_RECORD_AAD_BYTES, inner_len) ==
    GHASH_AbsorbLenBlock(h_gf, y2h, TLS13_RECORD_AAD_BYTES, inner_len); */
  /*@ assert \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    GCM_TagByte{BeforeCoreSeal, BeforeCoreSeal, AfterCoreSeal}(
      key, &nonce[0], GCM_IV96_BYTES, aad, TLS13_RECORD_AAD_BYTES, enc_out, inner_len, i) ==
    TLS13_TagByte{Pre, Here}(key, iv, seq, aad, enc_out, inner_len, i); */
  /*@ assert \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    enc_out[inner_len + i] ==
      TLS13_TagByte{Pre, Here}(key, iv, seq, aad, enc_out, inner_len, i); */
}

/*@
  requires 1 <= inner_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES;
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv + (0 .. GCM_IV96_BYTES - 1));
  requires \valid_read(aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid_read(enc_in + (0 .. inner_len + GCM_TAG_BYTES - 1));
  requires \valid(inner + (0 .. inner_len - 1));
  requires \separated(inner + (0 .. inner_len - 1),
                      key + (0 .. AES256_KEY_BYTES - 1));
  requires \separated(inner + (0 .. inner_len - 1),
                      iv + (0 .. GCM_IV96_BYTES - 1));
  requires \separated(inner + (0 .. inner_len - 1),
                      aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \separated(inner + (0 .. inner_len - 1),
                      enc_in + (0 .. inner_len + GCM_TAG_BYTES - 1));
  terminates \true;
  exits \false;
  assigns inner[0 .. inner_len - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 <==>
    (\forall integer i; 0 <= i < GCM_TAG_BYTES ==>
      \at(enc_in[inner_len + i], Pre) ==
        TLS13_TagByte{Pre, Pre}(key, iv, seq, aad, enc_in, inner_len, i));
  ensures \result == 0 ==>
    (\forall integer i; 0 <= i < inner_len ==>
      inner[i] == TLS13_DecryptedInnerByte{Pre}(key, iv, seq, enc_in, i));
  ensures \result == -1 ==>
    (\forall integer i; 0 <= i < inner_len ==> inner[i] == 0);
*/
static int tls13_open_record_core(const uint8_t key[32],
                                  const uint8_t iv[12],
                                  uint64_t seq,
                                  const uint8_t aad[5],
                                  const uint8_t *enc_in,
                                  uint32_t inner_len,
                                  uint8_t *inner) {
  uint8_t nonce[GCM_IV96_BYTES];
  uint8_t tag_buf[GCM_TAG_BYTES];
  uint32_t i;
  int rc;

  tls13_build_record_nonce(iv, seq, nonce);
  /*@
    loop invariant 0 <= i <= GCM_TAG_BYTES;
    loop invariant \forall integer k; 0 <= k < i ==> tag_buf[k] == \at(enc_in[inner_len + k], Pre);
    loop assigns i, tag_buf[0 .. GCM_TAG_BYTES - 1];
    loop variant GCM_TAG_BYTES - i;
  */
  for (i = 0U; i < GCM_TAG_BYTES; i++) {
    tag_buf[i] = enc_in[inner_len + i];
  }
  /*@ ghost BeforeCoreOpen: ; */
  /*@ assert \forall integer k; 0 <= k < AES256_KEY_BYTES ==> key[k] == \at(key[k], Pre); */
  /*@ assert AES256_KeyFromBytes{BeforeCoreOpen}(key) == AES256_KeyFromBytes{Pre}(key); */
  /*@ assert \forall integer k; 0 <= k < GCM_IV96_BYTES ==> nonce[k] == TLS13_NonceByte{Pre}(iv, seq, k); */
  /*@ assert GCM_KeyJ0Block{BeforeCoreOpen}(key, &nonce[0], GCM_IV96_BYTES) == TLS13_NonceJ0Block{Pre}(iv, seq); */
  /*@ assert aad[0] == \at(aad[0], Pre) && aad[1] == \at(aad[1], Pre) && aad[2] == \at(aad[2], Pre) && aad[3] == \at(aad[3], Pre) && aad[4] == \at(aad[4], Pre); */
  /*@ assert \forall integer k; 0 <= k < inner_len ==> enc_in[k] == \at(enc_in[k], Pre); */
  /*@ assert GHASH_NumBlocks(TLS13_RECORD_AAD_BYTES) == 1; */
  /*@ ghost
    /@ assert GHASH_PaddedU64BE{Pre}(aad, TLS13_RECORD_AAD_BYTES, 0) == GHASH_PaddedU64BE{BeforeCoreOpen}(aad, TLS13_RECORD_AAD_BYTES, 0); @/
    /@ assert GHASH_PaddedU64BE{Pre}(aad, TLS13_RECORD_AAD_BYTES, 8) == GHASH_PaddedU64BE{BeforeCoreOpen}(aad, TLS13_RECORD_AAD_BYTES, 8); @/
    /@ assert \forall gf128_t h_g, y_g;
         GHASH_Absorb{Pre}(h_g, y_g, aad, TLS13_RECORD_AAD_BYTES, 0) == y_g &&
         GHASH_Absorb{BeforeCoreOpen}(h_g, y_g, aad, TLS13_RECORD_AAD_BYTES, 0) == y_g; @/
    /@ assert \forall gf128_t h_g, y_g;
         GHASH_Absorb{Pre}(h_g, y_g, aad, TLS13_RECORD_AAD_BYTES, 1) ==
         GHASH_Absorb{BeforeCoreOpen}(h_g, y_g, aad, TLS13_RECORD_AAD_BYTES, 1); @/
  */
  /*@ ghost
    uint32_t nc_oc = (inner_len / 16U) + (((inner_len % 16U) != 0U) ? 1U : 0U);
    uint32_t gi_oc;
    /@
      loop invariant 0 <= gi_oc <= nc_oc;
      loop invariant \forall gf128_t h_g, y_g;
        GHASH_Absorb{Pre}(h_g, y_g, enc_in, inner_len, gi_oc) ==
        GHASH_Absorb{BeforeCoreOpen}(h_g, y_g, enc_in, inner_len, gi_oc);
      loop assigns gi_oc;
      loop variant nc_oc - gi_oc;
    @/
    for (gi_oc = 0U; gi_oc < nc_oc; gi_oc++) {
      /@ assert GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 0) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 0) && GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 1) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 1) && GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 2) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 2) && GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 3) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 3) && GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 4) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 4) && GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 5) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 5) && GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 6) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 6) && GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 7) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 7); @/
      /@ assert GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 8) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 8) && GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 9) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 9) && GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 10) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 10) && GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 11) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 11) && GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 12) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 12) && GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 13) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 13) && GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 14) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 14) && GHASH_PaddedByte{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 15) == GHASH_PaddedByte{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 15); @/
      /@ assert GHASH_PaddedU64BE{Pre}(enc_in, inner_len, (integer)gi_oc * 16) == GHASH_PaddedU64BE{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16); @/
      /@ assert GHASH_PaddedU64BE{Pre}(enc_in, inner_len, (integer)gi_oc * 16 + 8) == GHASH_PaddedU64BE{BeforeCoreOpen}(enc_in, inner_len, (integer)gi_oc * 16 + 8); @/
      /@ assert \forall gf128_t h_g, y_g;
           GHASH_Absorb{Pre}(h_g, y_g, enc_in, inner_len, (integer)gi_oc + 1) ==
           GHASH_Absorb{BeforeCoreOpen}(h_g, y_g, enc_in, inner_len, (integer)gi_oc + 1); @/
    }
  */
  /*@ assert (integer)nc_oc == GHASH_NumBlocks(inner_len); */
  /*@ assert \let h_gf = GCM_HashSubkey{Pre}(key);
    \let y0 = GF128_Zero(h_gf);
    \let y1p = GHASH_Absorb{Pre}(h_gf, y0, aad, TLS13_RECORD_AAD_BYTES, GHASH_NumBlocks(TLS13_RECORD_AAD_BYTES));
    \let y1b = GHASH_Absorb{BeforeCoreOpen}(h_gf, y0, aad, TLS13_RECORD_AAD_BYTES, GHASH_NumBlocks(TLS13_RECORD_AAD_BYTES));
    y1p == y1b &&
    GHASH_Absorb{Pre}(h_gf, y1p, enc_in, inner_len, GHASH_NumBlocks(inner_len)) ==
    GHASH_Absorb{BeforeCoreOpen}(h_gf, y1b, enc_in, inner_len, GHASH_NumBlocks(inner_len)); */
  /*@ assert \forall integer k; 0 <= k < GCM_TAG_BYTES ==> tag_buf[k] == \at(enc_in[inner_len + k], Pre); */
  rc = aes256_gcm_open(key,
                       nonce,
                       GCM_IV96_BYTES,
                       aad,
                       TLS13_RECORD_AAD_BYTES,
                       enc_in,
                       inner_len,
                       tag_buf,
                       inner);
  /*@ ghost AfterCoreOpen: ; */
  /*@ assert \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    GCM_TagByte{BeforeCoreOpen, BeforeCoreOpen, BeforeCoreOpen}(
      key, &nonce[0], GCM_IV96_BYTES, aad, TLS13_RECORD_AAD_BYTES, enc_in, inner_len, i) ==
    TLS13_TagByte{Pre, Pre}(key, iv, seq, aad, enc_in, inner_len, i); */
  /*@ assert \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    \at(tag_buf[i], BeforeCoreOpen) == \at(enc_in[inner_len + i], Pre); */
  /*@ assert (rc == 0) <==> (\forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    \at(tag_buf[i], BeforeCoreOpen) ==
      GCM_TagByte{BeforeCoreOpen, BeforeCoreOpen, BeforeCoreOpen}(
        key, &nonce[0], GCM_IV96_BYTES, aad, TLS13_RECORD_AAD_BYTES, enc_in, inner_len, i)); */
  /*@ assert (rc == 0) <==> (\forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    \at(tag_buf[i], BeforeCoreOpen) ==
      TLS13_TagByte{Pre, Pre}(key, iv, seq, aad, enc_in, inner_len, i)); */
  /*@ assert (rc == 0) <==> (\forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    \at(enc_in[inner_len + i], Pre) ==
      TLS13_TagByte{Pre, Pre}(key, iv, seq, aad, enc_in, inner_len, i)); */
  /*@ assert rc == 0 ==> (\forall integer i; 0 <= i < inner_len ==>
    inner[i] == GCM_GctrByteKey{BeforeCoreOpen}(
      AES256_KeyFromBytes{BeforeCoreOpen}(key),
      GCM_Inc32Block(GCM_KeyJ0Block{BeforeCoreOpen}(key, &nonce[0], GCM_IV96_BYTES)),
      enc_in, i)); */
  /*@ assert \forall integer i; 0 <= i < inner_len ==>
    GCM_GctrByteKey{BeforeCoreOpen}(
      AES256_KeyFromBytes{BeforeCoreOpen}(key),
      GCM_Inc32Block(GCM_KeyJ0Block{BeforeCoreOpen}(key, &nonce[0], GCM_IV96_BYTES)),
      enc_in, i) ==
    TLS13_DecryptedInnerByte{Pre}(key, iv, seq, enc_in, i); */
  /*@ assert rc == 0 ==> (\forall integer i; 0 <= i < inner_len ==>
    inner[i] == TLS13_DecryptedInnerByte{Pre}(key, iv, seq, enc_in, i)); */
  /*@ assert rc == -1 ==> (\forall integer i; 0 <= i < inner_len ==> inner[i] == 0); */
  aes256_secure_zero(tag_buf, (size_t)GCM_TAG_BYTES);
  /*@ assert \forall integer k; 0 <= k < inner_len ==> inner[k] == \at(inner[k], AfterCoreOpen); */
  aes256_secure_zero(nonce, (size_t)GCM_IV96_BYTES);
  /*@ assert \forall integer k; 0 <= k < inner_len ==> inner[k] == \at(inner[k], AfterCoreOpen); */
  return rc;
}

int tls13_record_protect(tls13_aead_ctx_t *ctx,
                         const uint8_t *content,
                         uint32_t content_len,
                         uint8_t content_type,
                         uint32_t pad_len,
                         uint8_t aad_out[5],
                         uint8_t *enc_out,
                         uint32_t *enc_len_out) {
  uint8_t inner[TLS13_MAX_INNER_PLAINTEXT_BYTES];
  uint32_t inner_len;
  uint32_t enc_len;

  if (ctx->seq == UINT64_MAX ||
      content_type == 0U ||
      content_len > TLS13_MAX_PLAINTEXT_BYTES ||
      pad_len > (TLS13_MAX_INNER_PLAINTEXT_BYTES - 1U - content_len)) {
    aes256_secure_zero(aad_out, (size_t)TLS13_RECORD_AAD_BYTES);
    *enc_len_out = 0U;
    return -1;
  }

  inner_len = content_len + 1U + pad_len;
  enc_len = inner_len + GCM_TAG_BYTES;
  tls13_build_inner(content, content_len, content_type, pad_len, inner);
  tls13_build_record_aad((uint16_t)enc_len, aad_out);
  /*@ ghost BeforeProtectSeal: ; */
  /*@ assert \forall integer k; 0 <= k < AES256_KEY_BYTES ==> ctx->key[k] == \at(ctx->key[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < GCM_IV96_BYTES   ==> ctx->iv[k]  == \at(ctx->iv[k], Pre); */
  /*@ assert TLS13_AadValid{BeforeProtectSeal}(aad_out, enc_len); */
  /*@ assert \forall integer k; 0 <= k < inner_len ==>
    inner[k] == TLS13_InnerByte{Pre}(content, content_len, content_type, k); */
  tls13_seal_record_core(ctx->key, ctx->iv, ctx->seq, aad_out, inner, inner_len, enc_out);
  /*@ ghost AfterProtectSeal: ; */
  /*@ assert aad_out[0] == \at(aad_out[0], BeforeProtectSeal) && aad_out[1] == \at(aad_out[1], BeforeProtectSeal) && aad_out[2] == \at(aad_out[2], BeforeProtectSeal) && aad_out[3] == \at(aad_out[3], BeforeProtectSeal) && aad_out[4] == \at(aad_out[4], BeforeProtectSeal); */
  /*@ assert \forall integer i; 0 <= i < inner_len ==>
    enc_out[i] == (uint8_t)(
      TLS13_InnerByte{Pre}(content, content_len, content_type, i) ^
      AES256_BlockByte(
        AES256_Encrypt(GCM_Add32Block(GCM_Inc32Block(TLS13_NonceJ0Block{Pre}(&ctx->iv[0], \at(ctx->seq, Pre))), i / 16),
                       AES256_KeyFromBytes{Pre}(&ctx->key[0])),
        i % 16)); */
  /*@ assert \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    enc_out[inner_len + i] ==
      TLS13_TagByte{Pre, AfterProtectSeal}(&ctx->key[0], &ctx->iv[0], \at(ctx->seq, Pre),
                                           aad_out, enc_out, inner_len, i); */
  aes256_secure_zero(inner, (size_t)inner_len);
  /*@ assert aad_out[0] == \at(aad_out[0], AfterProtectSeal) && aad_out[1] == \at(aad_out[1], AfterProtectSeal) && aad_out[2] == \at(aad_out[2], AfterProtectSeal) && aad_out[3] == \at(aad_out[3], AfterProtectSeal) && aad_out[4] == \at(aad_out[4], AfterProtectSeal); */
  /*@ assert \forall integer k; 0 <= k < inner_len + GCM_TAG_BYTES ==> enc_out[k] == \at(enc_out[k], AfterProtectSeal); */
  ctx->seq = ctx->seq + 1ULL;
  *enc_len_out = enc_len;
  /*@ assert aad_out[0] == \at(aad_out[0], AfterProtectSeal) && aad_out[1] == \at(aad_out[1], AfterProtectSeal) && aad_out[2] == \at(aad_out[2], AfterProtectSeal) && aad_out[3] == \at(aad_out[3], AfterProtectSeal) && aad_out[4] == \at(aad_out[4], AfterProtectSeal); */
  /*@ assert \forall integer k; 0 <= k < inner_len + GCM_TAG_BYTES ==> enc_out[k] == \at(enc_out[k], AfterProtectSeal); */
  /*@ assert TLS13_AadValid{Here}(aad_out, enc_len); */
  /*@ assert GHASH_NumBlocks(TLS13_RECORD_AAD_BYTES) == 1; */
  /*@ ghost
    /@ assert GHASH_PaddedU64BE{AfterProtectSeal}(aad_out, TLS13_RECORD_AAD_BYTES, 0) == GHASH_PaddedU64BE{Here}(aad_out, TLS13_RECORD_AAD_BYTES, 0); @/
    /@ assert GHASH_PaddedU64BE{AfterProtectSeal}(aad_out, TLS13_RECORD_AAD_BYTES, 8) == GHASH_PaddedU64BE{Here}(aad_out, TLS13_RECORD_AAD_BYTES, 8); @/
    /@ assert \forall gf128_t h_g, y_g;
         GHASH_Absorb{AfterProtectSeal}(h_g, y_g, aad_out, TLS13_RECORD_AAD_BYTES, 0) == y_g &&
         GHASH_Absorb{Here}(h_g, y_g, aad_out, TLS13_RECORD_AAD_BYTES, 0) == y_g; @/
    /@ assert \forall gf128_t h_g, y_g;
         GHASH_Absorb{AfterProtectSeal}(h_g, y_g, aad_out, TLS13_RECORD_AAD_BYTES, 1) ==
         GHASH_Absorb{Here}(h_g, y_g, aad_out, TLS13_RECORD_AAD_BYTES, 1); @/
  */
  /*@ ghost
    uint32_t nc_p = (inner_len / 16U) + (((inner_len % 16U) != 0U) ? 1U : 0U);
    uint32_t gi_p;
    /@
      loop invariant 0 <= gi_p <= nc_p;
      loop invariant \forall gf128_t h_g, y_g;
        GHASH_Absorb{AfterProtectSeal}(h_g, y_g, enc_out, inner_len, gi_p) ==
        GHASH_Absorb{Here}(h_g, y_g, enc_out, inner_len, gi_p);
      loop assigns gi_p;
      loop variant nc_p - gi_p;
    @/
    for (gi_p = 0U; gi_p < nc_p; gi_p++) {
      /@ assert GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 0) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 0) && GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 1) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 1) && GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 2) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 2) && GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 3) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 3) && GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 4) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 4) && GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 5) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 5) && GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 6) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 6) && GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 7) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 7); @/
      /@ assert GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 8) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 8) && GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 9) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 9) && GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 10) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 10) && GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 11) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 11) && GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 12) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 12) && GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 13) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 13) && GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 14) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 14) && GHASH_PaddedByte{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 15) == GHASH_PaddedByte{Here}(enc_out, inner_len, (integer)gi_p * 16 + 15); @/
      /@ assert GHASH_PaddedU64BE{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16) == GHASH_PaddedU64BE{Here}(enc_out, inner_len, (integer)gi_p * 16); @/
      /@ assert GHASH_PaddedU64BE{AfterProtectSeal}(enc_out, inner_len, (integer)gi_p * 16 + 8) == GHASH_PaddedU64BE{Here}(enc_out, inner_len, (integer)gi_p * 16 + 8); @/
      /@ assert \forall gf128_t h_g, y_g;
           GHASH_Absorb{AfterProtectSeal}(h_g, y_g, enc_out, inner_len, (integer)gi_p + 1) ==
           GHASH_Absorb{Here}(h_g, y_g, enc_out, inner_len, (integer)gi_p + 1); @/
    }
  */
  /*@ assert (integer)nc_p == GHASH_NumBlocks(inner_len); */
  /*@ assert \let h_gf = GCM_HashSubkey{Pre}(&ctx->key[0]);
    \let y0 = GF128_Zero(h_gf);
    \let y1a = GHASH_Absorb{AfterProtectSeal}(h_gf, y0, aad_out, TLS13_RECORD_AAD_BYTES, GHASH_NumBlocks(TLS13_RECORD_AAD_BYTES));
    \let y1h = GHASH_Absorb{Here}(h_gf, y0, aad_out, TLS13_RECORD_AAD_BYTES, GHASH_NumBlocks(TLS13_RECORD_AAD_BYTES));
    \let y2a = GHASH_Absorb{AfterProtectSeal}(h_gf, y1a, enc_out, inner_len, GHASH_NumBlocks(inner_len));
    \let y2h = GHASH_Absorb{Here}(h_gf, y1h, enc_out, inner_len, GHASH_NumBlocks(inner_len));
    y1a == y1h && y2a == y2h &&
    GHASH_AbsorbLenBlock(h_gf, y2a, TLS13_RECORD_AAD_BYTES, inner_len) ==
    GHASH_AbsorbLenBlock(h_gf, y2h, TLS13_RECORD_AAD_BYTES, inner_len); */
  /*@ assert \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    TLS13_TagByte{Pre, AfterProtectSeal}(&ctx->key[0], &ctx->iv[0], \at(ctx->seq, Pre),
                                          aad_out, enc_out, inner_len, i) ==
    TLS13_TagByte{Pre, Here}(&ctx->key[0], &ctx->iv[0], \at(ctx->seq, Pre),
                             aad_out, enc_out, inner_len, i); */
  /*@ assert \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
    enc_out[inner_len + i] ==
      TLS13_TagByte{Pre, Here}(&ctx->key[0], &ctx->iv[0], \at(ctx->seq, Pre),
                               aad_out, enc_out, inner_len, i); */
  return 0;
}

int tls13_record_unprotect(tls13_aead_ctx_t *ctx,
                           const uint8_t aad[5],
                           const uint8_t *enc_in,
                           uint32_t enc_len,
                           uint8_t *content_out,
                           uint32_t *content_len_out,
                           uint8_t *content_type_out) {
  uint8_t expected_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t inner[TLS13_MAX_INNER_PLAINTEXT_BYTES];
  uint32_t inner_len;
  int rc;
  int pad_rc;

  if (ctx->seq == UINT64_MAX ||
      enc_len < (GCM_TAG_BYTES + 1U) ||
      enc_len > (TLS13_MAX_INNER_PLAINTEXT_BYTES + GCM_TAG_BYTES)) {
    if (enc_len >= (GCM_TAG_BYTES + 1U) &&
        enc_len <= (TLS13_MAX_INNER_PLAINTEXT_BYTES + GCM_TAG_BYTES)) {
      aes256_secure_zero(content_out, (size_t)(enc_len - GCM_TAG_BYTES));
    }
    *content_len_out = 0U;
    *content_type_out = 0U;
    return -1;
  }

  inner_len = enc_len - GCM_TAG_BYTES;
  tls13_build_record_aad((uint16_t)enc_len, expected_aad);
  if (aes256_ct_memeq(aad, expected_aad, (size_t)TLS13_RECORD_AAD_BYTES) != 1) {
    aes256_secure_zero(expected_aad, (size_t)TLS13_RECORD_AAD_BYTES);
    aes256_secure_zero(content_out, (size_t)inner_len);
    *content_len_out = 0U;
    *content_type_out = 0U;
    return -1;
  }

  rc = tls13_open_record_core(ctx->key, ctx->iv, ctx->seq, aad, enc_in, inner_len, inner);
  if (rc != 0) {
    aes256_secure_zero(inner, (size_t)inner_len);
    aes256_secure_zero(expected_aad, (size_t)TLS13_RECORD_AAD_BYTES);
    aes256_secure_zero(content_out, (size_t)inner_len);
    *content_len_out = 0U;
    *content_type_out = 0U;
    return -1;
  }

  /*@ assert \forall integer k; 0 <= k < inner_len ==>
    inner[k] == TLS13_DecryptedInnerByte{Pre}(&ctx->key[0], &ctx->iv[0], \at(ctx->seq, Pre), enc_in, k); */
  pad_rc = tls13_strip_padding_ct(inner, inner_len, content_out,
                                  content_len_out, content_type_out);
  if (pad_rc != 0) {
    aes256_secure_zero(inner, (size_t)inner_len);
    aes256_secure_zero(expected_aad, (size_t)TLS13_RECORD_AAD_BYTES);
    return -1;
  }

  aes256_secure_zero(inner, (size_t)inner_len);
  aes256_secure_zero(expected_aad, (size_t)TLS13_RECORD_AAD_BYTES);
  ctx->seq = ctx->seq + 1ULL;
  return 0;
}
