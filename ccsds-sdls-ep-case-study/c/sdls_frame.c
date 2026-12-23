/*
 * sdls_frame.c -- Clean-room verified ISO C99 implementation of Layer 2:
 * CCSDS 232.0-B-4 TC Primary Header codec and CCSDS 355.0-B-2 TC / TM
 * ApplySecurity & ProcessSecurity with AES-256-GCM, primary-header AAD
 * bitmasks (ABM), CRC-16-CCITT FECF, strict underflow & secondary-header
 * bounds, and fail-closed anti-replay protection.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero bitfields, zero signed-shift UB.
 */
#include "sdls_frame_spec.h"

/* ============================================================================
 * Internal Helper Functions (pointer-only, modular WP, fc-certc friendly)
 * ============================================================================ */

/*@
  requires \valid_read(p + (0 .. 3));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (uint32_t)((integer)p[0] * 16777216 +
                                (integer)p[1] * 65536 +
                                (integer)p[2] * 256 +
                                (integer)p[3]);
*/
static uint32_t sdls_load_u32_be(const uint8_t *p) {
  return (uint32_t)p[0] * 16777216U +
         (uint32_t)p[1] * 65536U +
         (uint32_t)p[2] * 256U +
         (uint32_t)p[3];
}

/*@
  requires len <= SDLS_TC_MAX_FRAME_BYTES;
  requires len > 0 ==> \valid_read(src + (0 .. len - 1));
  requires len > 0 ==> \valid(dst + (0 .. len - 1));
  requires len > 0 ==> \separated(src + (0 .. len - 1), dst + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns dst[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> dst[i] == \old(src[i]);
*/
static void sdls_copy_bytes(uint8_t *dst, const uint8_t *src, uint32_t len) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant \forall integer k; 0 <= k < i ==> dst[k] == src[k];
    loop assigns i, dst[0 .. (len > 0 ? (integer)len - 1 : -1)];
    loop variant len - i;
  */
  for (i = 0U; i < len; i++) {
    dst[i] = src[i];
  }
}

/*@
  requires aad_len >= SDLS_TC_AAD_BYTES && aad_len <= SDLS_TC_MAX_FRAME_BYTES;
  requires \valid_read(frame + (0 .. aad_len - 1));
  requires \valid(aad_out + (0 .. aad_len - 1));
  requires \separated(frame + (0 .. aad_len - 1), aad_out + (0 .. aad_len - 1));
  terminates \true;
  exits \false;
  assigns aad_out[0 .. aad_len - 1];
  ensures aad_out[0] == (uint8_t)(frame[0] & SDLS_TC_ABM_B0);
  ensures aad_out[1] == (uint8_t)(frame[1] & SDLS_TC_ABM_B1);
  ensures aad_out[2] == (uint8_t)(frame[2] & SDLS_TC_ABM_B2);
  ensures aad_out[3] == (uint8_t)(frame[3] & SDLS_TC_ABM_B3);
  ensures aad_out[4] == (uint8_t)(frame[4] & SDLS_TC_ABM_B4);
  ensures \forall integer i; SDLS_TC_HDR_BYTES <= i < aad_len ==>
    aad_out[i] == frame[i];
  ensures \forall integer i; 0 <= i < aad_len ==>
    aad_out[i] == frame[i];
*/
static void sdls_build_tc_aad(const uint8_t *frame,
                              uint32_t aad_len,
                              uint8_t *aad_out) {
  uint32_t i;

  aad_out[0] = (uint8_t)(frame[0] & SDLS_TC_ABM_B0);
  aad_out[1] = (uint8_t)(frame[1] & SDLS_TC_ABM_B1);
  aad_out[2] = (uint8_t)(frame[2] & SDLS_TC_ABM_B2);
  aad_out[3] = (uint8_t)(frame[3] & SDLS_TC_ABM_B3);
  aad_out[4] = (uint8_t)(frame[4] & SDLS_TC_ABM_B4);

  /*@
    loop invariant SDLS_TC_HDR_BYTES <= i <= aad_len;
    loop invariant \forall integer k; SDLS_TC_HDR_BYTES <= k < i ==>
      aad_out[k] == frame[k];
    loop assigns i, aad_out[SDLS_TC_HDR_BYTES .. aad_len - 1];
    loop variant aad_len - i;
  */
  for (i = SDLS_TC_HDR_BYTES; i < aad_len; i++) {
    aad_out[i] = frame[i];
  }
}

/*@
  requires aad_len >= SDLS_TM_HDR_BYTES && aad_len <= SDLS_TM_FRAME_BYTES;
  requires \valid_read(frame + (0 .. aad_len - 1));
  requires \valid(aad_out + (0 .. aad_len - 1));
  requires \separated(frame + (0 .. aad_len - 1), aad_out + (0 .. aad_len - 1));
  terminates \true;
  exits \false;
  assigns aad_out[0 .. aad_len - 1];
  ensures aad_out[0] == (uint8_t)(frame[0] & SDLS_TM_ABM_B0);
  ensures aad_out[1] == (uint8_t)(frame[1] & SDLS_TM_ABM_B1);
  ensures aad_out[2] == (uint8_t)(frame[2] & SDLS_TM_ABM_B2);
  ensures aad_out[3] == (uint8_t)(frame[3] & SDLS_TM_ABM_B3);
  ensures aad_out[4] == (uint8_t)(frame[4] & SDLS_TM_ABM_B4);
  ensures aad_out[5] == (uint8_t)(frame[5] & SDLS_TM_ABM_B5);
  ensures \forall integer i; SDLS_TM_HDR_BYTES <= i < aad_len ==>
    aad_out[i] == frame[i];
  ensures \forall integer i; 0 <= i < aad_len ==>
    aad_out[i] == SdlsTmAadByte{Pre}(frame, aad_len, i);
*/
static void sdls_build_tm_aad(const uint8_t *frame,
                              uint32_t aad_len,
                              uint8_t *aad_out) {
  uint32_t i;

  aad_out[0] = (uint8_t)(frame[0] & SDLS_TM_ABM_B0);
  aad_out[1] = (uint8_t)(frame[1] & SDLS_TM_ABM_B1);
  aad_out[2] = (uint8_t)(frame[2] & SDLS_TM_ABM_B2);
  aad_out[3] = (uint8_t)(frame[3] & SDLS_TM_ABM_B3);
  aad_out[4] = (uint8_t)(frame[4] & SDLS_TM_ABM_B4);
  aad_out[5] = (uint8_t)(frame[5] & SDLS_TM_ABM_B5);

  /*@
    loop invariant SDLS_TM_HDR_BYTES <= i <= aad_len;
    loop invariant \forall integer k; SDLS_TM_HDR_BYTES <= k < i ==>
      aad_out[k] == frame[k];
    loop assigns i, aad_out[SDLS_TM_HDR_BYTES .. aad_len - 1];
    loop variant aad_len - i;
  */
  for (i = SDLS_TM_HDR_BYTES; i < aad_len; i++) {
    aad_out[i] = frame[i];
  }
}

/*@
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \valid(nonce_out + (0 .. SDLS_GCM_IV_BYTES - 1));
  requires \separated(nonce_out + (0 .. SDLS_GCM_IV_BYTES - 1),
                      key + (0 .. AES256_KEY_BYTES - 1),
                      iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  terminates \true;
  exits \false;
  assigns nonce_out[0 .. SDLS_GCM_IV_BYTES - 1];
  ensures AES256_KeyFromBytes{Here}(key) == AES256_KeyFromBytes{Pre}(key);
  ensures GCM_HashSubkey{Here}(key) == GCM_HashSubkey{Pre}(key);
  ensures GCM_KeyJ0Block{Here}(key, nonce_out, SDLS_GCM_IV_BYTES) ==
          SdlsNonceJ0Block{Pre}(iv_prefix, arsn);
*/
static void sdls_build_nonce_j0(const uint8_t key[AES256_KEY_BYTES],
                                const uint8_t iv_prefix[SDLS_IV_PREFIX_BYTES],
                                uint32_t arsn,
                                uint8_t nonce_out[SDLS_GCM_IV_BYTES]) {
  (void)key;
  sdls_build_nonce(iv_prefix, arsn, nonce_out);
  /*@ assert \forall integer k; 0 <= k < AES256_KEY_BYTES ==> key[k] == \at(key[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < SDLS_IV_PREFIX_BYTES ==> iv_prefix[k] == \at(iv_prefix[k], Pre); */
  /*@ assert AES256_KeyFromBytes{Here}(key) == AES256_KeyFromBytes{Pre}(key); */
  /*@ assert GCM_HashSubkey{Here}(key) == GCM_HashSubkey{Pre}(key); */
  /*@ assert GCM_KeyJ0Block{Here}(key, nonce_out, SDLS_GCM_IV_BYTES) ==
             SdlsNonceJ0Block{Pre}(iv_prefix, arsn); */
}

/*@
  requires aad_cap == SDLS_TC_MAX_FRAME_BYTES || aad_cap == SDLS_TM_FRAME_BYTES;
  requires \valid(nonce + (0 .. SDLS_GCM_IV_BYTES - 1));
  requires \valid(aad + (0 .. aad_cap - 1));
  requires \separated(nonce + (0 .. SDLS_GCM_IV_BYTES - 1),
                      aad + (0 .. aad_cap - 1));
  terminates \true;
  exits \false;
  assigns nonce[0 .. SDLS_GCM_IV_BYTES - 1], aad[0 .. aad_cap - 1];
  ensures \forall integer i; 0 <= i < SDLS_GCM_IV_BYTES ==> nonce[i] == 0;
  ensures \forall integer i; 0 <= i < aad_cap ==> aad[i] == 0;
*/
static void sdls_zero_nonce_aad(uint8_t *nonce, uint8_t *aad, uint32_t aad_cap) {
  aes256_secure_zero(nonce, SDLS_GCM_IV_BYTES);
  aes256_secure_zero(aad, aad_cap);
}

/*@
  requires svc <= SDLS_SVC_AEAD;
  requires SDLS_TC_AAD_BYTES + pt_len + SdlsTagLen(svc) <= SDLS_TC_MAX_FRAME_BYTES;
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires pt_len > 0 ==> \valid_read(pt + (0 .. pt_len - 1));
  requires \valid(sec_out + (0 .. SDLS_TC_MAX_FRAME_BYTES - 1));
  requires \separated(sec_out + (0 .. SDLS_TC_MAX_FRAME_BYTES - 1),
                      key + (0 .. AES256_KEY_BYTES - 1),
                      iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires pt_len > 0 ==>
    \separated(pt + (0 .. pt_len - 1),
               sec_out + (0 .. SDLS_TC_MAX_FRAME_BYTES - 1));
  terminates \true;
  exits \false;
  assigns sec_out[SDLS_TC_AAD_BYTES .. SDLS_TC_MAX_FRAME_BYTES - 1];
*/
static void sdls_tc_apply_crypto(uint16_t spi,
                                 uint32_t arsn,
                                 uint8_t svc,
                                 const uint8_t key[AES256_KEY_BYTES],
                                 const uint8_t iv_prefix[SDLS_IV_PREFIX_BYTES],
                                 const uint8_t *pt,
                                 uint32_t pt_len,
                                 uint8_t *sec_out) {
  uint8_t nonce[SDLS_GCM_IV_BYTES];
  uint8_t dummy_tag[SDLS_GCM_TAG_BYTES];
  uint8_t aad[SDLS_TC_MAX_FRAME_BYTES];
  (void)spi;

  if (svc == SDLS_SVC_CLEAR) {
    sdls_copy_bytes(sec_out + SDLS_TC_AAD_BYTES, pt, pt_len);
  } else if (svc == SDLS_SVC_ENC) {
    sdls_build_nonce(iv_prefix, arsn, nonce);
    (void)aes256_gcm_seal(key,
                          nonce,
                          SDLS_GCM_IV_BYTES,
                          NULL,
                          0U,
                          pt,
                          pt_len,
                          sec_out + SDLS_TC_AAD_BYTES,
                          dummy_tag);
  } else if (svc == SDLS_SVC_AUTH) {
    sdls_copy_bytes(sec_out + SDLS_TC_AAD_BYTES, pt, pt_len);
    sdls_build_tc_aad(sec_out, SDLS_TC_AAD_BYTES + pt_len, aad);
    sdls_build_nonce(iv_prefix, arsn, nonce);
    (void)aes256_gcm_seal(key,
                          nonce,
                          SDLS_GCM_IV_BYTES,
                          aad,
                          SDLS_TC_AAD_BYTES + pt_len,
                          NULL,
                          0U,
                          NULL,
                          sec_out + SDLS_TC_AAD_BYTES + pt_len);
  } else {
    sdls_build_tc_aad(sec_out, SDLS_TC_AAD_BYTES, aad);
    sdls_build_nonce(iv_prefix, arsn, nonce);
    (void)aes256_gcm_seal(key,
                          nonce,
                          SDLS_GCM_IV_BYTES,
                          aad,
                          SDLS_TC_AAD_BYTES,
                          pt,
                          pt_len,
                          sec_out + SDLS_TC_AAD_BYTES,
                          sec_out + SDLS_TC_AAD_BYTES + pt_len);
  }

  aes256_secure_zero(dummy_tag, SDLS_GCM_TAG_BYTES);
  aes256_secure_zero(nonce, SDLS_GCM_IV_BYTES);
  aes256_secure_zero(aad, SDLS_TC_MAX_FRAME_BYTES);
}

/*@
  requires \valid_read(new_hdr);
  requires SdlsTcHdrEncodable(*new_hdr);
  requires svc <= SDLS_SVC_AEAD;
  requires SDLS_TC_AAD_BYTES + pt_len + SdlsTagLen(svc) <= SDLS_TC_MAX_FRAME_BYTES;
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires pt_len > 0 ==> \valid_read(pt + (0 .. pt_len - 1));
  requires \valid(sec_out + (0 .. SDLS_TC_MAX_FRAME_BYTES - 1));
  requires \separated(sec_out + (0 .. SDLS_TC_MAX_FRAME_BYTES - 1),
                      new_hdr,
                      key + (0 .. AES256_KEY_BYTES - 1),
                      iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires pt_len > 0 ==>
    \separated(pt + (0 .. pt_len - 1),
               sec_out + (0 .. SDLS_TC_MAX_FRAME_BYTES - 1));
  terminates \true;
  exits \false;
  assigns sec_out[0 .. SDLS_TC_MAX_FRAME_BYTES - 1];
  ensures (sec_out[0] >> 6) == 0;
  ensures sec_out[5] == (uint8_t)(spi / 256);
  ensures sec_out[6] == (uint8_t)(spi % 256);
  ensures sec_out[7] == (uint8_t)((arsn >> 24U) & 0xFFU);
  ensures sec_out[8] == (uint8_t)((arsn >> 16U) & 0xFFU);
  ensures sec_out[9] == (uint8_t)((arsn >>  8U) & 0xFFU);
  ensures sec_out[10] == (uint8_t)( arsn         & 0xFFU);
*/
static void sdls_tc_build_frame_raw(const sdls_tc_hdr_t *new_hdr,
                                    uint16_t spi,
                                    uint32_t arsn,
                                    uint8_t svc,
                                    const uint8_t key[AES256_KEY_BYTES],
                                    const uint8_t iv_prefix[SDLS_IV_PREFIX_BYTES],
                                    const uint8_t *pt,
                                    uint32_t pt_len,
                                    uint8_t *sec_out) {
  (void)sdls_tc_encode_hdr(new_hdr, sec_out);
  sec_out[0] = (uint8_t)(sec_out[0] & 0x3FU);
  /*@ assert sec_out[0] < 64; */
  /*@ assert (sec_out[0] >> 6) == 0; */

  sec_out[5]  = (uint8_t)(spi / 256U);
  sec_out[6]  = (uint8_t)(spi % 256U);
  sec_out[7]  = (uint8_t)((arsn >> 24U) & 0xFFU);
  sec_out[8]  = (uint8_t)((arsn >> 16U) & 0xFFU);
  sec_out[9]  = (uint8_t)((arsn >>  8U) & 0xFFU);
  sec_out[10] = (uint8_t)( arsn         & 0xFFU);
  /*@ ghost AfterSecHdr: ; */

  sdls_tc_apply_crypto(spi, arsn, svc, key, iv_prefix, pt, pt_len, sec_out);

  /*@ assert \forall integer k; 0 <= k < SDLS_TC_AAD_BYTES ==>
        sec_out[k] == \at(sec_out[k], AfterSecHdr); */
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  requires ekid < SDLS_MAX_KEYS;
  requires \valid_read(new_hdr);
  requires SdlsTcHdrEncodable(*new_hdr);
  requires svc <= SDLS_SVC_AEAD;
  requires SDLS_TC_AAD_BYTES + pt_len + SdlsTagLen(svc) <= SDLS_TC_MAX_FRAME_BYTES;
  requires pt_len > 0 ==> \valid_read(pt + (0 .. pt_len - 1));
  requires \valid(sec_out + (0 .. SDLS_TC_MAX_FRAME_BYTES - 1));
  requires \separated(sec_out + (0 .. SDLS_TC_MAX_FRAME_BYTES - 1), ctx, new_hdr);
  requires pt_len > 0 ==>
    \separated(pt + (0 .. pt_len - 1), sec_out + (0 .. SDLS_TC_MAX_FRAME_BYTES - 1));
  terminates \true;
  exits \false;
  assigns sec_out[0 .. SDLS_TC_MAX_FRAME_BYTES - 1];
  ensures SdlsCtxValid(ctx);
  ensures \forall integer i; 0 <= i < SDLS_MAX_SAS ==>
    ctx->sas[i].arsn == \old(ctx->sas[i].arsn);
  ensures (sec_out[0] >> 6) == 0;
  ensures sec_out[5] == (uint8_t)(spi / 256);
  ensures sec_out[6] == (uint8_t)(spi % 256);
  ensures sec_out[7] == (uint8_t)((arsn >> 24U) & 0xFFU);
  ensures sec_out[8] == (uint8_t)((arsn >> 16U) & 0xFFU);
  ensures sec_out[9] == (uint8_t)((arsn >>  8U) & 0xFFU);
  ensures sec_out[10] == (uint8_t)( arsn         & 0xFFU);
*/
static void sdls_tc_build_frame(const sdls_ctx_t *ctx,
                                const sdls_tc_hdr_t *new_hdr,
                                uint16_t spi,
                                uint32_t arsn,
                                uint8_t svc,
                                uint16_t ekid,
                                const uint8_t *pt,
                                uint32_t pt_len,
                                uint8_t *sec_out) {
  sdls_tc_build_frame_raw(new_hdr, spi, arsn, svc,
                          ctx->keys[ekid].key, ctx->sas[spi].iv_prefix,
                          pt, pt_len, sec_out);
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer i; 0 <= i < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, i); */
  /*@ assert \forall integer i; 0 <= i < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, i); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires SDLS_TC_AAD_BYTES + pt_len + SDLS_GCM_TAG_BYTES <= SDLS_TC_MAX_FRAME_BYTES;
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \valid_read(sec_frame + (0 .. SDLS_TC_AAD_BYTES + pt_len + SDLS_GCM_TAG_BYTES - 1));
  requires \valid(pt_out + (0 .. SDLS_TC_MAX_PT_BYTES - 1));
  requires \separated(pt_out + (0 .. SDLS_TC_MAX_PT_BYTES - 1),
                      key + (0 .. AES256_KEY_BYTES - 1),
                      iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1),
                      sec_frame + (0 .. SDLS_TC_AAD_BYTES + pt_len + SDLS_GCM_TAG_BYTES - 1));
  terminates \true;
  exits \false;
  assigns pt_out[0 .. SDLS_TC_MAX_PT_BYTES - 1];
  ensures \result == SDLS_OK || \result == SDLS_ERR_AUTH_FAILED;
  ensures \result != SDLS_OK ==>
    (\forall integer i; 0 <= i < SDLS_TC_MAX_PT_BYTES ==> pt_out[i] == 0);
  ensures \result == SDLS_OK ==>
    SdlsTcCryptoOk{Pre, Pre, Pre, Here}((uint8_t)SDLS_SVC_AUTH, key, iv_prefix, rx_arsn, sec_frame, pt_len, pt_out);
*/
static int32_t sdls_tc_process_auth_raw(const uint8_t key[AES256_KEY_BYTES],
                                        const uint8_t iv_prefix[SDLS_IV_PREFIX_BYTES],
                                        uint32_t rx_arsn,
                                        const uint8_t *sec_frame,
                                        uint32_t pt_len,
                                        uint8_t *pt_out) {
  int32_t gcm_rc;
  uint8_t nonce[SDLS_GCM_IV_BYTES];
  uint8_t aad[SDLS_TC_MAX_FRAME_BYTES];
  uint32_t aad_len = SDLS_TC_AAD_BYTES + pt_len;

  sdls_build_tc_aad(sec_frame, aad_len, aad);
  /*@ ghost AfterTcAuthAad: ; */
  /*@ assert \forall integer k; 0 <= k < AES256_KEY_BYTES ==> key[k] == \at(key[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < SDLS_IV_PREFIX_BYTES ==> iv_prefix[k] == \at(iv_prefix[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < aad_len + SDLS_GCM_TAG_BYTES ==>
        sec_frame[k] == \at(sec_frame[k], Pre); */
  /*@ assert AES256_KeyFromBytes{AfterTcAuthAad}(key) == AES256_KeyFromBytes{Pre}(key); */
  /*@ assert GCM_HashSubkey{AfterTcAuthAad}(key) == GCM_HashSubkey{Pre}(key); */
  /*@ assert SdlsNonceJ0Block{AfterTcAuthAad}(iv_prefix, rx_arsn) ==
             SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn); */
  sdls_build_nonce_j0(key, iv_prefix, rx_arsn, nonce);
  /*@ ghost AfterAuthPrep: ; */
  /*@ assert AES256_KeyFromBytes{AfterAuthPrep}(key) == AES256_KeyFromBytes{Pre}(key); */
  /*@ assert GCM_HashSubkey{AfterAuthPrep}(key) == GCM_HashSubkey{Pre}(key); */
  /*@ assert GCM_KeyJ0Block{AfterAuthPrep}(key, &nonce[0], SDLS_GCM_IV_BYTES) ==
             SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn); */
  /*@ assert \forall integer k; 0 <= k < aad_len ==> aad[k] == \at(aad[k], AfterTcAuthAad); */
  /*@ assert \forall integer k; 0 <= k < aad_len ==> aad[k] == \at(sec_frame[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < aad_len + SDLS_GCM_TAG_BYTES ==>
        sec_frame[k] == \at(sec_frame[k], AfterTcAuthAad); */
  /*@ assert \forall integer k; 0 <= k < aad_len + SDLS_GCM_TAG_BYTES ==>
        sec_frame[k] == \at(sec_frame[k], Pre); */
  /*@ ghost
    uint32_t nb = (aad_len + 15U) / 16U;
    uint32_t bi;
    /@
      loop invariant 0 <= bi <= nb;
      loop invariant nb == GHASH_NumBlocks(aad_len);
      loop invariant \forall gf128_t h_g, y_g;
        GHASH_Absorb{AfterAuthPrep}(h_g, y_g, &aad[0], aad_len, bi) ==
        GHASH_Absorb{Pre}(h_g, y_g, sec_frame, aad_len, bi);
      loop assigns bi;
      loop variant nb - bi;
    @/
    for (bi = 0U; bi < nb; bi++) {
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 0)  == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 0); @/
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 1)  == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 1); @/
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 2)  == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 2); @/
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 3)  == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 3); @/
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 4)  == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 4); @/
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 5)  == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 5); @/
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 6)  == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 6); @/
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 7)  == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 7); @/
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 8)  == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 8); @/
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 9)  == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 9); @/
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 10) == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 10); @/
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 11) == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 11); @/
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 12) == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 12); @/
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 13) == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 13); @/
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 14) == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 14); @/
      /@ assert GHASH_PaddedByte{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 15) == GHASH_PaddedByte{Pre}(sec_frame, aad_len, (integer)bi * 16 + 15); @/
      /@ assert GHASH_PaddedU64BE{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16) ==
                GHASH_PaddedU64BE{Pre}(sec_frame, aad_len, (integer)bi * 16); @/
      /@ assert GHASH_PaddedU64BE{AfterAuthPrep}(&aad[0], aad_len, (integer)bi * 16 + 8) ==
                GHASH_PaddedU64BE{Pre}(sec_frame, aad_len, (integer)bi * 16 + 8); @/
      /@ assert \forall gf128_t h_g, y_g;
           GHASH_Absorb{AfterAuthPrep}(h_g, y_g, &aad[0], aad_len, (integer)bi + 1) ==
           GHASH_Absorb{Pre}(h_g, y_g, sec_frame, aad_len, (integer)bi + 1); @/
    }
  */
  /*@ assert GHASH_NumBlocks(0) == 0; */
  /*@ assert \forall gf128_t h_g, y_g;
        GHASH_Absorb{AfterAuthPrep}(h_g, y_g, (uint8_t *)\null, 0, 0) ==
        GHASH_Absorb{Pre}(h_g, y_g, (uint8_t *)\null, 0, 0); */
  /*@ assert \let h_gf = GCM_HashSubkey{Pre}(key);
             \let y0   = GF128_Zero(h_gf);
             GHASH_Absorb{AfterAuthPrep}(h_gf, y0, &aad[0], aad_len, GHASH_NumBlocks(aad_len)) ==
             GHASH_Absorb{Pre}(h_gf, y0, sec_frame, aad_len, GHASH_NumBlocks(aad_len)); */
  /*@ assert \forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
        GCM_TagByte{AfterAuthPrep, AfterAuthPrep, AfterAuthPrep}(
          key, &nonce[0], SDLS_GCM_IV_BYTES, &aad[0], aad_len, (uint8_t *)\null, 0, i) ==
        SdlsTcTagByte{Pre, Pre, Pre}(
          key, iv_prefix, rx_arsn, sec_frame, aad_len, (uint8_t *)\null, 0, i); */
  gcm_rc = aes256_gcm_open(key,
                           nonce,
                           SDLS_GCM_IV_BYTES,
                           aad,
                           aad_len,
                           NULL,
                           0U,
                           sec_frame + aad_len,
                           NULL);
  /*@ ghost AfterTcAuthOpen: ; */
  /*@ assert \forall integer i; 0 <= i < pt_len ==>
        sec_frame[SDLS_TC_AAD_BYTES + i] == \at(sec_frame[SDLS_TC_AAD_BYTES + i], AfterAuthPrep); */
  /*@ assert \forall integer i; 0 <= i < pt_len ==>
        sec_frame[SDLS_TC_AAD_BYTES + i] == \at(sec_frame[SDLS_TC_AAD_BYTES + i], Pre); */
  /*@ assert gcm_rc == 0 ==>
        (\let al = aad_len;
         \forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
           \at(sec_frame[al + i], Pre) ==
             SdlsTcTagByte{Pre, Pre, Pre}(
               key, iv_prefix, rx_arsn, sec_frame, al, (uint8_t *)\null, 0, i)); */
  if (gcm_rc != 0) {
    sdls_zero_nonce_aad(nonce, aad, SDLS_TC_MAX_FRAME_BYTES);
    aes256_secure_zero(pt_out, SDLS_TC_MAX_PT_BYTES);
    return SDLS_ERR_AUTH_FAILED;
  }
  sdls_copy_bytes(pt_out, sec_frame + SDLS_TC_AAD_BYTES, pt_len);
  /*@ ghost AfterTcAuthCopy: ; */
  /*@ assert \forall integer i; 0 <= i < pt_len ==>
        pt_out[i] == \at(sec_frame[SDLS_TC_AAD_BYTES + i], Pre); */
  sdls_zero_nonce_aad(nonce, aad, SDLS_TC_MAX_FRAME_BYTES);
  /*@ assert \forall integer i; 0 <= i < pt_len ==>
        pt_out[i] == \at(pt_out[i], AfterTcAuthCopy); */
  /*@ assert \forall integer i; 0 <= i < pt_len ==>
        pt_out[i] == \at(sec_frame[SDLS_TC_AAD_BYTES + i], Pre); */
  /*@ assert \forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
        \at(sec_frame[SDLS_TC_AAD_BYTES + pt_len + i], Pre) ==
          SdlsTcTagByte{Pre, Pre, Pre}(
            key, iv_prefix, rx_arsn, sec_frame, SDLS_TC_AAD_BYTES + pt_len,
            (uint8_t *)\null, 0, i); */
  return SDLS_OK;
}

/*@
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \valid_read(sec_frame + (0 .. SDLS_TC_AAD_BYTES - 1));
  requires \valid(aad + (0 .. SDLS_TC_AAD_BYTES - 1));
  requires \valid(nonce + (0 .. SDLS_GCM_IV_BYTES - 1));
  requires \separated(aad + (0 .. SDLS_TC_AAD_BYTES - 1),
                      nonce + (0 .. SDLS_GCM_IV_BYTES - 1),
                      key + (0 .. AES256_KEY_BYTES - 1),
                      iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1),
                      sec_frame + (0 .. SDLS_TC_AAD_BYTES - 1));
  terminates \true;
  exits \false;
  assigns aad[0 .. SDLS_TC_AAD_BYTES - 1], nonce[0 .. SDLS_GCM_IV_BYTES - 1];
  ensures AES256_KeyFromBytes{Here}(key) == AES256_KeyFromBytes{Pre}(key);
  ensures GCM_HashSubkey{Here}(key) == GCM_HashSubkey{Pre}(key);
  ensures GCM_KeyJ0Block{Here}(key, nonce, SDLS_GCM_IV_BYTES) ==
          SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn);
  ensures \forall gf128_t h_g, y_g;
    GHASH_Absorb{Here}(h_g, y_g, aad, SDLS_TC_AAD_BYTES, GHASH_NumBlocks(SDLS_TC_AAD_BYTES)) ==
    GHASH_Absorb{Pre}(h_g, y_g, sec_frame, SDLS_TC_AAD_BYTES, GHASH_NumBlocks(SDLS_TC_AAD_BYTES));
*/
static void sdls_tc_prep_aead(const uint8_t key[AES256_KEY_BYTES],
                              const uint8_t iv_prefix[SDLS_IV_PREFIX_BYTES],
                              uint32_t rx_arsn,
                              const uint8_t *sec_frame,
                              uint8_t *aad,
                              uint8_t nonce[SDLS_GCM_IV_BYTES]) {
  sdls_build_tc_aad(sec_frame, SDLS_TC_AAD_BYTES, aad);
  /*@ ghost AfterTcAeadAad: ; */
  /*@ assert \forall integer k; 0 <= k < AES256_KEY_BYTES ==> key[k] == \at(key[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < SDLS_IV_PREFIX_BYTES ==> iv_prefix[k] == \at(iv_prefix[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < SDLS_TC_AAD_BYTES ==> sec_frame[k] == \at(sec_frame[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < SDLS_TC_AAD_BYTES ==> aad[k] == \at(sec_frame[k], Pre); */
  /*@ assert AES256_KeyFromBytes{AfterTcAeadAad}(key) == AES256_KeyFromBytes{Pre}(key); */
  /*@ assert GCM_HashSubkey{AfterTcAeadAad}(key) == GCM_HashSubkey{Pre}(key); */
  /*@ assert SdlsNonceJ0Block{AfterTcAeadAad}(iv_prefix, rx_arsn) ==
             SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn); */
  sdls_build_nonce_j0(key, iv_prefix, rx_arsn, nonce);
  /*@ ghost AfterAeadPrep: ; */
  /*@ assert AES256_KeyFromBytes{AfterAeadPrep}(key) == AES256_KeyFromBytes{Pre}(key); */
  /*@ assert GCM_HashSubkey{AfterAeadPrep}(key) == GCM_HashSubkey{Pre}(key); */
  /*@ assert GCM_KeyJ0Block{AfterAeadPrep}(key, nonce, SDLS_GCM_IV_BYTES) ==
             SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn); */
  /*@ assert \forall integer k; 0 <= k < SDLS_TC_AAD_BYTES ==> aad[k] == \at(aad[k], AfterTcAeadAad); */
  /*@ assert \forall integer k; 0 <= k < SDLS_TC_AAD_BYTES ==> aad[k] == \at(sec_frame[k], Pre); */
  /*@ assert GHASH_NumBlocks(SDLS_TC_AAD_BYTES) == 1; */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 0)  == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 0); */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 1)  == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 1); */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 2)  == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 2); */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 3)  == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 3); */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 4)  == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 4); */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 5)  == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 5); */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 6)  == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 6); */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 7)  == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 7); */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 8)  == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 8); */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 9)  == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 9); */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 10) == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 10); */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 11) == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 11); */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 12) == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 12); */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 13) == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 13); */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 14) == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 14); */
  /*@ assert GHASH_PaddedByte{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 15) == GHASH_PaddedByte{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 15); */
  /*@ assert GHASH_PaddedU64BE{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 0) ==
             GHASH_PaddedU64BE{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 0); */
  /*@ assert GHASH_PaddedU64BE{AfterAeadPrep}(aad, SDLS_TC_AAD_BYTES, 8) ==
             GHASH_PaddedU64BE{Pre}(sec_frame, SDLS_TC_AAD_BYTES, 8); */
  /*@ assert \forall gf128_t h_g, y_g;
        GHASH_Absorb{AfterAeadPrep}(h_g, y_g, aad, SDLS_TC_AAD_BYTES, 0) == y_g &&
        GHASH_Absorb{Pre}(h_g, y_g, sec_frame, SDLS_TC_AAD_BYTES, 0) == y_g; */
  /*@ assert \forall gf128_t h_g, y_g;
        GHASH_Absorb{AfterAeadPrep}(h_g, y_g, aad, SDLS_TC_AAD_BYTES, 1) ==
        GHASH_Absorb{Pre}(h_g, y_g, sec_frame, SDLS_TC_AAD_BYTES, 1); */
}

/*@
  requires SDLS_TC_AAD_BYTES + pt_len + SDLS_GCM_TAG_BYTES <= SDLS_TC_MAX_FRAME_BYTES;
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \valid_read(sec_frame + (0 .. SDLS_TC_AAD_BYTES - 1));
  requires pt_len > 0 ==> \valid_read(ct + (0 .. pt_len - 1));
  requires \valid_read(tag + (0 .. SDLS_GCM_TAG_BYTES - 1));
  requires \valid(pt_out + (0 .. SDLS_TC_MAX_PT_BYTES - 1));
  requires \separated(pt_out + (0 .. SDLS_TC_MAX_PT_BYTES - 1),
                      key + (0 .. AES256_KEY_BYTES - 1),
                      iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1),
                      sec_frame + (0 .. SDLS_TC_AAD_BYTES - 1),
                      tag + (0 .. SDLS_GCM_TAG_BYTES - 1));
  requires pt_len > 0 ==>
    \separated(pt_out + (0 .. SDLS_TC_MAX_PT_BYTES - 1), ct + (0 .. pt_len - 1));
  terminates \true;
  exits \false;
  assigns pt_out[0 .. SDLS_TC_MAX_PT_BYTES - 1];
  ensures \result == SDLS_OK || \result == SDLS_ERR_AUTH_FAILED;
  ensures \result != SDLS_OK ==>
    (\forall integer i; 0 <= i < SDLS_TC_MAX_PT_BYTES ==> pt_out[i] == 0);
  ensures \result == SDLS_OK ==>
    (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
      \at(tag[i], Pre) ==
        SdlsTcTagByte{Pre, Pre, Pre}(
          key, iv_prefix, rx_arsn, sec_frame, SDLS_TC_AAD_BYTES, ct, pt_len, i));
  ensures \result == SDLS_OK ==>
    (\let k_val = AES256_KeyFromBytes{Pre}(key);
     \let j0    = SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn);
     \forall integer i; 0 <= i < pt_len ==>
       pt_out[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), ct, i));
*/
static int32_t sdls_tc_process_aead_raw(const uint8_t key[AES256_KEY_BYTES],
                                        const uint8_t iv_prefix[SDLS_IV_PREFIX_BYTES],
                                        uint32_t rx_arsn,
                                        const uint8_t *sec_frame,
                                        const uint8_t *ct,
                                        uint32_t pt_len,
                                        const uint8_t *tag,
                                        uint8_t *pt_out) {
  int32_t gcm_rc;
  uint8_t nonce[SDLS_GCM_IV_BYTES];
  uint8_t aad[SDLS_TC_MAX_FRAME_BYTES];

  sdls_tc_prep_aead(key, iv_prefix, rx_arsn, sec_frame, aad, nonce);
  /*@ ghost AfterAeadPrep: ; */
  /*@ assert \forall integer k; 0 <= k < pt_len ==> ct[k] == \at(ct[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < SDLS_GCM_TAG_BYTES ==> tag[k] == \at(tag[k], Pre); */
  /*@ ghost
    uint32_t nb_ct = (pt_len + 15U) / 16U;
    uint32_t bi_ct;
    /@
      loop invariant 0 <= bi_ct <= nb_ct;
      loop invariant nb_ct == GHASH_NumBlocks(pt_len);
      loop invariant \forall gf128_t h_g, y_g;
        GHASH_Absorb{AfterAeadPrep}(h_g, y_g, ct, pt_len, bi_ct) ==
        GHASH_Absorb{Pre}(h_g, y_g, ct, pt_len, bi_ct);
      loop assigns bi_ct;
      loop variant nb_ct - bi_ct;
    @/
    for (bi_ct = 0U; bi_ct < nb_ct; bi_ct++) {
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 0)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 0); @/
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 1)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 1); @/
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 2)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 2); @/
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 3)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 3); @/
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 4)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 4); @/
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 5)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 5); @/
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 6)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 6); @/
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 7)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 7); @/
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 8)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 8); @/
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 9)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 9); @/
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 10) == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 10); @/
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 11) == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 11); @/
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 12) == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 12); @/
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 13) == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 13); @/
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 14) == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 14); @/
      /@ assert GHASH_PaddedByte{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 15) == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 15); @/
      /@ assert GHASH_PaddedU64BE{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16) ==
                GHASH_PaddedU64BE{Pre}(ct, pt_len, (integer)bi_ct * 16); @/
      /@ assert GHASH_PaddedU64BE{AfterAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 8) ==
                GHASH_PaddedU64BE{Pre}(ct, pt_len, (integer)bi_ct * 16 + 8); @/
      /@ assert \forall gf128_t h_g, y_g;
           GHASH_Absorb{AfterAeadPrep}(h_g, y_g, ct, pt_len, (integer)bi_ct + 1) ==
           GHASH_Absorb{Pre}(h_g, y_g, ct, pt_len, (integer)bi_ct + 1); @/
    }
  */
  /*@ assert \let h_gf = GCM_HashSubkey{Pre}(key);
             \let y0   = GF128_Zero(h_gf);
             \let y1a  = GHASH_Absorb{AfterAeadPrep}(h_gf, y0, &aad[0], SDLS_TC_AAD_BYTES, GHASH_NumBlocks(SDLS_TC_AAD_BYTES));
             \let y1p  = GHASH_Absorb{Pre}(h_gf, y0, sec_frame, SDLS_TC_AAD_BYTES, GHASH_NumBlocks(SDLS_TC_AAD_BYTES));
             y1a == y1p &&
             GHASH_Absorb{AfterAeadPrep}(h_gf, y1a, ct, pt_len, GHASH_NumBlocks(pt_len)) ==
             GHASH_Absorb{Pre}(h_gf, y1p, ct, pt_len, GHASH_NumBlocks(pt_len)); */
  /*@ assert \forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
        GCM_TagByte{AfterAeadPrep, AfterAeadPrep, AfterAeadPrep}(
          key, &nonce[0], SDLS_GCM_IV_BYTES, &aad[0], SDLS_TC_AAD_BYTES,
          ct, pt_len, i) ==
        SdlsTcTagByte{Pre, Pre, Pre}(
          key, iv_prefix, rx_arsn, sec_frame, SDLS_TC_AAD_BYTES,
          ct, pt_len, i); */
  /*@ assert \let k_val = AES256_KeyFromBytes{Pre}(key);
             \let j0    = SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn);
             \forall integer i; 0 <= i < pt_len ==>
               GCM_GctrByteKey{AfterAeadPrep}(k_val, GCM_Inc32Block(j0), ct, i) ==
               GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), ct, i); */
  gcm_rc = aes256_gcm_open(key,
                           nonce,
                           SDLS_GCM_IV_BYTES,
                           aad,
                           SDLS_TC_AAD_BYTES,
                           ct,
                           pt_len,
                           tag,
                           pt_out);
  /*@ ghost AfterTcAeadOpen: ; */
  /*@ assert gcm_rc == 0 ==>
        (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
          \at(tag[i], Pre) ==
            SdlsTcTagByte{Pre, Pre, Pre}(
              key, iv_prefix, rx_arsn, sec_frame, SDLS_TC_AAD_BYTES,
              ct, pt_len, i)); */
  /*@ assert gcm_rc == 0 ==>
        (\let k_val = AES256_KeyFromBytes{Pre}(key);
         \let j0 = SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn);
         \forall integer i; 0 <= i < pt_len ==>
           pt_out[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), ct, i)); */
  sdls_zero_nonce_aad(nonce, aad, SDLS_TC_MAX_FRAME_BYTES);
  if (gcm_rc != 0) {
    aes256_secure_zero(pt_out, SDLS_TC_MAX_PT_BYTES);
    return SDLS_ERR_AUTH_FAILED;
  }
  /*@ assert \forall integer k; 0 <= k < pt_len ==> pt_out[k] == \at(pt_out[k], AfterTcAeadOpen); */
  return SDLS_OK;
}

/*@
  requires svc <= SDLS_SVC_AEAD;
  requires SDLS_TC_AAD_BYTES + pt_len + SdlsTagLen(svc) <= SDLS_TC_MAX_FRAME_BYTES;
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \valid_read(sec_frame + (0 .. SDLS_TC_AAD_BYTES + pt_len + SdlsTagLen(svc) - 1));
  requires \valid(pt_out + (0 .. SDLS_TC_MAX_PT_BYTES - 1));
  requires \separated(pt_out + (0 .. SDLS_TC_MAX_PT_BYTES - 1),
                      key + (0 .. AES256_KEY_BYTES - 1),
                      iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1),
                      sec_frame + (0 .. SDLS_TC_AAD_BYTES + pt_len + SdlsTagLen(svc) - 1));
  terminates \true;
  exits \false;
  assigns pt_out[0 .. SDLS_TC_MAX_PT_BYTES - 1];
  ensures \result == SDLS_OK || \result == SDLS_ERR_AUTH_FAILED;
  ensures \result != SDLS_OK ==>
    (\forall integer i; 0 <= i < SDLS_TC_MAX_PT_BYTES ==> pt_out[i] == 0);
  ensures (svc == SDLS_SVC_CLEAR || svc == SDLS_SVC_ENC) ==> \result == SDLS_OK;
  ensures \result == SDLS_OK ==>
    SdlsTcCryptoOk{Pre, Pre, Pre, Here}(svc, key, iv_prefix, rx_arsn, sec_frame, pt_len, pt_out);
*/
static int32_t sdls_tc_process_crypto_raw(uint8_t svc,
                                          const uint8_t key[AES256_KEY_BYTES],
                                          const uint8_t iv_prefix[SDLS_IV_PREFIX_BYTES],
                                          uint32_t rx_arsn,
                                          const uint8_t *sec_frame,
                                          uint32_t pt_len,
                                          uint8_t *pt_out) {
  uint8_t nonce[SDLS_GCM_IV_BYTES];
  uint8_t dummy_tag[SDLS_GCM_TAG_BYTES];

  if (svc == SDLS_SVC_CLEAR) {
    sdls_copy_bytes(pt_out, sec_frame + SDLS_TC_AAD_BYTES, pt_len);
    return SDLS_OK;
  }
  if (svc == SDLS_SVC_ENC) {
    const uint8_t *ct = sec_frame + SDLS_TC_AAD_BYTES;
    sdls_build_nonce_j0(key, iv_prefix, rx_arsn, nonce);
    /*@ ghost AfterTcEncPrep: ; */
    /*@ assert \let p = ct; \forall integer k; 0 <= k < pt_len ==> p[k] == \at(p[k], Pre); */
    /*@ assert \let k_val = AES256_KeyFromBytes{Pre}(key);
               \let j0    = SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn);
               \forall integer i; 0 <= i < pt_len ==>
                 GCM_GctrByteKey{AfterTcEncPrep}(k_val, GCM_Inc32Block(j0), ct, i) ==
                 GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), ct, i); */
    (void)aes256_gcm_seal(key,
                          nonce,
                          SDLS_GCM_IV_BYTES,
                          NULL,
                          0U,
                          ct,
                          pt_len,
                          pt_out,
                          dummy_tag);
    /*@ ghost AfterTcEncOpen: ; */
    /*@ assert \let k_val = AES256_KeyFromBytes{Pre}(key);
          \let j0 = SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn);
          \forall integer i; 0 <= i < pt_len ==>
            pt_out[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), ct, i); */
    aes256_secure_zero(dummy_tag, SDLS_GCM_TAG_BYTES);
    aes256_secure_zero(nonce, SDLS_GCM_IV_BYTES);
    /*@ assert \forall integer k; 0 <= k < pt_len ==> pt_out[k] == \at(pt_out[k], AfterTcEncOpen); */
    return SDLS_OK;
  }
  if (svc == SDLS_SVC_AUTH) {
    return sdls_tc_process_auth_raw(key, iv_prefix, rx_arsn, sec_frame, pt_len, pt_out);
  }
  return sdls_tc_process_aead_raw(key,
                                  iv_prefix,
                                  rx_arsn,
                                  sec_frame,
                                  sec_frame + SDLS_TC_AAD_BYTES,
                                  pt_len,
                                  sec_frame + SDLS_TC_AAD_BYTES + pt_len,
                                  pt_out);
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  requires ekid < SDLS_MAX_KEYS;
  requires svc <= SDLS_SVC_AEAD;
  requires SDLS_TC_AAD_BYTES + pt_len + SdlsTagLen(svc) <= SDLS_TC_MAX_FRAME_BYTES;
  requires \valid_read(sec_frame + (0 .. SDLS_TC_AAD_BYTES + pt_len + SdlsTagLen(svc) - 1));
  requires \valid(pt_out + (0 .. SDLS_TC_MAX_PT_BYTES - 1));
  requires \separated(pt_out + (0 .. SDLS_TC_MAX_PT_BYTES - 1),
                      ctx,
                      sec_frame + (0 .. SDLS_TC_AAD_BYTES + pt_len + SdlsTagLen(svc) - 1));
  terminates \true;
  exits \false;
  assigns pt_out[0 .. SDLS_TC_MAX_PT_BYTES - 1];
  ensures SdlsCtxValid(ctx);
  ensures \forall integer i; 0 <= i < SDLS_MAX_SAS ==>
    ctx->sas[i].arsn == \old(ctx->sas[i].arsn);
  ensures \result == SDLS_OK || \result == SDLS_ERR_AUTH_FAILED;
  ensures \result != SDLS_OK ==>
    (\forall integer i; 0 <= i < SDLS_TC_MAX_PT_BYTES ==> pt_out[i] == 0);
  ensures \result == SDLS_OK ==>
    SdlsTcCryptoOk{Pre, Pre, Pre, Here}(
      svc, &ctx->keys[ekid].key[0], &ctx->sas[spi].iv_prefix[0],
      rx_arsn, sec_frame, pt_len, pt_out);
*/
static int32_t sdls_tc_process_crypto(const sdls_ctx_t *ctx,
                                      uint16_t spi,
                                      uint8_t svc,
                                      uint16_t ekid,
                                      uint32_t rx_arsn,
                                      const uint8_t *sec_frame,
                                      uint32_t pt_len,
                                      uint8_t *pt_out) {
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  int32_t rc = sdls_tc_process_crypto_raw(svc,
                                          ctx->keys[ekid].key,
                                          ctx->sas[spi].iv_prefix,
                                          rx_arsn,
                                          sec_frame,
                                          pt_len,
                                          pt_out);
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
        (ctx->sas[k].spi == \at(ctx->sas[k].spi, Pre) &&
         ctx->sas[k].arsnw == \at(ctx->sas[k].arsnw, Pre) &&
         ctx->sas[k].sa_state == \at(ctx->sas[k].sa_state, Pre) &&
         ctx->sas[k].service_type == \at(ctx->sas[k].service_type, Pre) &&
         ctx->sas[k].ekid == \at(ctx->sas[k].ekid, Pre) &&
         SdlsSaIvPrefixU64{Here}(ctx, k) == SdlsSaIvPrefixU64{Pre}(ctx, k) &&
         ctx->sas[k].gvcid.dir == \at(ctx->sas[k].gvcid.dir, Pre) &&
         ctx->sas[k].gvcid.tfvn == \at(ctx->sas[k].gvcid.tfvn, Pre) &&
         ctx->sas[k].gvcid.scid == \at(ctx->sas[k].gvcid.scid, Pre) &&
         ctx->sas[k].gvcid.vcid == \at(ctx->sas[k].gvcid.vcid, Pre)); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
        (ctx->keys[k].kid == \at(ctx->keys[k].kid, Pre) &&
         ctx->keys[k].key_type == \at(ctx->keys[k].key_type, Pre) &&
         ctx->keys[k].key_state == \at(ctx->keys[k].key_state, Pre)); */
  /*@ ghost
    uint32_t gk;
    /@
      loop invariant 0 <= gk <= SDLS_MAX_SAS;
      loop invariant \forall integer q; 0 <= q < gk ==> SdlsSaSlotValid(ctx, q);
      loop invariant \forall integer q; 0 <= q < gk ==>
        (\let e = ctx->sas[q].ekid;
         0 <= e < SDLS_MAX_KEYS &&
         e == \at(ctx->sas[q].ekid, Pre) &&
         ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
         ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre));
      loop assigns gk;
      loop variant SDLS_MAX_SAS - gk;
    @/
    for (gk = 0U; gk < SDLS_MAX_SAS; gk++) {
      /@ assert \let k = gk; SdlsSaSlotValid{Pre}(ctx, k); @/
      /@ assert \let k = gk; SdlsSaSlotValid(ctx, k); @/
      /@ assert \let k = gk;
         \let e = ctx->sas[k].ekid;
           0 <= e < SDLS_MAX_KEYS &&
           e == \at(ctx->sas[k].ekid, Pre) &&
           ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
           ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre); @/
    }
    /@
      loop invariant 0 <= gk <= SDLS_MAX_KEYS;
      loop invariant \forall integer q; 0 <= q < gk ==> SdlsKeySlotValid(ctx, q);
      loop assigns gk;
      loop variant SDLS_MAX_KEYS - gk;
    @/
    for (gk = 0U; gk < SDLS_MAX_KEYS; gk++) {
      /@ assert \let k = gk; SdlsKeySlotValid{Pre}(ctx, k); @/
      /@ assert \let k = gk; SdlsKeySlotValid(ctx, k); @/
    }
  */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  return rc;
}

/*@
  requires svc <= SDLS_SVC_AEAD;
  requires data_off >= SDLS_TM_HDR_BYTES + SDLS_SEC_HDR_BYTES;
  requires data_off + payload_len + SdlsTagLen(svc) + SDLS_TM_FECF_BYTES == SDLS_TM_FRAME_BYTES;
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires payload_len > 0 ==> \valid_read(payload + (0 .. payload_len - 1));
  requires \valid(frame_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires \separated(frame_out + (0 .. SDLS_TM_FRAME_BYTES - 1),
                      key + (0 .. AES256_KEY_BYTES - 1),
                      iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires payload_len > 0 ==>
    \separated(payload + (0 .. payload_len - 1),
               frame_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  terminates \true;
  exits \false;
  assigns frame_out[data_off .. SDLS_TM_FRAME_BYTES - SDLS_TM_FECF_BYTES - 1];
*/
static void sdls_tm_apply_crypto(uint8_t svc,
                                 const uint8_t key[AES256_KEY_BYTES],
                                 const uint8_t iv_prefix[SDLS_IV_PREFIX_BYTES],
                                 uint32_t arsn,
                                 uint32_t data_off,
                                 const uint8_t *payload,
                                 uint32_t payload_len,
                                 uint8_t frame_out[SDLS_TM_FRAME_BYTES]) {
  uint8_t nonce[SDLS_GCM_IV_BYTES];
  uint8_t dummy_tag[SDLS_GCM_TAG_BYTES];
  uint8_t aad[SDLS_TM_FRAME_BYTES];

  aes256_secure_zero(nonce, SDLS_GCM_IV_BYTES);
  aes256_secure_zero(dummy_tag, SDLS_GCM_TAG_BYTES);
  aes256_secure_zero(aad, SDLS_TM_FRAME_BYTES);

  if (svc == SDLS_SVC_CLEAR) {
    sdls_copy_bytes(frame_out + data_off, payload, payload_len);
  } else if (svc == SDLS_SVC_ENC) {
    sdls_build_nonce(iv_prefix, arsn, nonce);
    (void)aes256_gcm_seal(key,
                          nonce,
                          SDLS_GCM_IV_BYTES,
                          NULL,
                          0U,
                          payload,
                          payload_len,
                          frame_out + data_off,
                          dummy_tag);
  } else if (svc == SDLS_SVC_AUTH) {
    sdls_copy_bytes(frame_out + data_off, payload, payload_len);
    sdls_build_tm_aad(frame_out, data_off + payload_len, aad);
    sdls_build_nonce(iv_prefix, arsn, nonce);
    (void)aes256_gcm_seal(key,
                          nonce,
                          SDLS_GCM_IV_BYTES,
                          aad,
                          data_off + payload_len,
                          NULL,
                          0U,
                          NULL,
                          frame_out + data_off + payload_len);
  } else {
    sdls_build_tm_aad(frame_out, data_off, aad);
    sdls_build_nonce(iv_prefix, arsn, nonce);
    (void)aes256_gcm_seal(key,
                          nonce,
                          SDLS_GCM_IV_BYTES,
                          aad,
                          data_off,
                          payload,
                          payload_len,
                          frame_out + data_off,
                          frame_out + data_off + payload_len);
  }
  aes256_secure_zero(dummy_tag, SDLS_GCM_TAG_BYTES);
  aes256_secure_zero(nonce, SDLS_GCM_IV_BYTES);
  aes256_secure_zero(aad, SDLS_TM_FRAME_BYTES);
}

/*@
  requires \valid_read(hdr);
  requires CCSDS_TmHdrValid(*hdr);
  requires sec_hdr_len <= SDLS_TM_SEC_HDR_MAX_BYTES;
  requires svc <= SDLS_SVC_AEAD;
  requires SDLS_TM_HDR_BYTES + sec_hdr_len + SDLS_SEC_HDR_BYTES +
           payload_len + SdlsTagLen(svc) + SDLS_TM_FECF_BYTES == SDLS_TM_FRAME_BYTES;
  requires sec_hdr_len > 0 ==> \valid_read(sec_hdr + (0 .. sec_hdr_len - 1));
  requires payload_len > 0 ==> \valid_read(payload + (0 .. payload_len - 1));
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \valid(frame_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires \separated(frame_out + (0 .. SDLS_TM_FRAME_BYTES - 1),
                      hdr,
                      key + (0 .. AES256_KEY_BYTES - 1),
                      iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires sec_hdr_len > 0 ==>
    \separated(sec_hdr + (0 .. sec_hdr_len - 1),
               frame_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires payload_len > 0 ==>
    \separated(payload + (0 .. payload_len - 1),
               frame_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  terminates \true;
  exits \false;
  assigns frame_out[0 .. SDLS_TM_FRAME_BYTES - 1];
  ensures CCSDS_LoadU16BE(frame_out[SDLS_TM_FRAME_BYTES - 2],
                          frame_out[SDLS_TM_FRAME_BYTES - 1]) ==
            CCSDS_Crc16Acc(frame_out, SDLS_TM_FRAME_BYTES - 2);
  ensures (frame_out[0] >> 6) == 0;
  ensures frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len]     == (uint8_t)(spi / 256);
  ensures frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 1] == (uint8_t)(spi % 256);
  ensures frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 2] == (uint8_t)((arsn >> 24U) & 0xFFU);
  ensures frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 3] == (uint8_t)((arsn >> 16U) & 0xFFU);
  ensures frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 4] == (uint8_t)((arsn >>  8U) & 0xFFU);
  ensures frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 5] == (uint8_t)( arsn         & 0xFFU);
*/
static void sdls_tm_build_frame_raw(const ccsds_tm_hdr_t *hdr,
                                    const uint8_t *sec_hdr,
                                    uint32_t sec_hdr_len,
                                    uint16_t spi,
                                    uint32_t arsn,
                                    uint8_t svc,
                                    const uint8_t key[AES256_KEY_BYTES],
                                    const uint8_t iv_prefix[SDLS_IV_PREFIX_BYTES],
                                    const uint8_t *payload,
                                    uint32_t payload_len,
                                    uint8_t frame_out[SDLS_TM_FRAME_BYTES]) {
  uint32_t sec_off = SDLS_TM_HDR_BYTES + sec_hdr_len;
  uint32_t data_off = sec_off + SDLS_SEC_HDR_BYTES;
  uint32_t w0;
  uint32_t w2;
  uint16_t fecf;
  size_t body_len = (size_t)(SDLS_TM_FRAME_BYTES - SDLS_TM_FECF_BYTES);

  w0 = (uint32_t)hdr->scid * 16U +
       (uint32_t)hdr->vcid * 2U +
       (uint32_t)hdr->ocf_flag;
  w2 = (uint32_t)hdr->sec_hdr_flag * 32768U +
       (uint32_t)hdr->sync_flag * 16384U +
       (uint32_t)hdr->pkt_order_flag * 8192U +
       (uint32_t)hdr->seg_len_id * 2048U +
       (uint32_t)hdr->fhp;

  frame_out[0] = (uint8_t)((w0 / 256U) & 0x3FU);
  /*@ assert frame_out[0] < 64; */
  /*@ assert (frame_out[0] >> 6) == 0; */
  /*@ ghost AfterHdr0: ; */
  frame_out[1] = (uint8_t)(w0 % 256U);
  frame_out[2] = hdr->mc_frame_cnt;
  frame_out[3] = hdr->vc_frame_cnt;
  frame_out[4] = (uint8_t)(w2 / 256U);
  frame_out[5] = (uint8_t)(w2 % 256U);

  if (sec_hdr_len > 0U) {
    sdls_copy_bytes(frame_out + SDLS_TM_HDR_BYTES, sec_hdr, sec_hdr_len);
  }

  frame_out[sec_off]      = (uint8_t)(spi / 256U);
  frame_out[sec_off + 1U] = (uint8_t)(spi % 256U);
  frame_out[sec_off + 2U] = (uint8_t)((arsn >> 24U) & 0xFFU);
  frame_out[sec_off + 3U] = (uint8_t)((arsn >> 16U) & 0xFFU);
  frame_out[sec_off + 4U] = (uint8_t)((arsn >>  8U) & 0xFFU);
  frame_out[sec_off + 5U] = (uint8_t)( arsn         & 0xFFU);
  /*@ ghost AfterTmSecHdr: ; */

  sdls_tm_apply_crypto(svc,
                       key,
                       iv_prefix,
                       arsn,
                       data_off,
                       payload,
                       payload_len,
                       frame_out);

  /*@ assert frame_out[0] == \at(frame_out[0], AfterHdr0); */
  /*@ assert \forall integer k; 0 <= k < SDLS_SEC_HDR_BYTES ==>
        frame_out[sec_off + k] == \at(frame_out[sec_off + k], AfterTmSecHdr); */
  fecf = ccsds_crc16_ccitt(frame_out, body_len);
  /*@ ghost BeforeFecf: ; */
  frame_out[body_len]      = (uint8_t)(fecf / 256U);
  frame_out[body_len + 1U] = (uint8_t)(fecf % 256U);
  /*@ ghost
    size_t gi;
    /@
      loop invariant 0 <= gi <= body_len;
      loop invariant CCSDS_Crc16Acc{Here}(frame_out, gi) ==
                     CCSDS_Crc16Acc{BeforeFecf}(frame_out, gi);
      loop assigns gi;
      loop variant body_len - gi;
    @/
    for (gi = 0U; gi < body_len; gi++) {
      /@ assert \let idx = gi; frame_out[idx] == \at(frame_out[idx], BeforeFecf); @/
    }
  */
  /*@ assert frame_out[0] == \at(frame_out[0], BeforeFecf) && frame_out[0] < 64 && (frame_out[0] >> 6) == 0; */
  /*@ assert \forall integer k; 0 <= k < SDLS_SEC_HDR_BYTES ==>
        frame_out[sec_off + k] == \at(frame_out[sec_off + k], BeforeFecf); */
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  requires ekid < SDLS_MAX_KEYS;
  requires \valid_read(hdr);
  requires CCSDS_TmHdrValid(*hdr);
  requires sec_hdr_len <= SDLS_TM_SEC_HDR_MAX_BYTES;
  requires svc <= SDLS_SVC_AEAD;
  requires SDLS_TM_HDR_BYTES + sec_hdr_len + SDLS_SEC_HDR_BYTES +
           payload_len + SdlsTagLen(svc) + SDLS_TM_FECF_BYTES == SDLS_TM_FRAME_BYTES;
  requires sec_hdr_len > 0 ==> \valid_read(sec_hdr + (0 .. sec_hdr_len - 1));
  requires payload_len > 0 ==> \valid_read(payload + (0 .. payload_len - 1));
  requires \valid(frame_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires \separated(frame_out + (0 .. SDLS_TM_FRAME_BYTES - 1), ctx, hdr);
  requires sec_hdr_len > 0 ==>
    \separated(sec_hdr + (0 .. sec_hdr_len - 1), frame_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires payload_len > 0 ==>
    \separated(payload + (0 .. payload_len - 1), frame_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  terminates \true;
  exits \false;
  assigns frame_out[0 .. SDLS_TM_FRAME_BYTES - 1];
  ensures SdlsCtxValid(ctx);
  ensures \forall integer i; 0 <= i < SDLS_MAX_SAS ==>
    ctx->sas[i].arsn == \old(ctx->sas[i].arsn);
  ensures CCSDS_LoadU16BE(frame_out[SDLS_TM_FRAME_BYTES - 2],
                          frame_out[SDLS_TM_FRAME_BYTES - 1]) ==
            CCSDS_Crc16Acc(frame_out, SDLS_TM_FRAME_BYTES - 2);
  ensures (frame_out[0] >> 6) == 0;
  ensures frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len]     == (uint8_t)(spi / 256);
  ensures frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 1] == (uint8_t)(spi % 256);
  ensures frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 2] == (uint8_t)((arsn >> 24U) & 0xFFU);
  ensures frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 3] == (uint8_t)((arsn >> 16U) & 0xFFU);
  ensures frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 4] == (uint8_t)((arsn >>  8U) & 0xFFU);
  ensures frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 5] == (uint8_t)( arsn         & 0xFFU);
*/
static void sdls_tm_build_frame(const sdls_ctx_t *ctx,
                                const ccsds_tm_hdr_t *hdr,
                                const uint8_t *sec_hdr,
                                uint32_t sec_hdr_len,
                                uint16_t spi,
                                uint32_t arsn,
                                uint8_t svc,
                                uint16_t ekid,
                                const uint8_t *payload,
                                uint32_t payload_len,
                                uint8_t frame_out[SDLS_TM_FRAME_BYTES]) {
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  sdls_tm_build_frame_raw(hdr, sec_hdr, sec_hdr_len, spi, arsn, svc,
                          ctx->keys[ekid].key, ctx->sas[spi].iv_prefix,
                          payload, payload_len, frame_out);
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
        (ctx->sas[k].spi == \at(ctx->sas[k].spi, Pre) &&
         ctx->sas[k].arsnw == \at(ctx->sas[k].arsnw, Pre) &&
         ctx->sas[k].sa_state == \at(ctx->sas[k].sa_state, Pre) &&
         ctx->sas[k].service_type == \at(ctx->sas[k].service_type, Pre) &&
         ctx->sas[k].ekid == \at(ctx->sas[k].ekid, Pre) &&
         SdlsSaIvPrefixU64{Here}(ctx, k) == SdlsSaIvPrefixU64{Pre}(ctx, k) &&
         ctx->sas[k].gvcid.dir == \at(ctx->sas[k].gvcid.dir, Pre) &&
         ctx->sas[k].gvcid.tfvn == \at(ctx->sas[k].gvcid.tfvn, Pre) &&
         ctx->sas[k].gvcid.scid == \at(ctx->sas[k].gvcid.scid, Pre) &&
         ctx->sas[k].gvcid.vcid == \at(ctx->sas[k].gvcid.vcid, Pre)); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
        (ctx->keys[k].kid == \at(ctx->keys[k].kid, Pre) &&
         ctx->keys[k].key_type == \at(ctx->keys[k].key_type, Pre) &&
         ctx->keys[k].key_state == \at(ctx->keys[k].key_state, Pre)); */
  /*@ ghost
    uint32_t gk;
    /@
      loop invariant 0 <= gk <= SDLS_MAX_SAS;
      loop invariant \forall integer q; 0 <= q < gk ==> SdlsSaSlotValid(ctx, q);
      loop invariant \forall integer q; 0 <= q < gk ==>
        (\let e = ctx->sas[q].ekid;
         0 <= e < SDLS_MAX_KEYS &&
         e == \at(ctx->sas[q].ekid, Pre) &&
         ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
         ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre));
      loop assigns gk;
      loop variant SDLS_MAX_SAS - gk;
    @/
    for (gk = 0U; gk < SDLS_MAX_SAS; gk++) {
      /@ assert \let k = gk; SdlsSaSlotValid{Pre}(ctx, k); @/
      /@ assert \let k = gk; SdlsSaSlotValid(ctx, k); @/
      /@ assert \let k = gk;
         \let e = ctx->sas[k].ekid;
           0 <= e < SDLS_MAX_KEYS &&
           e == \at(ctx->sas[k].ekid, Pre) &&
           ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
           ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre); @/
    }
    /@
      loop invariant 0 <= gk <= SDLS_MAX_KEYS;
      loop invariant \forall integer q; 0 <= q < gk ==> SdlsKeySlotValid(ctx, q);
      loop assigns gk;
      loop variant SDLS_MAX_KEYS - gk;
    @/
    for (gk = 0U; gk < SDLS_MAX_KEYS; gk++) {
      /@ assert \let k = gk; SdlsKeySlotValid{Pre}(ctx, k); @/
      /@ assert \let k = gk; SdlsKeySlotValid(ctx, k); @/
    }
  */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires data_off >= SDLS_TM_HDR_BYTES + SDLS_SEC_HDR_BYTES;
  requires mac_off >= data_off;
  requires mac_off + SDLS_GCM_TAG_BYTES + SDLS_TM_FECF_BYTES == SDLS_TM_FRAME_BYTES;
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \valid_read(frame + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires \valid(pt_out + (0 .. SDLS_TM_MAX_PT_BYTES - 1));
  requires \separated(pt_out + (0 .. SDLS_TM_MAX_PT_BYTES - 1),
                      key + (0 .. AES256_KEY_BYTES - 1),
                      iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1),
                      frame + (0 .. SDLS_TM_FRAME_BYTES - 1));
  terminates \true;
  exits \false;
  assigns pt_out[0 .. SDLS_TM_MAX_PT_BYTES - 1];
  ensures \result == SDLS_OK || \result == SDLS_ERR_AUTH_FAILED;
  ensures \result != SDLS_OK ==>
    (\forall integer i; 0 <= i < SDLS_TM_MAX_PT_BYTES ==> pt_out[i] == 0);
  ensures \result == SDLS_OK ==>
    SdlsTmCryptoOk{Pre, Pre, Pre, Here}((uint8_t)SDLS_SVC_AUTH, key, iv_prefix, rx_arsn, frame, data_off, mac_off, pt_out);
*/
static int32_t sdls_tm_process_auth_raw(const uint8_t key[AES256_KEY_BYTES],
                                        const uint8_t iv_prefix[SDLS_IV_PREFIX_BYTES],
                                        uint32_t rx_arsn,
                                        const uint8_t *frame,
                                        uint32_t data_off,
                                        uint32_t mac_off,
                                        uint8_t *pt_out) {
  int32_t gcm_rc;
  uint32_t pt_len = mac_off - data_off;
  uint8_t nonce[SDLS_GCM_IV_BYTES];
  uint8_t aad[SDLS_TM_FRAME_BYTES];

  sdls_build_tm_aad(frame, mac_off, aad);
  /*@ ghost AfterTmAuthAad: ; */
  /*@ assert \forall integer k; 0 <= k < AES256_KEY_BYTES ==> key[k] == \at(key[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < SDLS_IV_PREFIX_BYTES ==> iv_prefix[k] == \at(iv_prefix[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < SDLS_TM_FRAME_BYTES ==> frame[k] == \at(frame[k], Pre); */
  /*@ assert AES256_KeyFromBytes{AfterTmAuthAad}(key) == AES256_KeyFromBytes{Pre}(key); */
  /*@ assert GCM_HashSubkey{AfterTmAuthAad}(key) == GCM_HashSubkey{Pre}(key); */
  /*@ assert SdlsNonceJ0Block{AfterTmAuthAad}(iv_prefix, rx_arsn) ==
             SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn); */
  sdls_build_nonce_j0(key, iv_prefix, rx_arsn, nonce);
  /*@ ghost AfterTmAuthPrep: ; */
  /*@ assert AES256_KeyFromBytes{AfterTmAuthPrep}(key) == AES256_KeyFromBytes{Pre}(key); */
  /*@ assert GCM_HashSubkey{AfterTmAuthPrep}(key) == GCM_HashSubkey{Pre}(key); */
  /*@ assert GCM_KeyJ0Block{AfterTmAuthPrep}(key, &nonce[0], SDLS_GCM_IV_BYTES) ==
             SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn); */
  /*@ assert \forall integer k; 0 <= k < mac_off ==> aad[k] == \at(aad[k], AfterTmAuthAad); */
  /*@ assert \forall integer k; 0 <= k < mac_off ==>
        aad[k] == SdlsTmAadByte{Pre}(frame, mac_off, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_TM_FRAME_BYTES ==>
        frame[k] == \at(frame[k], AfterTmAuthAad); */
  /*@ assert \forall integer k; 0 <= k < SDLS_TM_FRAME_BYTES ==>
        frame[k] == \at(frame[k], Pre); */
  /*@ ghost
    uint32_t nb = (mac_off + 15U) / 16U;
    uint32_t bi;
    /@
      loop invariant 0 <= bi <= nb;
      loop invariant nb == GHASH_NumBlocks(mac_off);
      loop invariant \forall gf128_t h_g, y_g;
        GHASH_Absorb{AfterTmAuthPrep}(h_g, y_g, &aad[0], mac_off, bi) ==
        SdlsTmGhashAbsorb{Pre}(h_g, y_g, frame, mac_off, bi);
      loop assigns bi;
      loop variant nb - bi;
    @/
    for (bi = 0U; bi < nb; bi++) {
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 0)  == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 0); @/
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 1)  == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 1); @/
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 2)  == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 2); @/
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 3)  == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 3); @/
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 4)  == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 4); @/
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 5)  == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 5); @/
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 6)  == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 6); @/
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 7)  == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 7); @/
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 8)  == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 8); @/
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 9)  == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 9); @/
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 10) == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 10); @/
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 11) == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 11); @/
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 12) == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 12); @/
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 13) == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 13); @/
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 14) == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 14); @/
      /@ assert GHASH_PaddedByte{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 15) == SdlsTmAadByte{Pre}(frame, mac_off, (integer)bi * 16 + 15); @/
      /@ assert GHASH_PaddedU64BE{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16) ==
                SdlsTmAadU64BE{Pre}(frame, mac_off, (integer)bi * 16); @/
      /@ assert GHASH_PaddedU64BE{AfterTmAuthPrep}(&aad[0], mac_off, (integer)bi * 16 + 8) ==
                SdlsTmAadU64BE{Pre}(frame, mac_off, (integer)bi * 16 + 8); @/
      /@ assert \forall gf128_t h_g, y_g;
           GHASH_Absorb{AfterTmAuthPrep}(h_g, y_g, &aad[0], mac_off, (integer)bi + 1) ==
           SdlsTmGhashAbsorb{Pre}(h_g, y_g, frame, mac_off, (integer)bi + 1); @/
    }
  */
  /*@ assert GHASH_NumBlocks(0) == 0; */
  /*@ assert \forall gf128_t h_g, y_g;
        GHASH_Absorb{AfterTmAuthPrep}(h_g, y_g, (uint8_t *)\null, 0, 0) ==
        GHASH_Absorb{Pre}(h_g, y_g, (uint8_t *)\null, 0, 0); */
  /*@ assert \let h_gf = GCM_HashSubkey{Pre}(key);
             \let y0   = GF128_Zero(h_gf);
             GHASH_Absorb{AfterTmAuthPrep}(h_gf, y0, &aad[0], mac_off, GHASH_NumBlocks(mac_off)) ==
             SdlsTmGhashAbsorb{Pre}(h_gf, y0, frame, mac_off, GHASH_NumBlocks(mac_off)); */
  /*@ assert \forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
        GCM_TagByte{AfterTmAuthPrep, AfterTmAuthPrep, AfterTmAuthPrep}(
          key, &nonce[0], SDLS_GCM_IV_BYTES, &aad[0], mac_off, (uint8_t *)\null, 0, i) ==
        SdlsTmTagByte{Pre, Pre, Pre}(
          key, iv_prefix, rx_arsn, frame, mac_off, (uint8_t *)\null, 0, i); */
  gcm_rc = aes256_gcm_open(key,
                           nonce,
                           SDLS_GCM_IV_BYTES,
                           aad,
                           mac_off,
                           NULL,
                           0U,
                           frame + mac_off,
                           NULL);
  /*@ ghost AfterTmAuthOpen: ; */
  /*@ assert \forall integer i; 0 <= i < pt_len ==>
        frame[data_off + i] == \at(frame[data_off + i], AfterTmAuthPrep); */
  /*@ assert \forall integer i; 0 <= i < pt_len ==>
        frame[data_off + i] == \at(frame[data_off + i], Pre); */
  /*@ assert gcm_rc == 0 ==>
        (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
          \at(frame[mac_off + i], Pre) ==
            SdlsTmTagByte{Pre, Pre, Pre}(
              key, iv_prefix, rx_arsn, frame, mac_off, (uint8_t *)\null, 0, i)); */
  if (gcm_rc != 0) {
    sdls_zero_nonce_aad(nonce, aad, SDLS_TM_FRAME_BYTES);
    aes256_secure_zero(pt_out, SDLS_TM_MAX_PT_BYTES);
    return SDLS_ERR_AUTH_FAILED;
  }
  sdls_copy_bytes(pt_out, frame + data_off, pt_len);
  /*@ ghost AfterTmAuthCopy: ; */
  /*@ assert \forall integer i; 0 <= i < pt_len ==>
        pt_out[i] == \at(frame[data_off + i], Pre); */
  sdls_zero_nonce_aad(nonce, aad, SDLS_TM_FRAME_BYTES);
  /*@ assert \forall integer i; 0 <= i < pt_len ==>
        pt_out[i] == \at(pt_out[i], AfterTmAuthCopy); */
  /*@ assert \forall integer i; 0 <= i < pt_len ==>
        pt_out[i] == \at(frame[data_off + i], Pre); */
  return SDLS_OK;
}

/*@
  requires data_off >= SDLS_TM_HDR_BYTES + SDLS_SEC_HDR_BYTES && data_off <= SDLS_TM_FRAME_BYTES;
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \valid_read(frame + (0 .. data_off - 1));
  requires \valid(aad + (0 .. data_off - 1));
  requires \valid(nonce + (0 .. SDLS_GCM_IV_BYTES - 1));
  requires \separated(aad + (0 .. data_off - 1),
                      nonce + (0 .. SDLS_GCM_IV_BYTES - 1),
                      key + (0 .. AES256_KEY_BYTES - 1),
                      iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1),
                      frame + (0 .. data_off - 1));
  terminates \true;
  exits \false;
  assigns aad[0 .. data_off - 1], nonce[0 .. SDLS_GCM_IV_BYTES - 1];
  ensures AES256_KeyFromBytes{Here}(key) == AES256_KeyFromBytes{Pre}(key);
  ensures GCM_HashSubkey{Here}(key) == GCM_HashSubkey{Pre}(key);
  ensures GCM_KeyJ0Block{Here}(key, nonce, SDLS_GCM_IV_BYTES) ==
          SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn);
  ensures \forall gf128_t h_g, y_g;
    GHASH_Absorb{Here}(h_g, y_g, aad, data_off, GHASH_NumBlocks(data_off)) ==
    SdlsTmGhashAbsorb{Pre}(h_g, y_g, frame, data_off, GHASH_NumBlocks(data_off));
*/
static void sdls_tm_prep_aead(const uint8_t key[AES256_KEY_BYTES],
                              const uint8_t iv_prefix[SDLS_IV_PREFIX_BYTES],
                              uint32_t rx_arsn,
                              const uint8_t *frame,
                              uint32_t data_off,
                              uint8_t *aad,
                              uint8_t nonce[SDLS_GCM_IV_BYTES]) {
  sdls_build_tm_aad(frame, data_off, aad);
  /*@ ghost AfterTmAeadAad: ; */
  /*@ assert \forall integer k; 0 <= k < AES256_KEY_BYTES ==> key[k] == \at(key[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < SDLS_IV_PREFIX_BYTES ==> iv_prefix[k] == \at(iv_prefix[k], Pre); */
  /*@ assert AES256_KeyFromBytes{AfterTmAeadAad}(key) == AES256_KeyFromBytes{Pre}(key); */
  /*@ assert GCM_HashSubkey{AfterTmAeadAad}(key) == GCM_HashSubkey{Pre}(key); */
  /*@ assert SdlsNonceJ0Block{AfterTmAeadAad}(iv_prefix, rx_arsn) ==
             SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn); */
  sdls_build_nonce_j0(key, iv_prefix, rx_arsn, nonce);
  /*@ ghost AfterTmAeadPrep: ; */
  /*@ assert AES256_KeyFromBytes{AfterTmAeadPrep}(key) == AES256_KeyFromBytes{Pre}(key); */
  /*@ assert GCM_HashSubkey{AfterTmAeadPrep}(key) == GCM_HashSubkey{Pre}(key); */
  /*@ assert GCM_KeyJ0Block{AfterTmAeadPrep}(key, nonce, SDLS_GCM_IV_BYTES) ==
             SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn); */
  /*@ assert \forall integer k; 0 <= k < data_off ==> aad[k] == \at(aad[k], AfterTmAeadAad); */
  /*@ assert \forall integer k; 0 <= k < data_off ==>
        aad[k] == SdlsTmAadByte{Pre}(frame, data_off, k); */
  /*@ ghost
    uint32_t nb = (data_off + 15U) / 16U;
    uint32_t bi;
    /@
      loop invariant 0 <= bi <= nb;
      loop invariant nb == GHASH_NumBlocks(data_off);
      loop invariant \forall gf128_t h_g, y_g;
        GHASH_Absorb{AfterTmAeadPrep}(h_g, y_g, aad, data_off, bi) ==
        SdlsTmGhashAbsorb{Pre}(h_g, y_g, frame, data_off, bi);
      loop assigns bi;
      loop variant nb - bi;
    @/
    for (bi = 0U; bi < nb; bi++) {
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 0)  == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 0); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 1)  == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 1); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 2)  == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 2); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 3)  == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 3); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 4)  == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 4); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 5)  == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 5); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 6)  == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 6); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 7)  == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 7); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 8)  == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 8); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 9)  == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 9); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 10) == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 10); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 11) == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 11); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 12) == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 12); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 13) == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 13); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 14) == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 14); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 15) == SdlsTmAadByte{Pre}(frame, data_off, (integer)bi * 16 + 15); @/
      /@ assert GHASH_PaddedU64BE{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16) ==
                SdlsTmAadU64BE{Pre}(frame, data_off, (integer)bi * 16); @/
      /@ assert GHASH_PaddedU64BE{AfterTmAeadPrep}(aad, data_off, (integer)bi * 16 + 8) ==
                SdlsTmAadU64BE{Pre}(frame, data_off, (integer)bi * 16 + 8); @/
      /@ assert \forall gf128_t h_g, y_g;
           GHASH_Absorb{AfterTmAeadPrep}(h_g, y_g, aad, data_off, (integer)bi + 1) ==
           SdlsTmGhashAbsorb{Pre}(h_g, y_g, frame, data_off, (integer)bi + 1); @/
    }
  */
}

/*@
  requires data_off >= SDLS_TM_HDR_BYTES + SDLS_SEC_HDR_BYTES;
  requires mac_off >= data_off;
  requires mac_off + SDLS_GCM_TAG_BYTES + SDLS_TM_FECF_BYTES == SDLS_TM_FRAME_BYTES;
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \valid_read(frame + (0 .. data_off - 1));
  requires mac_off > data_off ==> \valid_read(ct + (0 .. (mac_off - data_off) - 1));
  requires \valid_read(tag + (0 .. SDLS_GCM_TAG_BYTES - 1));
  requires \valid(pt_out + (0 .. SDLS_TM_MAX_PT_BYTES - 1));
  requires \separated(pt_out + (0 .. SDLS_TM_MAX_PT_BYTES - 1),
                      key + (0 .. AES256_KEY_BYTES - 1),
                      iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1),
                      frame + (0 .. data_off - 1),
                      tag + (0 .. SDLS_GCM_TAG_BYTES - 1));
  requires mac_off > data_off ==>
    \separated(pt_out + (0 .. SDLS_TM_MAX_PT_BYTES - 1), ct + (0 .. (mac_off - data_off) - 1));
  terminates \true;
  exits \false;
  assigns pt_out[0 .. SDLS_TM_MAX_PT_BYTES - 1];
  ensures \result == SDLS_OK || \result == SDLS_ERR_AUTH_FAILED;
  ensures \result != SDLS_OK ==>
    (\forall integer i; 0 <= i < SDLS_TM_MAX_PT_BYTES ==> pt_out[i] == 0);
  ensures \result == SDLS_OK ==>
    (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
      \at(tag[i], Pre) ==
        SdlsTmTagByte{Pre, Pre, Pre}(
          key, iv_prefix, rx_arsn, frame, data_off, ct, mac_off - data_off, i));
  ensures \result == SDLS_OK ==>
    (\let k_val = AES256_KeyFromBytes{Pre}(key);
     \let j0    = SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn);
     \forall integer i; 0 <= i < mac_off - data_off ==>
       pt_out[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), ct, i));
*/
static int32_t sdls_tm_process_aead_raw(const uint8_t key[AES256_KEY_BYTES],
                                        const uint8_t iv_prefix[SDLS_IV_PREFIX_BYTES],
                                        uint32_t rx_arsn,
                                        const uint8_t *frame,
                                        uint32_t data_off,
                                        uint32_t mac_off,
                                        const uint8_t *ct,
                                        const uint8_t *tag,
                                        uint8_t *pt_out) {
  int32_t gcm_rc;
  uint32_t pt_len = mac_off - data_off;
  uint8_t nonce[SDLS_GCM_IV_BYTES];
  uint8_t aad[SDLS_TM_FRAME_BYTES];

  sdls_tm_prep_aead(key, iv_prefix, rx_arsn, frame, data_off, aad, nonce);
  /*@ ghost AfterTmAeadPrep: ; */
  /*@ assert \forall integer k; 0 <= k < pt_len ==> ct[k] == \at(ct[k], Pre); */
  /*@ assert \forall integer k; 0 <= k < SDLS_GCM_TAG_BYTES ==> tag[k] == \at(tag[k], Pre); */
  /*@ ghost
    uint32_t nb_ct = (pt_len + 15U) / 16U;
    uint32_t bi_ct;
    /@
      loop invariant 0 <= bi_ct <= nb_ct;
      loop invariant nb_ct == GHASH_NumBlocks(pt_len);
      loop invariant \forall gf128_t h_g, y_g;
        GHASH_Absorb{AfterTmAeadPrep}(h_g, y_g, ct, pt_len, bi_ct) ==
        GHASH_Absorb{Pre}(h_g, y_g, ct, pt_len, bi_ct);
      loop assigns bi_ct;
      loop variant nb_ct - bi_ct;
    @/
    for (bi_ct = 0U; bi_ct < nb_ct; bi_ct++) {
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 0)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 0); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 1)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 1); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 2)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 2); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 3)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 3); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 4)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 4); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 5)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 5); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 6)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 6); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 7)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 7); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 8)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 8); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 9)  == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 9); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 10) == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 10); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 11) == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 11); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 12) == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 12); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 13) == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 13); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 14) == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 14); @/
      /@ assert GHASH_PaddedByte{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 15) == GHASH_PaddedByte{Pre}(ct, pt_len, (integer)bi_ct * 16 + 15); @/
      /@ assert GHASH_PaddedU64BE{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16) ==
                GHASH_PaddedU64BE{Pre}(ct, pt_len, (integer)bi_ct * 16); @/
      /@ assert GHASH_PaddedU64BE{AfterTmAeadPrep}(ct, pt_len, (integer)bi_ct * 16 + 8) ==
                GHASH_PaddedU64BE{Pre}(ct, pt_len, (integer)bi_ct * 16 + 8); @/
      /@ assert \forall gf128_t h_g, y_g;
           GHASH_Absorb{AfterTmAeadPrep}(h_g, y_g, ct, pt_len, (integer)bi_ct + 1) ==
           GHASH_Absorb{Pre}(h_g, y_g, ct, pt_len, (integer)bi_ct + 1); @/
    }
  */
  /*@ assert \let h_gf = GCM_HashSubkey{Pre}(key);
             \let y0   = GF128_Zero(h_gf);
             \let y1a  = GHASH_Absorb{AfterTmAeadPrep}(h_gf, y0, &aad[0], data_off, GHASH_NumBlocks(data_off));
             \let y1p  = SdlsTmGhashAbsorb{Pre}(h_gf, y0, frame, data_off, GHASH_NumBlocks(data_off));
             y1a == y1p &&
             GHASH_Absorb{AfterTmAeadPrep}(h_gf, y1a, ct, pt_len, GHASH_NumBlocks(pt_len)) ==
             GHASH_Absorb{Pre}(h_gf, y1p, ct, pt_len, GHASH_NumBlocks(pt_len)); */
  /*@ assert \forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
        GCM_TagByte{AfterTmAeadPrep, AfterTmAeadPrep, AfterTmAeadPrep}(
          key, &nonce[0], SDLS_GCM_IV_BYTES, &aad[0], data_off,
          ct, pt_len, i) ==
        SdlsTmTagByte{Pre, Pre, Pre}(
          key, iv_prefix, rx_arsn, frame, data_off,
          ct, pt_len, i); */
  /*@ assert \let k_val = AES256_KeyFromBytes{Pre}(key);
             \let j0    = SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn);
             \forall integer i; 0 <= i < pt_len ==>
               GCM_GctrByteKey{AfterTmAeadPrep}(k_val, GCM_Inc32Block(j0), ct, i) ==
               GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), ct, i); */
  gcm_rc = aes256_gcm_open(key,
                           nonce,
                           SDLS_GCM_IV_BYTES,
                           aad,
                           data_off,
                           ct,
                           pt_len,
                           tag,
                           pt_out);
  /*@ ghost AfterTmAeadOpen: ; */
  /*@ assert gcm_rc == 0 ==>
        (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
          \at(tag[i], Pre) ==
            SdlsTmTagByte{Pre, Pre, Pre}(
              key, iv_prefix, rx_arsn, frame, data_off,
              ct, pt_len, i)); */
  /*@ assert gcm_rc == 0 ==>
        (\let k_val = AES256_KeyFromBytes{Pre}(key);
         \let j0 = SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn);
         \forall integer i; 0 <= i < pt_len ==>
           pt_out[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), ct, i)); */
  sdls_zero_nonce_aad(nonce, aad, SDLS_TM_FRAME_BYTES);
  if (gcm_rc != 0) {
    aes256_secure_zero(pt_out, SDLS_TM_MAX_PT_BYTES);
    return SDLS_ERR_AUTH_FAILED;
  }
  /*@ assert \forall integer k; 0 <= k < pt_len ==> pt_out[k] == \at(pt_out[k], AfterTmAeadOpen); */
  return SDLS_OK;
}

/*@
  requires svc <= SDLS_SVC_AEAD;
  requires data_off >= SDLS_TM_HDR_BYTES + SDLS_SEC_HDR_BYTES;
  requires mac_off >= data_off;
  requires mac_off + SdlsTagLen(svc) + SDLS_TM_FECF_BYTES == SDLS_TM_FRAME_BYTES;
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \valid_read(frame + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires \valid(pt_out + (0 .. SDLS_TM_MAX_PT_BYTES - 1));
  requires \separated(pt_out + (0 .. SDLS_TM_MAX_PT_BYTES - 1),
                      key + (0 .. AES256_KEY_BYTES - 1),
                      iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1),
                      frame + (0 .. SDLS_TM_FRAME_BYTES - 1));
  terminates \true;
  exits \false;
  assigns pt_out[0 .. SDLS_TM_MAX_PT_BYTES - 1];
  ensures \result == SDLS_OK || \result == SDLS_ERR_AUTH_FAILED;
  ensures \result != SDLS_OK ==>
    (\forall integer i; 0 <= i < SDLS_TM_MAX_PT_BYTES ==> pt_out[i] == 0);
  ensures (svc == SDLS_SVC_CLEAR || svc == SDLS_SVC_ENC) ==> \result == SDLS_OK;
  ensures \result == SDLS_OK ==>
    SdlsTmCryptoOk{Pre, Pre, Pre, Here}(svc, key, iv_prefix, rx_arsn, frame, data_off, mac_off, pt_out);
*/
static int32_t sdls_tm_process_crypto_raw(uint8_t svc,
                                          const uint8_t key[AES256_KEY_BYTES],
                                          const uint8_t iv_prefix[SDLS_IV_PREFIX_BYTES],
                                          uint32_t rx_arsn,
                                          const uint8_t *frame,
                                          uint32_t data_off,
                                          uint32_t mac_off,
                                          uint8_t *pt_out) {
  uint32_t pt_len = mac_off - data_off;
  uint8_t nonce[SDLS_GCM_IV_BYTES];
  uint8_t dummy_tag[SDLS_GCM_TAG_BYTES];

  if (svc == SDLS_SVC_CLEAR) {
    sdls_copy_bytes(pt_out, frame + data_off, pt_len);
    return SDLS_OK;
  }
  if (svc == SDLS_SVC_ENC) {
    const uint8_t *ct = frame + data_off;
    sdls_build_nonce_j0(key, iv_prefix, rx_arsn, nonce);
    /*@ ghost AfterTmEncPrep: ; */
    /*@ assert \let p = ct; \forall integer k; 0 <= k < pt_len ==> p[k] == \at(p[k], Pre); */
    /*@ assert \let k_val = AES256_KeyFromBytes{Pre}(key);
               \let j0    = SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn);
               \forall integer i; 0 <= i < pt_len ==>
                 GCM_GctrByteKey{AfterTmEncPrep}(k_val, GCM_Inc32Block(j0), ct, i) ==
                 GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), ct, i); */
    (void)aes256_gcm_seal(key,
                          nonce,
                          SDLS_GCM_IV_BYTES,
                          NULL,
                          0U,
                          ct,
                          pt_len,
                          pt_out,
                          dummy_tag);
    /*@ ghost AfterTmEncOpen: ; */
    /*@ assert \let k_val = AES256_KeyFromBytes{Pre}(key);
          \let j0 = SdlsNonceJ0Block{Pre}(iv_prefix, rx_arsn);
          \forall integer i; 0 <= i < pt_len ==>
            pt_out[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), ct, i); */
    aes256_secure_zero(dummy_tag, SDLS_GCM_TAG_BYTES);
    aes256_secure_zero(nonce, SDLS_GCM_IV_BYTES);
    /*@ assert \forall integer k; 0 <= k < pt_len ==> pt_out[k] == \at(pt_out[k], AfterTmEncOpen); */
    return SDLS_OK;
  }
  if (svc == SDLS_SVC_AUTH) {
    return sdls_tm_process_auth_raw(key, iv_prefix, rx_arsn, frame, data_off, mac_off, pt_out);
  }
  return sdls_tm_process_aead_raw(key,
                                  iv_prefix,
                                  rx_arsn,
                                  frame,
                                  data_off,
                                  mac_off,
                                  frame + data_off,
                                  frame + mac_off,
                                  pt_out);
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  requires ekid < SDLS_MAX_KEYS;
  requires svc <= SDLS_SVC_AEAD;
  requires data_off >= SDLS_TM_HDR_BYTES + SDLS_SEC_HDR_BYTES;
  requires mac_off >= data_off;
  requires mac_off + SdlsTagLen(svc) + SDLS_TM_FECF_BYTES == SDLS_TM_FRAME_BYTES;
  requires \valid_read(frame + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires \valid(pt_out + (0 .. SDLS_TM_MAX_PT_BYTES - 1));
  requires \separated(pt_out + (0 .. SDLS_TM_MAX_PT_BYTES - 1),
                      ctx,
                      frame + (0 .. SDLS_TM_FRAME_BYTES - 1));
  terminates \true;
  exits \false;
  assigns pt_out[0 .. SDLS_TM_MAX_PT_BYTES - 1];
  ensures SdlsCtxValid(ctx);
  ensures \forall integer i; 0 <= i < SDLS_MAX_SAS ==>
    ctx->sas[i].arsn == \old(ctx->sas[i].arsn);
  ensures \result == SDLS_OK || \result == SDLS_ERR_AUTH_FAILED;
  ensures \result != SDLS_OK ==>
    (\forall integer i; 0 <= i < SDLS_TM_MAX_PT_BYTES ==> pt_out[i] == 0);
  ensures \result == SDLS_OK ==>
    SdlsTmCryptoOk{Pre, Pre, Pre, Here}(
      svc, &ctx->keys[ekid].key[0], &ctx->sas[spi].iv_prefix[0],
      rx_arsn, frame, data_off, mac_off, pt_out);
*/
static int32_t sdls_tm_process_crypto(const sdls_ctx_t *ctx,
                                      uint16_t spi,
                                      uint8_t svc,
                                      uint16_t ekid,
                                      uint32_t rx_arsn,
                                      const uint8_t *frame,
                                      uint32_t data_off,
                                      uint32_t mac_off,
                                      uint8_t *pt_out) {
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  int32_t rc = sdls_tm_process_crypto_raw(svc,
                                          ctx->keys[ekid].key,
                                          ctx->sas[spi].iv_prefix,
                                          rx_arsn,
                                          frame,
                                          data_off,
                                          mac_off,
                                          pt_out);
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
        (ctx->sas[k].spi == \at(ctx->sas[k].spi, Pre) &&
         ctx->sas[k].arsnw == \at(ctx->sas[k].arsnw, Pre) &&
         ctx->sas[k].sa_state == \at(ctx->sas[k].sa_state, Pre) &&
         ctx->sas[k].service_type == \at(ctx->sas[k].service_type, Pre) &&
         ctx->sas[k].ekid == \at(ctx->sas[k].ekid, Pre) &&
         SdlsSaIvPrefixU64{Here}(ctx, k) == SdlsSaIvPrefixU64{Pre}(ctx, k) &&
         ctx->sas[k].gvcid.dir == \at(ctx->sas[k].gvcid.dir, Pre) &&
         ctx->sas[k].gvcid.tfvn == \at(ctx->sas[k].gvcid.tfvn, Pre) &&
         ctx->sas[k].gvcid.scid == \at(ctx->sas[k].gvcid.scid, Pre) &&
         ctx->sas[k].gvcid.vcid == \at(ctx->sas[k].gvcid.vcid, Pre)); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
        (ctx->keys[k].kid == \at(ctx->keys[k].kid, Pre) &&
         ctx->keys[k].key_type == \at(ctx->keys[k].key_type, Pre) &&
         ctx->keys[k].key_state == \at(ctx->keys[k].key_state, Pre)); */
  /*@ ghost
    uint32_t gk;
    /@
      loop invariant 0 <= gk <= SDLS_MAX_SAS;
      loop invariant \forall integer q; 0 <= q < gk ==> SdlsSaSlotValid(ctx, q);
      loop invariant \forall integer q; 0 <= q < gk ==>
        (\let e = ctx->sas[q].ekid;
         0 <= e < SDLS_MAX_KEYS &&
         e == \at(ctx->sas[q].ekid, Pre) &&
         ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
         ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre));
      loop assigns gk;
      loop variant SDLS_MAX_SAS - gk;
    @/
    for (gk = 0U; gk < SDLS_MAX_SAS; gk++) {
      /@ assert \let k = gk; SdlsSaSlotValid{Pre}(ctx, k); @/
      /@ assert \let k = gk; SdlsSaSlotValid(ctx, k); @/
      /@ assert \let k = gk;
         \let e = ctx->sas[k].ekid;
           0 <= e < SDLS_MAX_KEYS &&
           e == \at(ctx->sas[k].ekid, Pre) &&
           ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
           ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre); @/
    }
    /@
      loop invariant 0 <= gk <= SDLS_MAX_KEYS;
      loop invariant \forall integer q; 0 <= q < gk ==> SdlsKeySlotValid(ctx, q);
      loop assigns gk;
      loop variant SDLS_MAX_KEYS - gk;
    @/
    for (gk = 0U; gk < SDLS_MAX_KEYS; gk++) {
      /@ assert \let k = gk; SdlsKeySlotValid{Pre}(ctx, k); @/
      /@ assert \let k = gk; SdlsKeySlotValid(ctx, k); @/
    }
  */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  return rc;
}

/*@
  requires \valid(ctx);
  requires max_pt == SDLS_TC_MAX_PT_BYTES || max_pt == SDLS_TM_MAX_PT_BYTES;
  requires \valid(pt_out + (0 .. max_pt - 1));
  requires \valid(pt_len_out);
  requires \valid(spi_out);
  requires \separated(ctx, pt_out + (0 .. max_pt - 1), pt_len_out, spi_out);
  requires SdlsCtxValid(ctx);
  terminates \true;
  exits \false;
  assigns pt_out[0 .. max_pt - 1], *pt_len_out, *spi_out;
  ensures SdlsCtxValid(ctx);
  ensures *pt_len_out == 0;
  ensures *spi_out == 0;
  ensures \forall integer i; 0 <= i < max_pt ==> pt_out[i] == 0;
  ensures \forall integer i; 0 <= i < SDLS_MAX_SAS ==>
    ctx->sas[i].arsn == \old(ctx->sas[i].arsn);
*/
static void sdls_fail_zero_pt(sdls_ctx_t *ctx,
                              uint8_t *pt_out,
                              uint32_t max_pt,
                              uint32_t *pt_len_out,
                              uint16_t *spi_out) {
  (void)ctx;
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  *pt_len_out = 0U;
  *spi_out = 0U;
  aes256_secure_zero(pt_out, max_pt);
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
        (ctx->sas[k].spi == \at(ctx->sas[k].spi, Pre) &&
         ctx->sas[k].arsnw == \at(ctx->sas[k].arsnw, Pre) &&
         ctx->sas[k].sa_state == \at(ctx->sas[k].sa_state, Pre) &&
         ctx->sas[k].service_type == \at(ctx->sas[k].service_type, Pre) &&
         ctx->sas[k].ekid == \at(ctx->sas[k].ekid, Pre) &&
         SdlsSaIvPrefixU64{Here}(ctx, k) == SdlsSaIvPrefixU64{Pre}(ctx, k) &&
         ctx->sas[k].gvcid.dir == \at(ctx->sas[k].gvcid.dir, Pre) &&
         ctx->sas[k].gvcid.tfvn == \at(ctx->sas[k].gvcid.tfvn, Pre) &&
         ctx->sas[k].gvcid.scid == \at(ctx->sas[k].gvcid.scid, Pre) &&
         ctx->sas[k].gvcid.vcid == \at(ctx->sas[k].gvcid.vcid, Pre)); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
        (ctx->keys[k].kid == \at(ctx->keys[k].kid, Pre) &&
         ctx->keys[k].key_type == \at(ctx->keys[k].key_type, Pre) &&
         ctx->keys[k].key_state == \at(ctx->keys[k].key_state, Pre)); */
  /*@ ghost
    uint32_t gk;
    /@
      loop invariant 0 <= gk <= SDLS_MAX_SAS;
      loop invariant \forall integer q; 0 <= q < gk ==> SdlsSaSlotValid(ctx, q);
      loop invariant \forall integer q; 0 <= q < gk ==>
        (\let e = ctx->sas[q].ekid;
         0 <= e < SDLS_MAX_KEYS &&
         e == \at(ctx->sas[q].ekid, Pre) &&
         ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
         ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre));
      loop assigns gk;
      loop variant SDLS_MAX_SAS - gk;
    @/
    for (gk = 0U; gk < SDLS_MAX_SAS; gk++) {
      /@ assert \let k = gk; SdlsSaSlotValid{Pre}(ctx, k); @/
      /@ assert \let k = gk; SdlsSaSlotValid(ctx, k); @/
      /@ assert \let k = gk;
         \let e = ctx->sas[k].ekid;
           0 <= e < SDLS_MAX_KEYS &&
           e == \at(ctx->sas[k].ekid, Pre) &&
           ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
           ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre); @/
    }
    /@
      loop invariant 0 <= gk <= SDLS_MAX_KEYS;
      loop invariant \forall integer q; 0 <= q < gk ==> SdlsKeySlotValid(ctx, q);
      loop assigns gk;
      loop variant SDLS_MAX_KEYS - gk;
    @/
    for (gk = 0U; gk < SDLS_MAX_KEYS; gk++) {
      /@ assert \let k = gk; SdlsKeySlotValid{Pre}(ctx, k); @/
      /@ assert \let k = gk; SdlsKeySlotValid(ctx, k); @/
    }
  */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  terminates \true;
  exits \false;
  assigns ctx->sas[spi].arsn;
  ensures SdlsCtxValid(ctx);
  ensures ctx->sas[spi].arsn == new_arsn;
  ensures \forall integer i; 0 <= i < SDLS_MAX_SAS && i != spi ==>
    ctx->sas[i].arsn == \old(ctx->sas[i].arsn);
*/
static void sdls_sa_commit_arsn(sdls_ctx_t *ctx, uint16_t spi, uint32_t new_arsn) {
  ctx->sas[spi].arsn = new_arsn;
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer i; 0 <= i < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, i); */
  /*@ assert \forall integer i; 0 <= i < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, i); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires \valid(ctx);
  requires \valid(len_out);
  requires \separated(ctx, len_out);
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  terminates \true;
  exits \false;
  assigns ctx->sas[spi].arsn, *len_out;
  ensures SdlsCtxValid(ctx);
  ensures ctx->sas[spi].arsn == new_arsn;
  ensures *len_out == new_len;
  ensures \forall integer i; 0 <= i < SDLS_MAX_SAS && i != spi ==>
    ctx->sas[i].arsn == \old(ctx->sas[i].arsn);
*/
static void sdls_sa_commit_arsn_len(sdls_ctx_t *ctx,
                                    uint16_t spi,
                                    uint32_t new_arsn,
                                    uint32_t *len_out,
                                    uint32_t new_len) {
  ctx->sas[spi].arsn = new_arsn;
  *len_out = new_len;
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer i; 0 <= i < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, i); */
  /*@ assert \forall integer i; 0 <= i < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, i); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires \valid(hdr_out);
  terminates \true;
  exits \false;
  assigns *hdr_out;
  ensures hdr_out->tfvn == h_tfvn;
  ensures hdr_out->bypass == h_bypass;
  ensures hdr_out->ctrl_cmd == h_ctrl;
  ensures hdr_out->spare == h_spare;
  ensures hdr_out->scid == h_scid;
  ensures hdr_out->vcid == h_vcid;
  ensures hdr_out->frame_len == h_flen;
  ensures hdr_out->frame_seq_num == h_fsn;
*/
static void sdls_tc_write_hdr_raw(sdls_tc_hdr_t *hdr_out,
                                  uint8_t h_tfvn,
                                  uint8_t h_bypass,
                                  uint8_t h_ctrl,
                                  uint8_t h_spare,
                                  uint16_t h_scid,
                                  uint8_t h_vcid,
                                  uint16_t h_flen,
                                  uint8_t h_fsn) {
  hdr_out->tfvn = h_tfvn;
  hdr_out->bypass = h_bypass;
  hdr_out->ctrl_cmd = h_ctrl;
  hdr_out->spare = h_spare;
  hdr_out->scid = h_scid;
  hdr_out->vcid = h_vcid;
  hdr_out->frame_len = h_flen;
  hdr_out->frame_seq_num = h_fsn;
}

/*@
  requires \valid(ctx);
  requires \valid(hdr_out);
  requires \valid(spi_out);
  requires \valid(pt_len_out);
  requires \valid_read(pt_out + (0 .. SDLS_TC_MAX_PT_BYTES - 1));
  requires \separated(ctx, hdr_out, spi_out, pt_len_out, pt_out + (0 .. SDLS_TC_MAX_PT_BYTES - 1));
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  requires h_tfvn == 0 && h_bypass <= 1 && h_ctrl == 0 && h_spare == 0 &&
           h_scid <= 0x3FF && h_vcid <= 63 && h_flen <= 0x3FF;
  terminates \true;
  exits \false;
  assigns ctx->sas[spi].arsn, *hdr_out, *spi_out, *pt_len_out;
  ensures SdlsCtxValid(ctx);
  ensures SdlsTcHdrValid(*hdr_out);
  ensures ctx->sas[spi].arsn == rx_arsn;
  ensures hdr_out->tfvn == h_tfvn;
  ensures hdr_out->bypass == h_bypass;
  ensures hdr_out->ctrl_cmd == h_ctrl;
  ensures hdr_out->spare == h_spare;
  ensures hdr_out->scid == h_scid;
  ensures hdr_out->vcid == h_vcid;
  ensures hdr_out->frame_len == h_flen;
  ensures hdr_out->frame_seq_num == h_fsn;
  ensures *spi_out == spi;
  ensures *pt_len_out == pt_len;
  ensures \forall integer i; 0 <= i < SDLS_TC_MAX_PT_BYTES ==> pt_out[i] == \old(pt_out[i]);
*/
static void sdls_tc_commit_ok(sdls_ctx_t *ctx,
                              uint16_t spi,
                              uint32_t rx_arsn,
                              uint8_t h_tfvn,
                              uint8_t h_bypass,
                              uint8_t h_ctrl,
                              uint8_t h_spare,
                              uint16_t h_scid,
                              uint8_t h_vcid,
                              uint16_t h_flen,
                              uint8_t h_fsn,
                              uint32_t pt_len,
                              sdls_tc_hdr_t *hdr_out,
                              uint16_t *spi_out,
                              uint32_t *pt_len_out,
                              const uint8_t *pt_out) {
  (void)pt_out;
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  ctx->sas[spi].arsn = rx_arsn;
  sdls_tc_write_hdr_raw(hdr_out, h_tfvn, h_bypass, h_ctrl, h_spare,
                        h_scid, h_vcid, h_flen, h_fsn);
  *spi_out = spi;
  *pt_len_out = pt_len;
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
        (ctx->sas[k].spi == \at(ctx->sas[k].spi, Pre) &&
         ctx->sas[k].arsnw == \at(ctx->sas[k].arsnw, Pre) &&
         ctx->sas[k].sa_state == \at(ctx->sas[k].sa_state, Pre) &&
         ctx->sas[k].service_type == \at(ctx->sas[k].service_type, Pre) &&
         ctx->sas[k].ekid == \at(ctx->sas[k].ekid, Pre) &&
         SdlsSaIvPrefixU64{Here}(ctx, k) == SdlsSaIvPrefixU64{Pre}(ctx, k) &&
         ctx->sas[k].gvcid.dir == \at(ctx->sas[k].gvcid.dir, Pre) &&
         ctx->sas[k].gvcid.tfvn == \at(ctx->sas[k].gvcid.tfvn, Pre) &&
         ctx->sas[k].gvcid.scid == \at(ctx->sas[k].gvcid.scid, Pre) &&
         ctx->sas[k].gvcid.vcid == \at(ctx->sas[k].gvcid.vcid, Pre)); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
        (ctx->keys[k].kid == \at(ctx->keys[k].kid, Pre) &&
         ctx->keys[k].key_type == \at(ctx->keys[k].key_type, Pre) &&
         ctx->keys[k].key_state == \at(ctx->keys[k].key_state, Pre)); */
  /*@ ghost
    uint32_t gk;
    /@
      loop invariant 0 <= gk <= SDLS_MAX_SAS;
      loop invariant \forall integer q; 0 <= q < gk ==> SdlsSaSlotValid(ctx, q);
      loop invariant \forall integer q; 0 <= q < gk ==>
        (\let e = ctx->sas[q].ekid;
         0 <= e < SDLS_MAX_KEYS &&
         e == \at(ctx->sas[q].ekid, Pre) &&
         ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
         ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre));
      loop assigns gk;
      loop variant SDLS_MAX_SAS - gk;
    @/
    for (gk = 0U; gk < SDLS_MAX_SAS; gk++) {
      /@ assert \let k = gk; SdlsSaSlotValid{Pre}(ctx, k); @/
      /@ assert \let k = gk; SdlsSaSlotValid(ctx, k); @/
      /@ assert \let k = gk;
         \let e = ctx->sas[k].ekid;
           0 <= e < SDLS_MAX_KEYS &&
           e == \at(ctx->sas[k].ekid, Pre) &&
           ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
           ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre); @/
    }
    /@
      loop invariant 0 <= gk <= SDLS_MAX_KEYS;
      loop invariant \forall integer q; 0 <= q < gk ==> SdlsKeySlotValid(ctx, q);
      loop assigns gk;
      loop variant SDLS_MAX_KEYS - gk;
    @/
    for (gk = 0U; gk < SDLS_MAX_KEYS; gk++) {
      /@ assert \let k = gk; SdlsKeySlotValid{Pre}(ctx, k); @/
      /@ assert \let k = gk; SdlsKeySlotValid(ctx, k); @/
    }
  */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires \valid(hdr_out);
  terminates \true;
  exits \false;
  assigns *hdr_out;
  ensures hdr_out->tf_version == h_tfvn;
  ensures hdr_out->scid == h_scid;
  ensures hdr_out->vcid == h_vcid;
  ensures hdr_out->ocf_flag == h_ocf;
  ensures hdr_out->mc_frame_cnt == h_mcfc;
  ensures hdr_out->vc_frame_cnt == h_vcfc;
  ensures hdr_out->sec_hdr_flag == h_shf;
  ensures hdr_out->sync_flag == h_sync;
  ensures hdr_out->pkt_order_flag == h_pof;
  ensures hdr_out->seg_len_id == h_sli;
  ensures hdr_out->fhp == h_fhp;
*/
static void sdls_tm_write_hdr_raw(ccsds_tm_hdr_t *hdr_out,
                                  uint8_t h_tfvn,
                                  uint16_t h_scid,
                                  uint8_t h_vcid,
                                  uint8_t h_ocf,
                                  uint8_t h_mcfc,
                                  uint8_t h_vcfc,
                                  uint8_t h_shf,
                                  uint8_t h_sync,
                                  uint8_t h_pof,
                                  uint8_t h_sli,
                                  uint16_t h_fhp) {
  hdr_out->tf_version = h_tfvn;
  hdr_out->scid = h_scid;
  hdr_out->vcid = h_vcid;
  hdr_out->ocf_flag = h_ocf;
  hdr_out->mc_frame_cnt = h_mcfc;
  hdr_out->vc_frame_cnt = h_vcfc;
  hdr_out->sec_hdr_flag = h_shf;
  hdr_out->sync_flag = h_sync;
  hdr_out->pkt_order_flag = h_pof;
  hdr_out->seg_len_id = h_sli;
  hdr_out->fhp = h_fhp;
}

/*@
  requires \valid(ctx);
  requires \valid(hdr_out);
  requires \valid(spi_out);
  requires \valid(pt_len_out);
  requires \valid_read(pt_out + (0 .. SDLS_TM_MAX_PT_BYTES - 1));
  requires \separated(ctx, hdr_out, spi_out, pt_len_out, pt_out + (0 .. SDLS_TM_MAX_PT_BYTES - 1));
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  requires h_tfvn == 0 && h_scid <= 0x3FF && h_vcid <= 7 && h_ocf <= 1 &&
           h_shf <= 1 && h_sync <= 1 && h_pof <= 1 && h_sli <= 3 && h_fhp <= 0x7FF;
  terminates \true;
  exits \false;
  assigns ctx->sas[spi].arsn, *hdr_out, *spi_out, *pt_len_out;
  ensures SdlsCtxValid(ctx);
  ensures CCSDS_TmHdrValid(*hdr_out);
  ensures ctx->sas[spi].arsn == rx_arsn;
  ensures hdr_out->tf_version == h_tfvn;
  ensures hdr_out->scid == h_scid;
  ensures hdr_out->vcid == h_vcid;
  ensures hdr_out->ocf_flag == h_ocf;
  ensures hdr_out->mc_frame_cnt == h_mcfc;
  ensures hdr_out->vc_frame_cnt == h_vcfc;
  ensures hdr_out->sec_hdr_flag == h_shf;
  ensures hdr_out->sync_flag == h_sync;
  ensures hdr_out->pkt_order_flag == h_pof;
  ensures hdr_out->seg_len_id == h_sli;
  ensures hdr_out->fhp == h_fhp;
  ensures *spi_out == spi;
  ensures *pt_len_out == pt_len;
  ensures \forall integer i; 0 <= i < SDLS_TM_MAX_PT_BYTES ==> pt_out[i] == \old(pt_out[i]);
*/
static void sdls_tm_commit_ok(sdls_ctx_t *ctx,
                              uint16_t spi,
                              uint32_t rx_arsn,
                              uint8_t h_tfvn,
                              uint16_t h_scid,
                              uint8_t h_vcid,
                              uint8_t h_ocf,
                              uint8_t h_mcfc,
                              uint8_t h_vcfc,
                              uint8_t h_shf,
                              uint8_t h_sync,
                              uint8_t h_pof,
                              uint8_t h_sli,
                              uint16_t h_fhp,
                              uint32_t pt_len,
                              ccsds_tm_hdr_t *hdr_out,
                              uint16_t *spi_out,
                              uint32_t *pt_len_out,
                              const uint8_t *pt_out) {
  (void)pt_out;
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  ctx->sas[spi].arsn = rx_arsn;
  sdls_tm_write_hdr_raw(hdr_out, h_tfvn, h_scid, h_vcid, h_ocf, h_mcfc,
                        h_vcfc, h_shf, h_sync, h_pof, h_sli, h_fhp);
  *spi_out = spi;
  *pt_len_out = pt_len;
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
        (ctx->sas[k].spi == \at(ctx->sas[k].spi, Pre) &&
         ctx->sas[k].arsnw == \at(ctx->sas[k].arsnw, Pre) &&
         ctx->sas[k].sa_state == \at(ctx->sas[k].sa_state, Pre) &&
         ctx->sas[k].service_type == \at(ctx->sas[k].service_type, Pre) &&
         ctx->sas[k].ekid == \at(ctx->sas[k].ekid, Pre) &&
         SdlsSaIvPrefixU64{Here}(ctx, k) == SdlsSaIvPrefixU64{Pre}(ctx, k) &&
         ctx->sas[k].gvcid.dir == \at(ctx->sas[k].gvcid.dir, Pre) &&
         ctx->sas[k].gvcid.tfvn == \at(ctx->sas[k].gvcid.tfvn, Pre) &&
         ctx->sas[k].gvcid.scid == \at(ctx->sas[k].gvcid.scid, Pre) &&
         ctx->sas[k].gvcid.vcid == \at(ctx->sas[k].gvcid.vcid, Pre)); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
        (ctx->keys[k].kid == \at(ctx->keys[k].kid, Pre) &&
         ctx->keys[k].key_type == \at(ctx->keys[k].key_type, Pre) &&
         ctx->keys[k].key_state == \at(ctx->keys[k].key_state, Pre)); */
  /*@ ghost
    uint32_t gk;
    /@
      loop invariant 0 <= gk <= SDLS_MAX_SAS;
      loop invariant \forall integer q; 0 <= q < gk ==> SdlsSaSlotValid(ctx, q);
      loop invariant \forall integer q; 0 <= q < gk ==>
        (\let e = ctx->sas[q].ekid;
         0 <= e < SDLS_MAX_KEYS &&
         e == \at(ctx->sas[q].ekid, Pre) &&
         ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
         ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre));
      loop assigns gk;
      loop variant SDLS_MAX_SAS - gk;
    @/
    for (gk = 0U; gk < SDLS_MAX_SAS; gk++) {
      /@ assert \let k = gk; SdlsSaSlotValid{Pre}(ctx, k); @/
      /@ assert \let k = gk; SdlsSaSlotValid(ctx, k); @/
      /@ assert \let k = gk;
         \let e = ctx->sas[k].ekid;
           0 <= e < SDLS_MAX_KEYS &&
           e == \at(ctx->sas[k].ekid, Pre) &&
           ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
           ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre); @/
    }
    /@
      loop invariant 0 <= gk <= SDLS_MAX_KEYS;
      loop invariant \forall integer q; 0 <= q < gk ==> SdlsKeySlotValid(ctx, q);
      loop assigns gk;
      loop variant SDLS_MAX_KEYS - gk;
    @/
    for (gk = 0U; gk < SDLS_MAX_KEYS; gk++) {
      /@ assert \let k = gk; SdlsKeySlotValid{Pre}(ctx, k); @/
      /@ assert \let k = gk; SdlsKeySlotValid(ctx, k); @/
    }
  */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/* ============================================================================
 * Public Verified C99 Functions (Layer 2)
 * ============================================================================ */

int32_t sdls_tc_parse_hdr(const uint8_t *buf,
                          uint32_t buf_len,
                          sdls_tc_hdr_t *hdr) {
  uint32_t b0;
  uint32_t b1;
  uint32_t b2;
  uint32_t b3;
  uint8_t b4;
  sdls_tc_hdr_t tmp;

  if (buf_len < SDLS_TC_HDR_BYTES) {
    return SDLS_ERR_FRAME_TOO_SHORT;
  }
  if (buf_len > SDLS_TC_MAX_FRAME_BYTES) {
    return SDLS_ERR_FRAME_TOO_LONG;
  }

  b0 = (uint32_t)buf[0];
  b1 = (uint32_t)buf[1];
  b2 = (uint32_t)buf[2];
  b3 = (uint32_t)buf[3];
  b4 = buf[4];

  tmp.tfvn          = (uint8_t)(b0 / 64U);
  tmp.bypass        = (uint8_t)((b0 / 32U) % 2U);
  tmp.ctrl_cmd      = (uint8_t)((b0 / 16U) % 2U);
  tmp.spare         = (uint8_t)((b0 / 4U) % 4U);
  tmp.scid          = (uint16_t)((b0 % 4U) * 256U + b1);
  tmp.vcid          = (uint8_t)(b2 / 4U);
  tmp.frame_len     = (uint16_t)((b2 % 4U) * 256U + b3);
  tmp.frame_seq_num = b4;

  if (tmp.tfvn != 0U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (tmp.spare != 0U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (tmp.ctrl_cmd != 0U) {
    return SDLS_ERR_CTRL_CMD_FRAME;
  }
  if ((uint32_t)tmp.frame_len + 1U != buf_len) {
    return SDLS_ERR_FRAME_LEN_MISMATCH;
  }

  *hdr = tmp;
  return SDLS_OK;
}

int32_t sdls_tc_encode_hdr(const sdls_tc_hdr_t *hdr,
                           uint8_t out[SDLS_TC_HDR_BYTES]) {
  if (hdr->tfvn != 0U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (hdr->bypass > 1U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (hdr->ctrl_cmd > 1U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (hdr->spare != 0U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (hdr->scid > 0x03FFU) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (hdr->vcid > 63U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (hdr->frame_len > 0x03FFU) {
    return SDLS_ERR_INVALID_HEADER;
  }

  out[0] = (uint8_t)((uint32_t)hdr->tfvn * 64U +
                     (uint32_t)hdr->bypass * 32U +
                     (uint32_t)hdr->ctrl_cmd * 16U +
                     (uint32_t)hdr->spare * 4U +
                     (uint32_t)hdr->scid / 256U);
  out[1] = (uint8_t)(hdr->scid % 256U);
  out[2] = (uint8_t)((uint32_t)hdr->vcid * 4U +
                     (uint32_t)hdr->frame_len / 256U);
  out[3] = (uint8_t)(hdr->frame_len % 256U);
  out[4] = hdr->frame_seq_num;

  return SDLS_OK;
}

int32_t sdls_tc_apply_security(sdls_ctx_t *ctx,
                               const uint8_t *plain_frame,
                               uint32_t plain_len,
                               uint8_t *sec_out,
                               uint32_t *sec_len_out) {
  sdls_tc_hdr_t hdr;
  sdls_tc_hdr_t new_hdr;
  sdls_gvcid_t gvcid;
  int32_t rc;
  int32_t spi_rc;
  uint16_t spi;
  uint8_t svc;
  uint16_t ekid;
  uint32_t tag_len;
  uint32_t pt_len;
  uint32_t out_len;
  uint32_t next_arsn;

  *sec_len_out = 0U;

  rc = sdls_tc_parse_hdr(plain_frame, plain_len, &hdr);
  if (rc != SDLS_OK) {
    return rc;
  }

  gvcid.dir  = SDLS_DIR_TC;
  gvcid.tfvn = hdr.tfvn;
  gvcid.scid = hdr.scid;
  gvcid.vcid = hdr.vcid;

  spi_rc = sdls_sa_find_active_gvcid(ctx, &gvcid);
  if (spi_rc < 0) {
    sdls_ctx_log_event(ctx, SDLS_EID_SPI_INVALID, 0U, SDLS_ERR_SA_NOT_FOUND, 0U);
    return SDLS_ERR_SA_NOT_FOUND;
  }
  spi = (uint16_t)spi_rc;
  /*@ assert SdlsSaSlotValid(ctx, spi); */

  svc = ctx->sas[spi].service_type;
  if (svc == SDLS_SVC_AEAD) {
    tag_len = SDLS_GCM_TAG_BYTES;
  } else if (svc == SDLS_SVC_AUTH) {
    tag_len = SDLS_GCM_TAG_BYTES;
  } else {
    tag_len = 0U;
  }

  pt_len = plain_len - SDLS_TC_HDR_BYTES;
  out_len = SDLS_TC_AAD_BYTES + pt_len + tag_len;
  if (out_len > SDLS_TC_MAX_FRAME_BYTES) {
    return SDLS_ERR_FRAME_TOO_LONG;
  }

  ekid = ctx->sas[spi].ekid;
  /*@ assert svc != SDLS_SVC_CLEAR ==>
        (ctx->keys[ekid].key_type == KEY_TYPE_SESSION &&
         ctx->keys[ekid].key_state == KEY_ACTIVE); */

  if (ctx->sas[spi].arsn == 0xFFFFFFFFU) {
    return SDLS_ERR_ARSN_EXHAUSTED;
  }
  next_arsn = ctx->sas[spi].arsn + 1U;

  new_hdr = hdr;
  new_hdr.frame_len = (uint16_t)(out_len - 1U);

  sdls_sa_commit_arsn_len(ctx, spi, next_arsn, sec_len_out, out_len);
  sdls_tc_build_frame(ctx,
                      &new_hdr,
                      spi,
                      next_arsn,
                      svc,
                      ekid,
                      plain_frame + SDLS_TC_HDR_BYTES,
                      pt_len,
                      sec_out);

  /*@ assert \let s = spi;
        0 <= (integer)s < SDLS_MAX_SAS &&
        \at(ctx->sas[s].sa_state, Pre) == SA_OPERATIONAL &&
        \at(ctx->sas[s].arsn, Pre) < 4294967295 &&
        ctx->sas[s].arsn == \at(ctx->sas[s].arsn, Pre) + 1 &&
        (\forall integer i; 0 <= i < SDLS_MAX_SAS && i != (integer)s ==>
          ctx->sas[i].arsn == \at(ctx->sas[i].arsn, Pre)) &&
        sec_out[5]  == (uint8_t)(s / 256) &&
        sec_out[6]  == (uint8_t)(s % 256) &&
        sec_out[7]  == (uint8_t)((ctx->sas[s].arsn >> 24U) & 0xFFU) &&
        sec_out[8]  == (uint8_t)((ctx->sas[s].arsn >> 16U) & 0xFFU) &&
        sec_out[9]  == (uint8_t)((ctx->sas[s].arsn >>  8U) & 0xFFU) &&
        sec_out[10] == (uint8_t)( ctx->sas[s].arsn         & 0xFFU); */
  return SDLS_OK;
}

/*@
  requires (sec_len >= SDLS_TC_HDR_BYTES && sec_len <= SDLS_TC_MAX_FRAME_BYTES) ==>
    \valid_read(sec_frame + (0 .. sec_len - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures sec_len < SDLS_TC_HDR_BYTES ==> \result == SDLS_ERR_FRAME_TOO_SHORT;
  ensures sec_len > SDLS_TC_MAX_FRAME_BYTES ==> \result == SDLS_ERR_FRAME_TOO_LONG;
  ensures (SDLS_TC_HDR_BYTES <= sec_len < SDLS_TC_AAD_BYTES) ==> \result != SDLS_OK;
  ensures \result == SDLS_OK ==>
    (SDLS_TC_AAD_BYTES <= sec_len <= SDLS_TC_MAX_FRAME_BYTES &&
     ((integer)sec_frame[0] / 64) == 0 &&
     (((integer)sec_frame[0] / 16) % 2) == 0 &&
     (((integer)sec_frame[0] / 4) % 4) == 0 &&
     ((((integer)sec_frame[2] % 4) * 256 + (integer)sec_frame[3]) + 1) == (integer)sec_len);
*/
static int32_t sdls_tc_check_prefix(const uint8_t *sec_frame, uint32_t sec_len) {
  uint32_t b0;
  uint32_t b2;
  uint32_t b3;
  uint8_t h_tfvn;
  uint8_t h_ctrl;
  uint8_t h_spare;
  uint16_t h_flen;

  if (sec_len < SDLS_TC_HDR_BYTES) {
    return SDLS_ERR_FRAME_TOO_SHORT;
  }
  if (sec_len > SDLS_TC_MAX_FRAME_BYTES) {
    return SDLS_ERR_FRAME_TOO_LONG;
  }

  b0 = (uint32_t)sec_frame[0];
  b2 = (uint32_t)sec_frame[2];
  b3 = (uint32_t)sec_frame[3];
  h_tfvn  = (uint8_t)(b0 / 64U);
  h_ctrl  = (uint8_t)((b0 / 16U) % 2U);
  h_spare = (uint8_t)((b0 / 4U) % 4U);
  h_flen  = (uint16_t)((b2 % 4U) * 256U + b3);

  if (h_tfvn != 0U || h_spare != 0U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (h_ctrl != 0U) {
    return SDLS_ERR_CTRL_CMD_FRAME;
  }
  if ((uint32_t)h_flen + 1U != sec_len) {
    return SDLS_ERR_FRAME_LEN_MISMATCH;
  }
  if (sec_len < SDLS_TC_AAD_BYTES) {
    return SDLS_ERR_UNDERFLOW;
  }
  return SDLS_OK;
}

int32_t sdls_tc_process_security(sdls_ctx_t *ctx,
                                 const uint8_t *sec_frame,
                                 uint32_t sec_len,
                                 sdls_tc_hdr_t *hdr_out,
                                 uint16_t *spi_out,
                                 uint8_t *pt_out,
                                 uint32_t *pt_len_out) {
  uint32_t b0;
  uint32_t b1;
  uint32_t b2;
  uint32_t b3;
  uint8_t h_tfvn;
  uint8_t h_bypass;
  uint8_t h_ctrl;
  uint8_t h_spare;
  uint16_t h_scid;
  uint8_t h_vcid;
  uint16_t h_flen;
  uint8_t h_fsn;
  int32_t pre_rc;
  int32_t crypto_rc;
  int32_t arsn_rc;
  uint16_t spi;
  uint32_t rx_arsn;
  uint8_t svc;
  uint16_t ekid;
  uint32_t tag_len;
  uint32_t min_len;
  uint32_t pt_len;

  pre_rc = sdls_tc_check_prefix(sec_frame, sec_len);
  if (pre_rc != SDLS_OK) {
    sdls_fail_zero_pt(ctx, pt_out, SDLS_TC_MAX_PT_BYTES, pt_len_out, spi_out);
    return pre_rc;
  }

  b0 = (uint32_t)sec_frame[0];
  b1 = (uint32_t)sec_frame[1];
  b2 = (uint32_t)sec_frame[2];
  b3 = (uint32_t)sec_frame[3];
  h_tfvn   = (uint8_t)(b0 / 64U);
  h_bypass = (uint8_t)((b0 / 32U) % 2U);
  h_ctrl   = (uint8_t)((b0 / 16U) % 2U);
  h_spare  = (uint8_t)((b0 / 4U) % 4U);
  h_scid   = (uint16_t)((b0 % 4U) * 256U + b1);
  h_vcid   = (uint8_t)(b2 / 4U);
  h_flen   = (uint16_t)((b2 % 4U) * 256U + b3);
  h_fsn    = sec_frame[4];

  spi = (uint16_t)((uint32_t)sec_frame[5] * 256U + (uint32_t)sec_frame[6]);
  rx_arsn = sdls_load_u32_be(sec_frame + 7U);

  if (spi >= SDLS_MAX_SAS) {
    sdls_ctx_log_event(ctx, SDLS_EID_SPI_INVALID, spi, SDLS_ERR_SA_NOT_FOUND, 0U);
    sdls_fail_zero_pt(ctx, pt_out, SDLS_TC_MAX_PT_BYTES, pt_len_out, spi_out);
    return SDLS_ERR_SA_NOT_FOUND;
  }
  /*@ assert SdlsSaSlotValid(ctx, spi); */
  if (ctx->sas[spi].sa_state != SA_OPERATIONAL) {
    sdls_ctx_log_event(ctx, SDLS_EID_SA_STATE_ERR, spi, SDLS_ERR_SA_STATE, 0U);
    sdls_fail_zero_pt(ctx, pt_out, SDLS_TC_MAX_PT_BYTES, pt_len_out, spi_out);
    return SDLS_ERR_SA_STATE;
  }

  if (ctx->sas[spi].gvcid.dir != SDLS_DIR_TC ||
      ctx->sas[spi].gvcid.scid != h_scid ||
      ctx->sas[spi].gvcid.vcid != h_vcid) {
    sdls_fail_zero_pt(ctx, pt_out, SDLS_TC_MAX_PT_BYTES, pt_len_out, spi_out);
    return SDLS_ERR_SA_GVCID_MISMATCH;
  }

  svc = ctx->sas[spi].service_type;
  if (svc == SDLS_SVC_AEAD) {
    tag_len = SDLS_GCM_TAG_BYTES;
  } else if (svc == SDLS_SVC_AUTH) {
    tag_len = SDLS_GCM_TAG_BYTES;
  } else {
    tag_len = 0U;
  }

  min_len = SDLS_TC_AAD_BYTES + tag_len;
  if (sec_len < min_len) {
    sdls_fail_zero_pt(ctx, pt_out, SDLS_TC_MAX_PT_BYTES, pt_len_out, spi_out);
    return SDLS_ERR_UNDERFLOW;
  }

  ekid = ctx->sas[spi].ekid;
  /*@ assert svc != SDLS_SVC_CLEAR ==>
        (ctx->keys[ekid].key_type == KEY_TYPE_SESSION &&
         ctx->keys[ekid].key_state == KEY_ACTIVE); */

  pt_len = sec_len - min_len;

  /* Verify cryptographic authenticity FIRST (before checking/mutating ARSN) */
  crypto_rc = sdls_tc_process_crypto(ctx,
                                     spi,
                                     svc,
                                     ekid,
                                     rx_arsn,
                                     sec_frame,
                                     pt_len,
                                     pt_out);
  /*@ ghost AfterTcCrypto: ; */
  if (crypto_rc != SDLS_OK) {
    sdls_ctx_log_event(ctx, SDLS_EID_AUTH_ERR, spi, SDLS_ERR_AUTH_FAILED, 1U);
    sdls_fail_zero_pt(ctx, pt_out, SDLS_TC_MAX_PT_BYTES, pt_len_out, spi_out);
    return SDLS_ERR_AUTH_FAILED;
  }

  /* Anti-replay window check (mod-2^32 wraparound safe) */
  arsn_rc = sdls_arsn_check_window(ctx->sas[spi].arsn, rx_arsn, ctx->sas[spi].arsnw);
  if (arsn_rc != SDLS_OK) {
    sdls_ctx_log_event(ctx, SDLS_EID_REPLAY_ERR, spi, SDLS_ERR_REPLAY, 1U);
    sdls_fail_zero_pt(ctx, pt_out, SDLS_TC_MAX_PT_BYTES, pt_len_out, spi_out);
    return SDLS_ERR_REPLAY;
  }

  /*@ assert \let s = spi; SdlsArsnInWindow(\at(ctx->sas[s].arsn, Pre), rx_arsn, \at(ctx->sas[s].arsnw, Pre)); */
  sdls_tc_commit_ok(ctx, spi, rx_arsn,
                    h_tfvn, h_bypass, h_ctrl, h_spare, h_scid, h_vcid, h_flen, h_fsn,
                    pt_len, hdr_out, spi_out, pt_len_out, pt_out);
  /*@ assert \let s = *spi_out;
        s == spi &&
        \at(ctx->sas[s].service_type, Pre) == svc &&
        \at(ctx->sas[s].ekid, Pre) == ekid &&
        *pt_len_out == pt_len &&
        ctx->sas[s].arsn == rx_arsn; */
  /*@ assert (svc == SDLS_SVC_CLEAR || svc == SDLS_SVC_AUTH) ==>
        (\forall integer i; 0 <= i < pt_len ==>
          pt_out[i] == \at(sec_frame[SDLS_TC_AAD_BYTES + i], Pre)); */
  /*@ assert (svc == SDLS_SVC_ENC || svc == SDLS_SVC_AEAD) ==>
        (\let e = ekid;
         \let s = spi;
         \let k_val = AES256_KeyFromBytes{Pre}(&ctx->keys[e].key[0]);
         \let j0    = SdlsNonceJ0Block{Pre}(&ctx->sas[s].iv_prefix[0], rx_arsn);
         \forall integer i; 0 <= i < pt_len ==>
           pt_out[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0),
                                             sec_frame + SDLS_TC_AAD_BYTES, i)); */
  /*@ assert svc == SDLS_SVC_AUTH ==>
        (\let e = ekid;
         \let s = spi;
         \let pl = pt_len;
         \forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
           \at(sec_frame[SDLS_TC_AAD_BYTES + pl + i], Pre) ==
             SdlsTcTagByte{Pre, Pre, Pre}(&ctx->keys[e].key[0], &ctx->sas[s].iv_prefix[0], rx_arsn,
                                          sec_frame, SDLS_TC_AAD_BYTES + pl,
                                          (uint8_t *)\null, 0, i)); */
  /*@ assert svc == SDLS_SVC_AEAD ==>
        (\let e = ekid;
         \let s = spi;
         \let pl = pt_len;
         \forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
           \at(sec_frame[SDLS_TC_AAD_BYTES + pl + i], Pre) ==
             SdlsTcTagByte{Pre, Pre, Pre}(&ctx->keys[e].key[0], &ctx->sas[s].iv_prefix[0], rx_arsn,
                                          sec_frame, SDLS_TC_AAD_BYTES,
                                          sec_frame + SDLS_TC_AAD_BYTES, pl, i)); */
  return SDLS_OK;
}

int32_t sdls_tm_apply_security(sdls_ctx_t *ctx,
                               const ccsds_tm_hdr_t *hdr,
                               const uint8_t *sec_hdr,
                               uint32_t sec_hdr_len,
                               const uint8_t *payload,
                               uint32_t payload_len,
                               uint8_t frame_out[SDLS_TM_FRAME_BYTES]) {
  sdls_gvcid_t gvcid;
  int32_t spi_rc;
  uint16_t spi;
  uint8_t svc;
  uint16_t ekid;
  uint32_t tag_len;
  uint32_t sec_off;
  uint32_t data_off;
  uint32_t expected_pt_len;
  uint32_t next_arsn;

  if (hdr->tf_version != 0U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (hdr->scid > 0x03FFU) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (hdr->vcid > 7U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (hdr->ocf_flag > 1U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (hdr->sec_hdr_flag > 1U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (hdr->sync_flag > 1U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (hdr->pkt_order_flag > 1U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (hdr->seg_len_id > 3U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (hdr->fhp > 0x07FFU) {
    return SDLS_ERR_INVALID_HEADER;
  }

  if (hdr->sec_hdr_flag == 0U) {
    if (sec_hdr_len != 0U) {
      return SDLS_ERR_BAD_SEC_HDR;
    }
  } else {
    uint8_t sh_id;
    uint8_t shvn;
    uint32_t sh_declared_len;
    if (sec_hdr_len == 0U) {
      return SDLS_ERR_BAD_SEC_HDR;
    }
    if (sec_hdr_len > SDLS_TM_SEC_HDR_MAX_BYTES) {
      return SDLS_ERR_BAD_SEC_HDR;
    }
    sh_id = sec_hdr[0];
    shvn = (uint8_t)((sh_id >> 6U) & 0x03U);
    if (shvn != 0U) {
      return SDLS_ERR_BAD_SEC_HDR;
    }
    sh_declared_len = (uint32_t)(sh_id & 0x3FU) + 1U;
    if (sh_declared_len != sec_hdr_len) {
      return SDLS_ERR_BAD_SEC_HDR;
    }
  }

  gvcid.dir  = SDLS_DIR_TM;
  gvcid.tfvn = hdr->tf_version;
  gvcid.scid = hdr->scid;
  gvcid.vcid = hdr->vcid;

  spi_rc = sdls_sa_find_active_gvcid(ctx, &gvcid);
  if (spi_rc < 0) {
    sdls_ctx_log_event(ctx, SDLS_EID_SPI_INVALID, 0U, SDLS_ERR_SA_NOT_FOUND, 0U);
    return SDLS_ERR_SA_NOT_FOUND;
  }
  spi = (uint16_t)spi_rc;
  /*@ assert SdlsSaSlotValid(ctx, spi); */

  svc = ctx->sas[spi].service_type;
  if (svc == SDLS_SVC_AEAD) {
    tag_len = SDLS_GCM_TAG_BYTES;
  } else if (svc == SDLS_SVC_AUTH) {
    tag_len = SDLS_GCM_TAG_BYTES;
  } else {
    tag_len = 0U;
  }

  sec_off = SDLS_TM_HDR_BYTES + sec_hdr_len;
  data_off = sec_off + SDLS_SEC_HDR_BYTES;

  expected_pt_len = SDLS_TM_FRAME_BYTES - data_off - tag_len - SDLS_TM_FECF_BYTES;
  if (payload_len != expected_pt_len) {
    return SDLS_ERR_FRAME_LEN_MISMATCH;
  }

  ekid = ctx->sas[spi].ekid;
  /*@ assert svc != SDLS_SVC_CLEAR ==>
        (ctx->keys[ekid].key_type == KEY_TYPE_SESSION &&
         ctx->keys[ekid].key_state == KEY_ACTIVE); */

  if (ctx->sas[spi].arsn == 0xFFFFFFFFU) {
    return SDLS_ERR_ARSN_EXHAUSTED;
  }
  next_arsn = ctx->sas[spi].arsn + 1U;

  sdls_sa_commit_arsn(ctx, spi, next_arsn);
  sdls_tm_build_frame(ctx,
                      hdr,
                      sec_hdr,
                      sec_hdr_len,
                      spi,
                      next_arsn,
                      svc,
                      ekid,
                      payload,
                      payload_len,
                      frame_out);

  /*@ assert \let s = spi;
        0 <= (integer)s < SDLS_MAX_SAS &&
        \at(ctx->sas[s].sa_state, Pre) == SA_OPERATIONAL &&
        \at(ctx->sas[s].gvcid.dir, Pre) == SDLS_DIR_TM &&
        \at(ctx->sas[s].gvcid.scid, Pre) == \at(hdr->scid, Pre) &&
        \at(ctx->sas[s].gvcid.vcid, Pre) == \at(hdr->vcid, Pre) &&
        \at(ctx->sas[s].arsn, Pre) < 4294967295 &&
        ctx->sas[s].arsn == \at(ctx->sas[s].arsn, Pre) + 1 &&
        (\forall integer i; 0 <= i < SDLS_MAX_SAS && i != (integer)s ==>
          ctx->sas[i].arsn == \at(ctx->sas[i].arsn, Pre)) &&
        frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len]     == (uint8_t)(s / 256) &&
        frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 1] == (uint8_t)(s % 256) &&
        frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 2] == (uint8_t)((ctx->sas[s].arsn >> 24U) & 0xFFU) &&
        frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 3] == (uint8_t)((ctx->sas[s].arsn >> 16U) & 0xFFU) &&
        frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 4] == (uint8_t)((ctx->sas[s].arsn >>  8U) & 0xFFU) &&
        frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 5] == (uint8_t)( ctx->sas[s].arsn         & 0xFFU); */
  /*@ assert \exists integer s;
        0 <= s < SDLS_MAX_SAS &&
        \at(ctx->sas[s].sa_state, Pre) == SA_OPERATIONAL &&
        \at(ctx->sas[s].gvcid.dir, Pre) == SDLS_DIR_TM &&
        \at(ctx->sas[s].gvcid.scid, Pre) == \at(hdr->scid, Pre) &&
        \at(ctx->sas[s].gvcid.vcid, Pre) == \at(hdr->vcid, Pre) &&
        \at(ctx->sas[s].arsn, Pre) < 4294967295 &&
        ctx->sas[s].arsn == \at(ctx->sas[s].arsn, Pre) + 1 &&
        (\forall integer i; 0 <= i < SDLS_MAX_SAS && i != s ==>
          ctx->sas[i].arsn == \at(ctx->sas[i].arsn, Pre)) &&
        frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len]     == (uint8_t)(s / 256) &&
        frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 1] == (uint8_t)(s % 256) &&
        frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 2] == (uint8_t)((ctx->sas[s].arsn >> 24U) & 0xFFU) &&
        frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 3] == (uint8_t)((ctx->sas[s].arsn >> 16U) & 0xFFU) &&
        frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 4] == (uint8_t)((ctx->sas[s].arsn >>  8U) & 0xFFU) &&
        frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 5] == (uint8_t)( ctx->sas[s].arsn         & 0xFFU); */
  return SDLS_OK;
}

/*@
  requires frame_len >= SDLS_TM_HDR_BYTES ==>
    \valid_read(frame + (0 .. ((frame_len <= SDLS_TM_FRAME_BYTES)
                               ? (integer)frame_len - 1
                               : (integer)SDLS_TM_HDR_BYTES)));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures frame_len < SDLS_TM_HDR_BYTES ==> \result == SDLS_ERR_FRAME_TOO_SHORT;
  ensures frame_len != SDLS_TM_FRAME_BYTES ==> \result != SDLS_OK;
  ensures \result == SDLS_OK ==>
    (frame_len == SDLS_TM_FRAME_BYTES &&
     (((integer)frame[0] * 256 + (integer)frame[1]) / 16384) == 0);
*/
static int32_t sdls_tm_check_prefix(const uint8_t *frame, uint32_t frame_len) {
  uint32_t w0;
  uint32_t w2;
  uint8_t h_tfvn;
  uint8_t h_shf;
  uint32_t sh_len;

  if (frame_len < SDLS_TM_HDR_BYTES) {
    return SDLS_ERR_FRAME_TOO_SHORT;
  }
  w0 = (uint32_t)frame[0] * 256U + (uint32_t)frame[1];
  w2 = (uint32_t)frame[4] * 256U + (uint32_t)frame[5];
  h_tfvn = (uint8_t)(w0 / 16384U);
  h_shf  = (uint8_t)(w2 / 32768U);
  if (h_tfvn != 0U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (h_shf == 0U) {
    sh_len = 0U;
  } else {
    uint8_t sh_id;
    uint8_t shvn;
    if (frame_len <= SDLS_TM_HDR_BYTES) {
      return SDLS_ERR_BAD_SEC_HDR;
    }
    sh_id = frame[SDLS_TM_HDR_BYTES];
    shvn = (uint8_t)((sh_id >> 6U) & 0x03U);
    if (shvn != 0U) {
      return SDLS_ERR_BAD_SEC_HDR;
    }
    sh_len = (uint32_t)(sh_id & 0x3FU) + 1U;
  }
  if (SDLS_TM_HDR_BYTES + sh_len + SDLS_SEC_HDR_BYTES + SDLS_TM_FECF_BYTES > frame_len) {
    return SDLS_ERR_BAD_SEC_HDR;
  }
  if (frame_len != SDLS_TM_FRAME_BYTES) {
    return SDLS_ERR_FRAME_LEN_MISMATCH;
  }
  return SDLS_OK;
}

int32_t sdls_tm_process_security(sdls_ctx_t *ctx,
                                 const uint8_t *frame,
                                 uint32_t frame_len,
                                 ccsds_tm_hdr_t *hdr_out,
                                 uint16_t *spi_out,
                                 uint8_t *pt_out,
                                 uint32_t *pt_len_out) {
  uint32_t w0;
  uint32_t w2;
  uint8_t h_tfvn;
  uint16_t h_scid;
  uint8_t h_vcid;
  uint8_t h_ocf;
  uint8_t h_mcfc;
  uint8_t h_vcfc;
  uint8_t h_shf;
  uint8_t h_sync;
  uint8_t h_pof;
  uint8_t h_sli;
  uint16_t h_fhp;
  uint32_t sh_len;
  uint32_t sec_off;
  uint32_t data_off;
  uint32_t mac_off;
  uint32_t pt_len;
  uint32_t tag_len;
  uint16_t spi;
  uint32_t rx_arsn;
  uint8_t svc;
  uint16_t ekid;
  int32_t pre_rc;
  int32_t crypto_rc;
  int32_t arsn_rc;

  pre_rc = sdls_tm_check_prefix(frame, frame_len);
  if (pre_rc != SDLS_OK) {
    sdls_fail_zero_pt(ctx, pt_out, SDLS_TM_MAX_PT_BYTES, pt_len_out, spi_out);
    return pre_rc;
  }

  w0 = (uint32_t)frame[0] * 256U + (uint32_t)frame[1];
  w2 = (uint32_t)frame[4] * 256U + (uint32_t)frame[5];
  h_tfvn = (uint8_t)(w0 / 16384U);
  h_scid = (uint16_t)((w0 / 16U) % 1024U);
  h_vcid = (uint8_t)((w0 / 2U) % 8U);
  h_ocf  = (uint8_t)(w0 % 2U);
  h_mcfc = frame[2];
  h_vcfc = frame[3];
  h_shf  = (uint8_t)(w2 / 32768U);
  h_sync = (uint8_t)((w2 / 16384U) % 2U);
  h_pof  = (uint8_t)((w2 / 8192U) % 2U);
  h_sli  = (uint8_t)((w2 / 2048U) % 4U);
  h_fhp  = (uint16_t)(w2 % 2048U);

  if (h_shf == 0U) {
    sh_len = 0U;
  } else {
    uint8_t sh_id = frame[SDLS_TM_HDR_BYTES];
    sh_len = (uint32_t)(sh_id & 0x3FU) + 1U;
    /*@ assert sh_len <= SDLS_TM_SEC_HDR_MAX_BYTES; */
  }

  /* Validate CRC-16 FECF first */
  if (ccsds_crc16_verify(frame, SDLS_TM_FRAME_BYTES) != 1) {
    sdls_ctx_log_event(ctx, SDLS_EID_FECF_ERR, 0U, SDLS_ERR_BAD_FECF, 0U);
    sdls_fail_zero_pt(ctx, pt_out, SDLS_TM_MAX_PT_BYTES, pt_len_out, spi_out);
    return SDLS_ERR_BAD_FECF;
  }

  sec_off = SDLS_TM_HDR_BYTES + sh_len;
  spi = (uint16_t)((uint32_t)frame[sec_off] * 256U +
                   (uint32_t)frame[sec_off + 1U]);
  rx_arsn = sdls_load_u32_be(frame + sec_off + 2U);

  if (spi >= SDLS_MAX_SAS) {
    sdls_ctx_log_event(ctx, SDLS_EID_SPI_INVALID, spi, SDLS_ERR_SA_NOT_FOUND, 0U);
    sdls_fail_zero_pt(ctx, pt_out, SDLS_TM_MAX_PT_BYTES, pt_len_out, spi_out);
    return SDLS_ERR_SA_NOT_FOUND;
  }
  /*@ assert SdlsSaSlotValid(ctx, spi); */
  if (ctx->sas[spi].sa_state != SA_OPERATIONAL) {
    sdls_ctx_log_event(ctx, SDLS_EID_SA_STATE_ERR, spi, SDLS_ERR_SA_STATE, 0U);
    sdls_fail_zero_pt(ctx, pt_out, SDLS_TM_MAX_PT_BYTES, pt_len_out, spi_out);
    return SDLS_ERR_SA_STATE;
  }

  if (ctx->sas[spi].gvcid.dir != SDLS_DIR_TM ||
      ctx->sas[spi].gvcid.scid != h_scid ||
      ctx->sas[spi].gvcid.vcid != h_vcid) {
    sdls_fail_zero_pt(ctx, pt_out, SDLS_TM_MAX_PT_BYTES, pt_len_out, spi_out);
    return SDLS_ERR_SA_GVCID_MISMATCH;
  }

  svc = ctx->sas[spi].service_type;
  if (svc == SDLS_SVC_AEAD) {
    tag_len = SDLS_GCM_TAG_BYTES;
  } else if (svc == SDLS_SVC_AUTH) {
    tag_len = SDLS_GCM_TAG_BYTES;
  } else {
    tag_len = 0U;
  }

  data_off = sec_off + SDLS_SEC_HDR_BYTES;

  ekid = ctx->sas[spi].ekid;
  /*@ assert svc != SDLS_SVC_CLEAR ==>
        (ctx->keys[ekid].key_type == KEY_TYPE_SESSION &&
         ctx->keys[ekid].key_state == KEY_ACTIVE); */

  mac_off = SDLS_TM_FRAME_BYTES - SDLS_TM_FECF_BYTES - tag_len;
  pt_len = mac_off - data_off;

  /* Verify cryptographic authenticity FIRST (fail-closed before ARSN) */
  crypto_rc = sdls_tm_process_crypto(ctx,
                                     spi,
                                     svc,
                                     ekid,
                                     rx_arsn,
                                     frame,
                                     data_off,
                                     mac_off,
                                     pt_out);
  /*@ ghost AfterTmCrypto: ; */
  if (crypto_rc != SDLS_OK) {
    sdls_ctx_log_event(ctx, SDLS_EID_AUTH_ERR, spi, SDLS_ERR_AUTH_FAILED, 1U);
    sdls_fail_zero_pt(ctx, pt_out, SDLS_TM_MAX_PT_BYTES, pt_len_out, spi_out);
    return SDLS_ERR_AUTH_FAILED;
  }

  /* Anti-replay window check (mod-2^32 wraparound safe) */
  arsn_rc = sdls_arsn_check_window(ctx->sas[spi].arsn, rx_arsn, ctx->sas[spi].arsnw);
  if (arsn_rc != SDLS_OK) {
    sdls_ctx_log_event(ctx, SDLS_EID_REPLAY_ERR, spi, SDLS_ERR_REPLAY, 1U);
    sdls_fail_zero_pt(ctx, pt_out, SDLS_TM_MAX_PT_BYTES, pt_len_out, spi_out);
    return SDLS_ERR_REPLAY;
  }

  /*@ assert \let s = spi; SdlsArsnInWindow(\at(ctx->sas[s].arsn, Pre), rx_arsn, \at(ctx->sas[s].arsnw, Pre)); */
  sdls_tm_commit_ok(ctx, spi, rx_arsn,
                    h_tfvn, h_scid, h_vcid, h_ocf, h_mcfc, h_vcfc,
                    h_shf, h_sync, h_pof, h_sli, h_fhp,
                    pt_len, hdr_out, spi_out, pt_len_out, pt_out);
  /*@ assert \let s = *spi_out;
        s == spi &&
        \at(ctx->sas[s].service_type, Pre) == svc &&
        \at(ctx->sas[s].ekid, Pre) == ekid &&
        *pt_len_out == pt_len &&
        pt_len == mac_off - data_off &&
        pt_len <= SDLS_TM_MAX_PT_BYTES &&
        ctx->sas[s].arsn == rx_arsn; */
  /*@ assert sh_len == ((hdr_out->sec_hdr_flag == 0)
                          ? 0
                          : (((integer)\at(frame[SDLS_TM_HDR_BYTES], Pre) & 0x3F) + 1)); */
  /*@ assert (svc == SDLS_SVC_CLEAR || svc == SDLS_SVC_AUTH) ==>
        (\let doff = data_off;
         \forall integer i; 0 <= i < pt_len ==>
           pt_out[i] == \at(frame[doff + i], Pre)); */
  /*@ assert (svc == SDLS_SVC_ENC || svc == SDLS_SVC_AEAD) ==>
        (\let e = ekid;
         \let s = spi;
         \let k_val = AES256_KeyFromBytes{Pre}(&ctx->keys[e].key[0]);
         \let j0    = SdlsNonceJ0Block{Pre}(&ctx->sas[s].iv_prefix[0], rx_arsn);
         \forall integer i; 0 <= i < pt_len ==>
           pt_out[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0),
                                             frame + data_off, i)); */
  /*@ assert svc == SDLS_SVC_AUTH ==>
        (\let e = ekid;
         \let s = spi;
         \let moff = mac_off;
         \forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
           \at(frame[moff + i], Pre) ==
             SdlsTmTagByte{Pre, Pre, Pre}(&ctx->keys[e].key[0], &ctx->sas[s].iv_prefix[0], rx_arsn,
                                          frame, moff, (uint8_t *)\null, 0, i)); */
  /*@ assert svc == SDLS_SVC_AEAD ==>
        (\let e = ekid;
         \let s = spi;
         \let moff = mac_off;
         \forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
           \at(frame[moff + i], Pre) ==
             SdlsTmTagByte{Pre, Pre, Pre}(&ctx->keys[e].key[0], &ctx->sas[s].iv_prefix[0], rx_arsn,
                                          frame, data_off, frame + data_off, moff - data_off, i)); */
  return SDLS_OK;
}
