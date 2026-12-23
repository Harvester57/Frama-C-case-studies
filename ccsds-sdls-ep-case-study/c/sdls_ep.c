/*
 * sdls_ep.c -- Verified clean-room ISO C99 implementation of Layer 3:
 * CCSDS 355.1-B-1 Extended Procedures (SDLS-EP) PDU codec, Key Management,
 * Security Association Management, Monitoring & Control, and Dispatcher.
 *
 * Pure ISO C99: no 128-bit extensions, zero dynamic allocation, zero pointer casts,
 * zero bitfields, zero signed-shift UB.
 */
#include "sdls_ep_spec.h"

/* ============================================================================
 * Big-Endian Wire, Reply & Scoped Crypto Wrappers (Verified Contracts)
 * ============================================================================ */

/*@
  requires \valid_read(p + (0 .. 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (integer)p[0] * 256 + (integer)p[1];
*/
static uint16_t ep_load_u16_be(const uint8_t *p) {
  return (uint16_t)((uint32_t)p[0] * 256U + (uint32_t)p[1]);
}

/*@
  requires \valid_read(p + (0 .. 3));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (uint32_t)(
    (integer)p[0] * 16777216 +
    (integer)p[1] * 65536 +
    (integer)p[2] * 256 +
    (integer)p[3]);
*/
static uint32_t ep_load_u32_be(const uint8_t *p) {
  return (uint32_t)p[0] * 16777216U +
         (uint32_t)p[1] * 65536U +
         (uint32_t)p[2] * 256U +
         (uint32_t)p[3];
}

/*@
  requires \valid(p + (0 .. 1));
  terminates \true;
  exits \false;
  assigns p[0 .. 1];
  ensures p[0] == (uint8_t)((integer)v / 256);
  ensures p[1] == (uint8_t)((integer)v % 256);
*/
static void ep_store_u16_be(uint8_t *p, uint16_t v) {
  p[0] = (uint8_t)(v / 256U);
  p[1] = (uint8_t)(v % 256U);
}

/*@
  requires \valid(p + (0 .. 3));
  terminates \true;
  exits \false;
  assigns p[0 .. 3];
  ensures p[0] == (uint8_t)(((integer)v / 16777216) % 256);
  ensures p[1] == (uint8_t)(((integer)v / 65536) % 256);
  ensures p[2] == (uint8_t)(((integer)v / 256) % 256);
  ensures p[3] == (uint8_t)((integer)v % 256);
*/
static void ep_store_u32_be(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)((v / 16777216U) % 256U);
  p[1] = (uint8_t)((v / 65536U) % 256U);
  p[2] = (uint8_t)((v / 256U) % 256U);
  p[3] = (uint8_t)(v % 256U);
}

/*@
  requires \valid(out + (0 .. SDLS_EP_HDR_BYTES - 1));
  requires sg <= 3 && pid <= 0x0F;
  requires body_len <= SDLS_EP_MAX_PDU_BYTES - SDLS_EP_HDR_BYTES;
  terminates \true;
  exits \false;
  assigns out[0 .. SDLS_EP_HDR_BYTES - 1];
  ensures out[0] == (uint8_t)(128 + (integer)sg * 16 + (integer)pid);
  ensures out[1] == 0;
  ensures out[2] == (uint8_t)(((integer)body_len * 8) / 256);
  ensures out[3] == (uint8_t)(((integer)body_len * 8) % 256);
*/
static void ep_write_reply_hdr(uint8_t out[SDLS_EP_HDR_BYTES],
                               uint8_t sg,
                               uint8_t pid,
                               uint32_t body_len) {
  uint16_t bits = (uint16_t)(body_len * 8U);
  out[0] = (uint8_t)(128U + (uint32_t)sg * 16U + (uint32_t)pid);
  out[1] = 0U;
  out[2] = (uint8_t)(bits / 256U);
  out[3] = (uint8_t)(bits % 256U);
}

/*@
  requires \valid(out + (0 .. 4));
  requires sg <= 3 && pid <= 0x0F;
  terminates \true;
  exits \false;
  assigns out[0 .. 4];
*/
static void ep_write_reply_u8(uint8_t out[5],
                              uint8_t sg,
                              uint8_t pid,
                              uint8_t val) {
  ep_write_reply_hdr(out, sg, pid, 1U);
  out[4] = val;
}

/*@
  requires \valid(out + (0 .. 7));
  requires sg <= 3 && pid <= 0x0F;
  terminates \true;
  exits \false;
  assigns out[0 .. 7];
*/
static void ep_write_reply_u16_u16(uint8_t out[8],
                                   uint8_t sg,
                                   uint8_t pid,
                                   uint16_t a,
                                   uint16_t b) {
  ep_write_reply_hdr(out, sg, pid, 4U);
  ep_store_u16_be(out + 4U, a);
  ep_store_u16_be(out + 6U, b);
}

/*@
  requires \valid(out + (0 .. 7));
  requires sg <= 3 && pid <= 0x0F;
  terminates \true;
  exits \false;
  assigns out[0 .. 7];
*/
static void ep_write_reply_u16_u8_u8(uint8_t out[8],
                                     uint8_t sg,
                                     uint8_t pid,
                                     uint16_t a,
                                     uint8_t b,
                                     uint8_t c) {
  ep_write_reply_hdr(out, sg, pid, 4U);
  ep_store_u16_be(out + 4U, a);
  out[6] = b;
  out[7] = c;
}

/*@
  requires \valid(out + (0 .. 9));
  requires sg <= 3 && pid <= 0x0F;
  terminates \true;
  exits \false;
  assigns out[0 .. 9];
*/
static void ep_write_reply_u16_u32(uint8_t out[10],
                                   uint8_t sg,
                                   uint8_t pid,
                                   uint16_t a,
                                   uint32_t b) {
  ep_write_reply_hdr(out, sg, pid, 6U);
  ep_store_u16_be(out + 4U, a);
  ep_store_u32_be(out + 6U, b);
}

/*@
  requires \valid_read(p + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == SdlsIvPrefixU64{Pre}(p);
*/
static uint64_t ep_load_u64_be(const uint8_t *p) {
  return (uint64_t)p[0] * 72057594037927936ULL +
         (uint64_t)p[1] * 281474976710656ULL +
         (uint64_t)p[2] * 1099511627776ULL +
         (uint64_t)p[3] * 4294967296ULL +
         (uint64_t)p[4] * 16777216ULL +
         (uint64_t)p[5] * 65536ULL +
         (uint64_t)p[6] * 256ULL +
         (uint64_t)p[7];
}

/*@
  requires \valid_read(iv + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == 1;
  ensures \result == 1 <==> SdlsIvPrefixIsKeyv{Pre}(iv);
*/
static int ep_iv_prefix_is_keyv(const uint8_t *iv) {
  uint64_t v = ep_load_u64_be(iv);
  uint64_t keyv = (uint64_t)SDLS_KEYV_IV_PREFIX_B0 * 72057594037927936ULL +
                  (uint64_t)SDLS_KEYV_IV_PREFIX_B1 * 281474976710656ULL;
  return (v == keyv) ? 1 : 0;
}

/*@
  requires \valid_read(a + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \valid_read(b + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == 1;
  ensures \result == 1 <==> SdlsIvPrefixEq{Pre}(a, b);
*/
static int ep_iv_prefix_eq(const uint8_t *a, const uint8_t *b) {
  uint64_t va = ep_load_u64_be(a);
  uint64_t vb = ep_load_u64_be(b);
  return (va == vb) ? 1 : 0;
}

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  requires ctx->sas[spi].sa_state != SA_KEYED && ctx->sas[spi].sa_state != SA_OPERATIONAL;
  terminates \true;
  exits \false;
  assigns ctx->sas[spi].iv_prefix[0 .. SDLS_IV_PREFIX_BYTES - 1];
  ensures SdlsCtxValid(ctx);
  ensures \forall integer b; 0 <= b < SDLS_IV_PREFIX_BYTES ==>
    ctx->sas[spi].iv_prefix[b] == 0;
*/
static void ep_sa_zero_iv_prefix(sdls_ctx_t *ctx, uint16_t spi) {
  ctx->sas[spi].iv_prefix[0] = 0U;
  ctx->sas[spi].iv_prefix[1] = 0U;
  ctx->sas[spi].iv_prefix[2] = 0U;
  ctx->sas[spi].iv_prefix[3] = 0U;
  ctx->sas[spi].iv_prefix[4] = 0U;
  ctx->sas[spi].iv_prefix[5] = 0U;
  ctx->sas[spi].iv_prefix[6] = 0U;
  ctx->sas[spi].iv_prefix[7] = 0U;
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS && k != (integer)spi ==>
        (ctx->sas[k].sa_state == \at(ctx->sas[k].sa_state, Pre) &&
         ctx->sas[k].service_type == \at(ctx->sas[k].service_type, Pre) &&
         ctx->sas[k].ekid == \at(ctx->sas[k].ekid, Pre) &&
         SdlsSaIvPrefixU64{Here}(ctx, k) == SdlsSaIvPrefixU64{Pre}(ctx, k) &&
         ctx->sas[k].gvcid.dir == \at(ctx->sas[k].gvcid.dir, Pre) &&
         ctx->sas[k].gvcid.tfvn == \at(ctx->sas[k].gvcid.tfvn, Pre) &&
         ctx->sas[k].gvcid.scid == \at(ctx->sas[k].gvcid.scid, Pre) &&
         ctx->sas[k].gvcid.vcid == \at(ctx->sas[k].gvcid.vcid, Pre)); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires \valid(log + (0 .. SDLS_MAX_LOG_ENTRIES - 1));
  terminates \true;
  exits \false;
  assigns log[0 .. SDLS_MAX_LOG_ENTRIES - 1];
*/
static void ep_clear_log_raw(sdls_log_entry_t log[SDLS_MAX_LOG_ENTRIES]) {
  uint32_t i;
  /*@
    loop invariant 0 <= i <= SDLS_MAX_LOG_ENTRIES;
    loop assigns i, log[0 .. SDLS_MAX_LOG_ENTRIES - 1];
    loop variant SDLS_MAX_LOG_ENTRIES - i;
  */
  for (i = 0U; i < SDLS_MAX_LOG_ENTRIES; i++) {
    log[i].event_id = 0U;
    log[i].spi_or_kid = 0U;
    log[i].error_code = 0;
  }
}

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  terminates \true;
  exits \false;
  assigns ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events;
  ensures SdlsCtxValid(ctx);
  ensures ctx->log_count == 0 && ctx->total_events == 0;
*/
static void ep_mc_clear_log_entries(sdls_ctx_t *ctx) {
  ep_clear_log_raw(ctx->log);
  ctx->log_count = 0U;
  ctx->total_events = 0U;
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
        (\let e = ctx->sas[k].ekid;
         0 <= e < SDLS_MAX_KEYS &&
         e == \at(ctx->sas[k].ekid, Pre) &&
         ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
         ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv + (0 .. SDLS_GCM_IV_BYTES - 1));
  requires 1 <= ct_len <= SDLS_OTAR_MAX_KEYS * SDLS_OTAR_KEY_BLOCK_BYTES;
  requires \valid_read(ct + (0 .. ct_len - 1));
  requires \valid_read(tag + (0 .. SDLS_GCM_TAG_BYTES - 1));
  requires \valid(pt + (0 .. ct_len - 1));
  requires \separated(pt + (0 .. ct_len - 1),
                      key + (0 .. AES256_KEY_BYTES - 1),
                      iv + (0 .. SDLS_GCM_IV_BYTES - 1),
                      ct + (0 .. ct_len - 1),
                      tag + (0 .. SDLS_GCM_TAG_BYTES - 1));
  terminates \true;
  exits \false;
  assigns pt[0 .. ct_len - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == -1 ==> (\forall integer i; 0 <= i < ct_len ==> pt[i] == 0);
  ensures \result == 0 <==>
    (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
      \at(tag[i], Pre) ==
        GCM_TagByte{Pre, Pre, Pre}(key, iv, SDLS_GCM_IV_BYTES, (uint8_t *)\null, 0, ct, ct_len, i));
  ensures \result == 0 ==>
    (\let k_val = AES256_KeyFromBytes{Pre}(key);
     \let j0    = GCM_KeyJ0Block{Pre}(key, iv, SDLS_GCM_IV_BYTES);
     \forall integer i; 0 <= i < ct_len ==>
       pt[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), ct, i));
*/
static int ep_gcm_open_empty_aad(const uint8_t key[AES256_KEY_BYTES],
                                 const uint8_t *iv,
                                 const uint8_t *ct,
                                 uint32_t ct_len,
                                 const uint8_t *tag,
                                 uint8_t *pt) {
  return aes256_gcm_open(key,
                         iv,
                         SDLS_GCM_IV_BYTES,
                         NULL,
                         0U,
                         ct,
                         ct_len,
                         tag,
                         pt);
}

/*@
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(iv + (0 .. SDLS_GCM_IV_BYTES - 1));
  requires pt_len <= SDLS_KEYV_CHALLENGE_BYTES;
  requires pt_len > 0 ==> \valid_read(pt + (0 .. pt_len - 1));
  requires pt_len > 0 ==> \valid(ct + (0 .. pt_len - 1));
  requires \valid(tag + (0 .. SDLS_GCM_TAG_BYTES - 1));
  requires \separated(key + (0 .. AES256_KEY_BYTES - 1),
                      tag + (0 .. SDLS_GCM_TAG_BYTES - 1));
  requires \separated(iv + (0 .. SDLS_GCM_IV_BYTES - 1),
                      tag + (0 .. SDLS_GCM_TAG_BYTES - 1));
  requires pt_len > 0 ==>
    \separated(pt + (0 .. pt_len - 1),
               ct + (0 .. pt_len - 1),
               tag + (0 .. SDLS_GCM_TAG_BYTES - 1));
  requires pt_len > 0 ==>
    \separated(ct + (0 .. pt_len - 1),
               key + (0 .. AES256_KEY_BYTES - 1),
               iv + (0 .. SDLS_GCM_IV_BYTES - 1));
  terminates \true;
  exits \false;
  assigns ct[0 .. (pt_len > 0 ? (integer)pt_len - 1 : -1)],
          tag[0 .. SDLS_GCM_TAG_BYTES - 1];
  ensures \result == 0;
  ensures \let k_val = AES256_KeyFromBytes{Pre}(key);
          \let j0    = GCM_KeyJ0Block{Pre}(key, iv, SDLS_GCM_IV_BYTES);
          (\forall integer i; 0 <= i < pt_len ==>
            ct[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0), pt, i)) &&
          (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
            tag[i] == GCM_TagByte{Pre, Pre, Here}(key, iv, SDLS_GCM_IV_BYTES, (uint8_t *)\null, 0, ct, pt_len, i));
*/
static int ep_gcm_seal_empty_aad(const uint8_t key[AES256_KEY_BYTES],
                                 const uint8_t *iv,
                                 const uint8_t *pt,
                                 uint32_t pt_len,
                                 uint8_t *ct,
                                 uint8_t tag[SDLS_GCM_TAG_BYTES]) {
  return aes256_gcm_seal(key,
                         iv,
                         SDLS_GCM_IV_BYTES,
                         NULL,
                         0U,
                         pt,
                         pt_len,
                         ct,
                         tag);
}

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == SDLS_ST_OK || \result == SDLS_ST_NOK;
*/
static uint8_t ep_run_gcm_selftest(void) {
  static const uint8_t EXPECTED_TC13_TAG[SDLS_GCM_TAG_BYTES] = {
    0x53U, 0x0FU, 0x8AU, 0xFBU, 0xC7U, 0x45U, 0x36U, 0xB9U,
    0xA9U, 0x63U, 0xB4U, 0xF1U, 0xC4U, 0xCBU, 0x73U, 0x8BU
  };
  uint8_t zero_key[AES256_KEY_BYTES];
  uint8_t zero_iv[SDLS_GCM_IV_BYTES];
  uint8_t empty_buf[1];
  uint8_t empty_ct[1];
  uint8_t tag[SDLS_GCM_TAG_BYTES];
  uint32_t i;
  int seal_rc;
  int eq;

  empty_buf[0] = 0U;
  empty_ct[0] = 0U;

  /*@
    loop invariant 0 <= i <= AES256_KEY_BYTES;
    loop assigns i, zero_key[0 .. AES256_KEY_BYTES - 1];
    loop variant AES256_KEY_BYTES - i;
  */
  for (i = 0U; i < AES256_KEY_BYTES; i++) {
    zero_key[i] = 0U;
  }
  /*@
    loop invariant 0 <= i <= SDLS_GCM_IV_BYTES;
    loop assigns i, zero_iv[0 .. SDLS_GCM_IV_BYTES - 1];
    loop variant SDLS_GCM_IV_BYTES - i;
  */
  for (i = 0U; i < SDLS_GCM_IV_BYTES; i++) {
    zero_iv[i] = 0U;
  }
  /*@
    loop invariant 0 <= i <= SDLS_GCM_TAG_BYTES;
    loop assigns i, tag[0 .. SDLS_GCM_TAG_BYTES - 1];
    loop variant SDLS_GCM_TAG_BYTES - i;
  */
  for (i = 0U; i < SDLS_GCM_TAG_BYTES; i++) {
    tag[i] = 0U;
  }

  seal_rc = ep_gcm_seal_empty_aad(zero_key, zero_iv, empty_buf, 0U, empty_ct, tag);
  eq = aes256_ct_memeq(tag, EXPECTED_TC13_TAG, SDLS_GCM_TAG_BYTES);
  if (seal_rc == 0 && eq == 1) {
    return SDLS_ST_OK;
  }
  return SDLS_ST_NOK;
}

/* ============================================================================
 * EP-PDU Header Codecs
 * ============================================================================ */

int32_t sdls_ep_parse_hdr(const uint8_t *buf,
                          uint32_t buf_len,
                          sdls_ep_hdr_t *hdr) {
  uint8_t tag;
  uint8_t rsvd;
  uint16_t bits;
  uint32_t data_bytes;

  if (buf_len < SDLS_EP_HDR_BYTES || buf_len > SDLS_EP_MAX_PDU_BYTES) {
    return SDLS_ERR_BAD_EP_PDU;
  }

  tag = buf[0];
  rsvd = buf[1];
  bits = ep_load_u16_be(buf + 2U);

  if (rsvd != 0U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  if ((bits % 8U) != 0U) {
    return SDLS_ERR_BAD_EP_PDU;
  }

  data_bytes = (uint32_t)(bits / 8U);
  if (SDLS_EP_HDR_BYTES + data_bytes != buf_len) {
    return SDLS_ERR_BAD_EP_PDU;
  }

  hdr->pdu_type = (uint8_t)(tag / 128U);
  hdr->user_flag = (uint8_t)((tag / 64U) % 2U);
  hdr->sg = (uint8_t)((tag / 16U) % 4U);
  hdr->pid = (uint8_t)(tag % 16U);
  hdr->reserved = rsvd;
  hdr->pdu_len_bits = bits;

  return SDLS_OK;
}

int32_t sdls_ep_encode_hdr(const sdls_ep_hdr_t *hdr,
                           uint8_t out[SDLS_EP_HDR_BYTES]) {
  uint32_t data_bytes;

  if (hdr->pdu_type > 1U || hdr->user_flag > 1U ||
      hdr->sg > 3U || hdr->pid > 0x0FU ||
      hdr->reserved != 0U || (hdr->pdu_len_bits % 8U) != 0U) {
    return SDLS_ERR_BAD_EP_PDU;
  }

  data_bytes = (uint32_t)(hdr->pdu_len_bits / 8U);
  if (SDLS_EP_HDR_BYTES + data_bytes > SDLS_EP_MAX_PDU_BYTES) {
    return SDLS_ERR_BAD_EP_PDU;
  }

  out[0] = (uint8_t)((uint32_t)hdr->pdu_type * 128U +
                     (uint32_t)hdr->user_flag * 64U +
                     (uint32_t)hdr->sg * 16U +
                     (uint32_t)hdr->pid);
  out[1] = hdr->reserved;
  out[2] = (uint8_t)(hdr->pdu_len_bits / 256U);
  out[3] = (uint8_t)(hdr->pdu_len_bits % 256U);

  return SDLS_OK;
}

/* ============================================================================
 * Key Management Procedures (SG_KEY_MGMT = 0x00)
 * ============================================================================ */

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires len > 0;
  requires \valid(buf + (0 .. len - 1));
  requires \separated(ctx, buf + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns buf[0 .. len - 1];
  ensures SdlsCtxValid(ctx);
  ensures SdlsKeysUnchanged{Pre, Here}(ctx);
  ensures SdlsMasterKeysUnchanged{Pre, Here}(ctx);
  ensures \forall integer i; 0 <= i < len ==> buf[i] == 0;
*/
static void ep_zero_buf_ctx(const sdls_ctx_t *ctx, uint8_t *buf, uint32_t len) {
  (void)ctx;
  aes256_secure_zero(buf, len);
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires 1 <= k_cnt <= SDLS_OTAR_MAX_KEYS;
  requires \valid_read(pt + (0 .. SDLS_OTAR_MAX_KEYS * SDLS_OTAR_KEY_BLOCK_BYTES - 1));
  requires \valid(ekids + (0 .. SDLS_OTAR_MAX_KEYS - 1));
  requires \valid(bad_ekid_out);
  requires \valid(bad_eid_out);
  requires \separated(ctx,
                      pt + (0 .. SDLS_OTAR_MAX_KEYS * SDLS_OTAR_KEY_BLOCK_BYTES - 1),
                      ekids + (0 .. SDLS_OTAR_MAX_KEYS - 1),
                      bad_ekid_out,
                      bad_eid_out);
  terminates \true;
  exits \false;
  assigns ekids[0 .. SDLS_OTAR_MAX_KEYS - 1], *bad_ekid_out, *bad_eid_out;
  ensures SdlsSasNonArsnUnchanged{Pre, Here}(ctx);
  ensures SdlsKeyMetaUnchanged{Pre, Here}(ctx);
  ensures SdlsKeysUnchanged{Pre, Here}(ctx);
  ensures SdlsMasterKeysUnchanged{Pre, Here}(ctx);
  ensures \forall integer idx; 0 <= idx < SDLS_OTAR_MAX_KEYS * SDLS_OTAR_KEY_BLOCK_BYTES ==>
    pt[idx] == \old(pt[idx]);
  ensures \result == SDLS_OK || \result == SDLS_ERR_KEY_NOT_FOUND ||
          \result == SDLS_ERR_KEY_TYPE || \result == SDLS_ERR_KEY_STATE;
  ensures \result == SDLS_OK ==> (
    (\forall integer q; 0 <= q < k_cnt ==>
      (ekids[q] == (integer)pt[q * SDLS_OTAR_KEY_BLOCK_BYTES] * 256 +
                   (integer)pt[q * SDLS_OTAR_KEY_BLOCK_BYTES + 1] &&
       SDLS_MASTER_KEY_COUNT <= ekids[q] < SDLS_MAX_KEYS &&
       ctx->keys[ekids[q]].key_type == KEY_TYPE_SESSION &&
       ctx->keys[ekids[q]].key_state != KEY_ACTIVE &&
       !SdlsKeyInUse{Here}(ctx, ekids[q]))) &&
    (\forall integer a, c; 0 <= a < c < k_cnt ==> ekids[a] != ekids[c])
  );
*/
static int32_t ep_otar_validate_blocks(const sdls_ctx_t *ctx,
                                       const uint8_t pt[SDLS_OTAR_MAX_KEYS * SDLS_OTAR_KEY_BLOCK_BYTES],
                                       uint32_t k_cnt,
                                       uint16_t ekids[SDLS_OTAR_MAX_KEYS],
                                       uint16_t *bad_ekid_out,
                                       uint8_t *bad_eid_out) {
  uint32_t j;
  uint32_t p;
  uint32_t s;

  *bad_ekid_out = 0U;
  *bad_eid_out = SDLS_EID_OTAR_MK_ERR;

  /*@
    loop invariant 0 <= j <= k_cnt;
    loop invariant SdlsSasNonArsnUnchanged{Pre, Here}(ctx);
    loop invariant SdlsKeyMetaUnchanged{Pre, Here}(ctx);
    loop invariant SdlsKeysUnchanged{Pre, Here}(ctx);
    loop invariant \forall integer q; 0 <= q < j ==>
      (ekids[q] == (integer)pt[q * SDLS_OTAR_KEY_BLOCK_BYTES] * 256 +
                   (integer)pt[q * SDLS_OTAR_KEY_BLOCK_BYTES + 1] &&
       SDLS_MASTER_KEY_COUNT <= ekids[q] < SDLS_MAX_KEYS &&
       ctx->keys[ekids[q]].key_type == KEY_TYPE_SESSION &&
       ctx->keys[ekids[q]].key_state != KEY_ACTIVE &&
       !SdlsKeyInUse{Here}(ctx, ekids[q]));
    loop invariant \forall integer a, c; 0 <= a < c < j ==> ekids[a] != ekids[c];
    loop assigns j, p, s, ekids[0 .. SDLS_OTAR_MAX_KEYS - 1], *bad_ekid_out, *bad_eid_out;
    loop variant k_cnt - j;
  */
  for (j = 0U; j < k_cnt; j++) {
    uint32_t off = j * SDLS_OTAR_KEY_BLOCK_BYTES;
    uint16_t ekid = ep_load_u16_be(pt + off);
    if (ekid >= SDLS_MAX_KEYS) {
      *bad_ekid_out = ekid;
      *bad_eid_out = SDLS_EID_OTAR_MK_ERR;
      return SDLS_ERR_KEY_NOT_FOUND;
    }
    /*@
      loop invariant 0 <= p <= j;
      loop invariant \forall integer a; 0 <= a < p ==> ekids[a] != ekid;
      loop assigns p;
      loop variant j - p;
    */
    for (p = 0U; p < j; p++) {
      if (ekids[p] == ekid) {
        *bad_ekid_out = ekid;
        *bad_eid_out = SDLS_EID_OTAR_MK_ERR;
        return SDLS_ERR_KEY_NOT_FOUND;
      }
    }
    if (ctx->keys[ekid].key_type != KEY_TYPE_SESSION) {
      *bad_ekid_out = ekid;
      *bad_eid_out = SDLS_EID_OTAR_MK_ERR;
      return SDLS_ERR_KEY_TYPE;
    }
    /*@ assert SdlsKeySlotValid(ctx, ekid); */
    /*@ assert ekid >= SDLS_MASTER_KEY_COUNT; */
    if (ctx->keys[ekid].key_state == KEY_ACTIVE) {
      *bad_ekid_out = ekid;
      *bad_eid_out = SDLS_EID_KEY_TRANSITION_ERR;
      return SDLS_ERR_KEY_STATE;
    }
    /*@
      loop invariant 0 <= s <= SDLS_MAX_SAS;
      loop invariant \forall integer r; 0 <= r < s ==>
        !(SA_KEYED <= ctx->sas[r].sa_state <= SA_OPERATIONAL &&
          ctx->sas[r].service_type != SDLS_SVC_CLEAR &&
          ctx->sas[r].ekid == ekid);
      loop assigns s;
      loop variant SDLS_MAX_SAS - s;
    */
    for (s = 0U; s < SDLS_MAX_SAS; s++) {
      uint8_t st = ctx->sas[s].sa_state;
      if (st == SA_KEYED || st == SA_OPERATIONAL) {
        if (ctx->sas[s].service_type != SDLS_SVC_CLEAR) {
          if (ctx->sas[s].ekid == ekid) {
            *bad_ekid_out = ekid;
            *bad_eid_out = SDLS_EID_KEY_TRANSITION_ERR;
            return SDLS_ERR_KEY_STATE;
          }
        }
      }
    }
    ekids[j] = ekid;
  }
  return SDLS_OK;
}

/*@
  requires \valid(ctx);
  requires SDLS_MASTER_KEY_COUNT <= ekid < SDLS_MAX_KEYS;
  requires \valid_read(key_src + (0 .. AES256_KEY_BYTES - 1));
  requires \separated(ctx, key_src + (0 .. AES256_KEY_BYTES - 1));
  terminates \true;
  exits \false;
  assigns ctx->keys[ekid].key[0 .. AES256_KEY_BYTES - 1];
  ensures SdlsSasNonArsnUnchanged{Pre, Here}(ctx);
  ensures SdlsKeyMetaUnchanged{Pre, Here}(ctx);
  ensures SdlsMasterKeysUnchanged{Pre, Here}(ctx);
  ensures \forall integer b; 0 <= b < AES256_KEY_BYTES ==>
    ctx->keys[ekid].key[b] == \old(key_src[b]);
  ensures \forall integer k, b;
    0 <= k < SDLS_MAX_KEYS && k != ekid && 0 <= b < AES256_KEY_BYTES ==>
      ctx->keys[k].key[b] == \old(ctx->keys[k].key[b]);
*/
static void ep_otar_copy_one_key(sdls_ctx_t *ctx,
                                 uint16_t ekid,
                                 const uint8_t key_src[AES256_KEY_BYTES]) {
  uint32_t b;
  /*@
    loop invariant 0 <= b <= AES256_KEY_BYTES;
    loop invariant SdlsSasNonArsnUnchanged{Pre, Here}(ctx);
    loop invariant SdlsKeyMetaUnchanged{Pre, Here}(ctx);
    loop invariant \forall integer kb; 0 <= kb < b ==>
      ctx->keys[ekid].key[kb] == key_src[kb];
    loop invariant \forall integer k, kb;
      0 <= k < SDLS_MAX_KEYS && k != ekid && 0 <= kb < AES256_KEY_BYTES ==>
        ctx->keys[k].key[kb] == \at(ctx->keys[k].key[kb], Pre);
    loop assigns b, ctx->keys[ekid].key[0 .. AES256_KEY_BYTES - 1];
    loop variant AES256_KEY_BYTES - b;
  */
  for (b = 0U; b < AES256_KEY_BYTES; b++) {
    ctx->keys[ekid].key[b] = key_src[b];
  }
}

/*@
  predicate EpOtarRawOk{L_k, L_d, L_p}(
      uint8_t *key, uint8_t *data, integer ct_len, uint8_t *pt) =
    (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
      \at(data[14 + ct_len + i], L_d) ==
        GCM_TagByte{L_k, L_d, L_d}(key, data + 2, SDLS_GCM_IV_BYTES,
                                   (uint8_t *)\null, 0, data + 14, ct_len, i)) &&
    (\let k_val = AES256_KeyFromBytes{L_k}(key);
     \let j0    = GCM_KeyJ0Block{L_k}(key, data + 2, SDLS_GCM_IV_BYTES);
     \forall integer idx; 0 <= idx < ct_len ==>
       \at(pt[idx], L_p) == GCM_GctrByteKey{L_d}(k_val, GCM_Inc32Block(j0), data + 14, idx));
*/

/*@
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires 1 <= ct_len <= SDLS_OTAR_MAX_KEYS * SDLS_OTAR_KEY_BLOCK_BYTES;
  requires \valid_read(data + (0 .. 14 + ct_len + SDLS_GCM_TAG_BYTES - 1));
  requires \valid(pt + (0 .. ct_len - 1));
  requires \separated(pt + (0 .. ct_len - 1),
                      key + (0 .. AES256_KEY_BYTES - 1),
                      data + (0 .. 14 + ct_len + SDLS_GCM_TAG_BYTES - 1));
  terminates \true;
  exits \false;
  assigns pt[0 .. ct_len - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==> EpOtarRawOk{Pre, Pre, Here}(key, data, ct_len, pt);
*/
static int ep_otar_gcm_open_raw(const uint8_t key[AES256_KEY_BYTES],
                                const uint8_t *data,
                                uint32_t ct_len,
                                uint8_t *pt) {
  return ep_gcm_open_empty_aad(key,
                               data + 2U,
                               data + 14U,
                               ct_len,
                               data + 14U + ct_len,
                               pt);
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires mkid < SDLS_MAX_KEYS;
  requires 1 <= ct_len <= SDLS_OTAR_MAX_KEYS * SDLS_OTAR_KEY_BLOCK_BYTES;
  requires \valid_read(data + (0 .. 14 + ct_len + SDLS_GCM_TAG_BYTES - 1));
  requires \valid(pt + (0 .. SDLS_OTAR_MAX_KEYS * SDLS_OTAR_KEY_BLOCK_BYTES - 1));
  requires \separated(pt + (0 .. SDLS_OTAR_MAX_KEYS * SDLS_OTAR_KEY_BLOCK_BYTES - 1),
                      ctx,
                      data + (0 .. 14 + ct_len + SDLS_GCM_TAG_BYTES - 1));
  requires \separated(ctx, data + (0 .. 14 + ct_len + SDLS_GCM_TAG_BYTES - 1));
  terminates \true;
  exits \false;
  assigns pt[0 .. SDLS_OTAR_MAX_KEYS * SDLS_OTAR_KEY_BLOCK_BYTES - 1];
  ensures SdlsCtxValid(ctx);
  ensures SdlsSasNonArsnUnchanged{Pre, Here}(ctx);
  ensures SdlsKeyMetaUnchanged{Pre, Here}(ctx);
  ensures SdlsKeysUnchanged{Pre, Here}(ctx);
  ensures SdlsMasterKeysUnchanged{Pre, Here}(ctx);
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==> EpOtarRawOk{Pre, Pre, Here}(&ctx->keys[mkid].key[0], data, ct_len, pt);
*/
static int ep_otar_gcm_open_ctx(const sdls_ctx_t *ctx,
                                uint16_t mkid,
                                const uint8_t *data,
                                uint32_t ct_len,
                                uint8_t pt[SDLS_OTAR_MAX_KEYS * SDLS_OTAR_KEY_BLOCK_BYTES]) {
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  int rc = ep_otar_gcm_open_raw(ctx->keys[mkid].key, data, ct_len, pt);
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

int32_t sdls_ep_key_otar(sdls_ctx_t *ctx,
                         const uint8_t *data,
                         uint32_t data_len) {
  uint32_t ct_len;
  uint32_t k_cnt;
  uint16_t mkid;
  uint8_t pt[SDLS_OTAR_MAX_KEYS * SDLS_OTAR_KEY_BLOCK_BYTES];
  uint16_t ekids[SDLS_OTAR_MAX_KEYS];
  uint16_t bad_ekid = 0U;
  uint8_t bad_eid = SDLS_EID_OTAR_MK_ERR;
  uint32_t j;
  int gcm_rc;
  int32_t val_rc;

  if (data_len < 30U + SDLS_OTAR_KEY_BLOCK_BYTES) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  ct_len = data_len - 30U;
  if ((ct_len % SDLS_OTAR_KEY_BLOCK_BYTES) != 0U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  k_cnt = ct_len / SDLS_OTAR_KEY_BLOCK_BYTES;
  if (k_cnt < 1U || k_cnt > SDLS_OTAR_MAX_KEYS) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  //@ assert ct_len == k_cnt * SDLS_OTAR_KEY_BLOCK_BYTES;
  //@ assert 34 <= ct_len <= 136;

  mkid = ep_load_u16_be(data);
  if (mkid >= SDLS_MAX_KEYS) {
    sdls_ctx_log_event(ctx, SDLS_EID_MKID_INVALID, mkid, SDLS_ERR_KEY_NOT_FOUND, 1U);
    return SDLS_ERR_KEY_NOT_FOUND;
  }
  if (ctx->keys[mkid].key_type != KEY_TYPE_MASTER) {
    sdls_ctx_log_event(ctx, SDLS_EID_MKID_INVALID, mkid, SDLS_ERR_KEY_TYPE, 1U);
    return SDLS_ERR_KEY_TYPE;
  }
  if (ctx->keys[mkid].key_state != KEY_ACTIVE) {
    sdls_ctx_log_event(ctx, SDLS_EID_MKID_STATE_ERR, mkid, SDLS_ERR_KEY_STATE, 1U);
    return SDLS_ERR_KEY_STATE;
  }

  gcm_rc = ep_otar_gcm_open_ctx(ctx, mkid, data, ct_len, pt);
  if (gcm_rc != 0) {
    ep_zero_buf_ctx(ctx, pt, (uint32_t)sizeof(pt));
    sdls_ctx_log_event(ctx, SDLS_EID_AUTH_ERR, mkid, SDLS_ERR_AUTH_FAILED, 1U);
    /*@ assert SdlsMasterKeysUnchanged{Pre, Here}(ctx); */
    return SDLS_ERR_AUTH_FAILED;
  }

  /* Phase 1: Validate all K blocks atomically before modifying ctx->keys[] */
  val_rc = ep_otar_validate_blocks(ctx, pt, k_cnt, ekids, &bad_ekid, &bad_eid);
  if (val_rc != SDLS_OK) {
    ep_zero_buf_ctx(ctx, pt, (uint32_t)sizeof(pt));
    sdls_ctx_log_event(ctx, bad_eid, bad_ekid, val_rc, 1U);
    /*@ assert SdlsMasterKeysUnchanged{Pre, Here}(ctx); */
    return val_rc;
  }
  /*@ ghost AfterOtarVal: ; */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid{Pre}(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid{Pre}(ctx, k); */
  /*@ ghost
    uint32_t gki;
    /@
      loop invariant 0 <= gki <= SDLS_MAX_KEYS;
      loop invariant \forall integer q; 0 <= q < gki ==> ctx->keys[q].key_state <= KEY_EMPTY;
      loop assigns gki;
      loop variant SDLS_MAX_KEYS - gki;
    @/
    for (gki = 0U; gki < SDLS_MAX_KEYS; gki++) {
      /@ assert \let k = gki; SdlsKeySlotValid{Pre}(ctx, k); @/
      /@ assert \let k = gki; ctx->keys[k].key_state == \at(ctx->keys[k].key_state, Pre); @/
    }
  */

  /* Phase 2: Atomic commit of all K session keys into KEY_PREACTIVE */
  /*@
    loop invariant 0 <= j <= k_cnt;
    loop invariant \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
      (ctx->sas[k].sa_state == \at(ctx->sas[k].sa_state, Pre) &&
       ctx->sas[k].service_type == \at(ctx->sas[k].service_type, Pre) &&
       ctx->sas[k].ekid == \at(ctx->sas[k].ekid, Pre) &&
       SdlsSaIvPrefixU64{Here}(ctx, k) == SdlsSaIvPrefixU64{Pre}(ctx, k) &&
       ctx->sas[k].gvcid.dir == \at(ctx->sas[k].gvcid.dir, Pre) &&
       ctx->sas[k].gvcid.tfvn == \at(ctx->sas[k].gvcid.tfvn, Pre) &&
       ctx->sas[k].gvcid.scid == \at(ctx->sas[k].gvcid.scid, Pre) &&
       ctx->sas[k].gvcid.vcid == \at(ctx->sas[k].gvcid.vcid, Pre));
    loop invariant \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
      (ctx->sas[k].spi == \at(ctx->sas[k].spi, Pre) &&
       ctx->sas[k].arsnw == \at(ctx->sas[k].arsnw, Pre));
    loop invariant SdlsMasterKeysUnchanged{Pre, Here}(ctx);
    loop invariant \forall integer idx; 0 <= idx < ct_len ==>
      pt[idx] == \at(pt[idx], AfterOtarVal);
    loop invariant \forall integer q; 0 <= q < k_cnt ==>
      (\let e = ekids[q];
       e == \at(ekids[q], AfterOtarVal) &&
       e == (integer)\at(pt[q * SDLS_OTAR_KEY_BLOCK_BYTES], AfterOtarVal) * 256 +
            (integer)\at(pt[q * SDLS_OTAR_KEY_BLOCK_BYTES + 1], AfterOtarVal) &&
       SDLS_MASTER_KEY_COUNT <= e < SDLS_MAX_KEYS &&
       \at(ctx->keys[e].key_type, Pre) == KEY_TYPE_SESSION &&
       \at(ctx->keys[e].key_state, Pre) != KEY_ACTIVE &&
       !SdlsKeyInUse{Pre}(ctx, e));
    loop invariant \forall integer a, c; 0 <= a < c < k_cnt ==> ekids[a] != ekids[c];
    loop invariant \forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
      (ctx->keys[k].kid == \at(ctx->keys[k].kid, Pre) &&
       ctx->keys[k].key_type == \at(ctx->keys[k].key_type, Pre) &&
       ctx->keys[k].key_state <= KEY_EMPTY &&
       (SdlsKeyInUse{Pre}(ctx, k) ==> ctx->keys[k].key_state == \at(ctx->keys[k].key_state, Pre)) &&
       (ctx->keys[k].key_state == \at(ctx->keys[k].key_state, Pre) ||
        (ctx->keys[k].key_type == KEY_TYPE_SESSION &&
         ctx->keys[k].key_state == KEY_PREACTIVE)));
    loop invariant \forall integer q; 0 <= q < j ==>
      (ctx->keys[ekids[q]].key_state == KEY_PREACTIVE &&
       ctx->keys[ekids[q]].key_type == KEY_TYPE_SESSION &&
       (\forall integer kb; 0 <= kb < AES256_KEY_BYTES ==>
         ctx->keys[ekids[q]].key[kb] ==
           \at(pt[q * SDLS_OTAR_KEY_BLOCK_BYTES + 2 + kb], AfterOtarVal)));
    loop assigns j, ctx->keys[0 .. SDLS_MAX_KEYS - 1];
    loop variant k_cnt - j;
  */
  for (j = 0U; j < k_cnt; j++) {
    uint16_t ekid = ekids[j];
    uint32_t off = j * SDLS_OTAR_KEY_BLOCK_BYTES + 2U;
    /*@ ghost BeforeOtarStep: ; */
    ep_otar_copy_one_key(ctx, ekid, pt + off);
    /*@ ghost AfterOtarCopy: ; */
    /*@ assert \forall integer kb; 0 <= kb < AES256_KEY_BYTES ==>
          ctx->keys[ekid].key[kb] == \at(pt[off + kb], BeforeOtarStep); */
    /*@ assert \let idx = j;
          \forall integer kb; 0 <= kb < AES256_KEY_BYTES ==>
            \at(pt[off + kb], BeforeOtarStep) ==
              \at(pt[idx * SDLS_OTAR_KEY_BLOCK_BYTES + 2 + kb], AfterOtarVal); */
    /*@ assert \let idx = j;
          \forall integer kb; 0 <= kb < AES256_KEY_BYTES ==>
            ctx->keys[ekid].key[kb] ==
              \at(pt[idx * SDLS_OTAR_KEY_BLOCK_BYTES + 2 + kb], AfterOtarVal); */
    ctx->keys[ekid].key_state = KEY_PREACTIVE;
    /*@ ghost
      uint32_t gq;
      /@
        loop invariant 0 <= gq <= j + 1;
        loop invariant \forall integer q; 0 <= q < gq ==>
          (ctx->keys[ekids[q]].key_state == KEY_PREACTIVE &&
           ctx->keys[ekids[q]].key_type == KEY_TYPE_SESSION &&
           (\forall integer kb; 0 <= kb < AES256_KEY_BYTES ==>
             ctx->keys[ekids[q]].key[kb] ==
               \at(pt[q * SDLS_OTAR_KEY_BLOCK_BYTES + 2 + kb], AfterOtarVal)));
        loop assigns gq;
        loop variant (j + 1) - gq;
      @/
      for (gq = 0U; gq <= j; gq++) {
        /@ assert gq == j ==> ekids[gq] == ekid; @/
        /@ assert gq < j  ==> ekids[gq] != ekid; @/
        /@ assert \let e = ekids[gq];
                  ctx->keys[e].key_state == KEY_PREACTIVE &&
                  ctx->keys[e].key_type == KEY_TYPE_SESSION; @/
        /@ assert \let e = ekids[gq];
                  \forall integer kb; 0 <= kb < AES256_KEY_BYTES ==>
                    ctx->keys[e].key[kb] == \at(ctx->keys[e].key[kb], AfterOtarCopy); @/
        /@ assert \let e = ekids[gq];
                  gq < j ==>
                    (\forall integer kb; 0 <= kb < AES256_KEY_BYTES ==>
                      \at(ctx->keys[e].key[kb], AfterOtarCopy) ==
                        \at(ctx->keys[e].key[kb], BeforeOtarStep)); @/
        /@ assert \let idx = gq;
                  \let e = ekids[idx];
                  \forall integer kb; 0 <= kb < AES256_KEY_BYTES ==>
                    ctx->keys[e].key[kb] ==
                      \at(pt[idx * SDLS_OTAR_KEY_BLOCK_BYTES + 2 + kb], AfterOtarVal); @/
      }
      uint32_t gm;
      /@
        loop invariant 0 <= gm <= SDLS_MASTER_KEY_COUNT;
        loop invariant \forall integer m; 0 <= m < gm ==>
          (ctx->keys[m].kid == \at(ctx->keys[m].kid, Pre) &&
           ctx->keys[m].key_type == \at(ctx->keys[m].key_type, Pre) &&
           ctx->keys[m].key_state == \at(ctx->keys[m].key_state, Pre) &&
           (\forall integer kb; 0 <= kb < AES256_KEY_BYTES ==>
             ctx->keys[m].key[kb] == \at(ctx->keys[m].key[kb], Pre)));
        loop assigns gm;
        loop variant SDLS_MASTER_KEY_COUNT - gm;
      @/
      for (gm = 0U; gm < SDLS_MASTER_KEY_COUNT; gm++) {
        /@ assert gm != (integer)ekid; @/
        /@ assert \let m = gm;
                  \at(ctx->keys[m].kid, BeforeOtarStep) == \at(ctx->keys[m].kid, Pre) &&
                  \at(ctx->keys[m].key_type, BeforeOtarStep) == \at(ctx->keys[m].key_type, Pre) &&
                  \at(ctx->keys[m].key_state, BeforeOtarStep) == \at(ctx->keys[m].key_state, Pre) &&
                  (\forall integer kb; 0 <= kb < AES256_KEY_BYTES ==>
                    \at(ctx->keys[m].key[kb], BeforeOtarStep) == \at(ctx->keys[m].key[kb], Pre)); @/
        /@ assert \let m = gm;
                  \at(ctx->keys[m].kid, AfterOtarCopy) == \at(ctx->keys[m].kid, BeforeOtarStep) &&
                  \at(ctx->keys[m].key_type, AfterOtarCopy) == \at(ctx->keys[m].key_type, BeforeOtarStep) &&
                  \at(ctx->keys[m].key_state, AfterOtarCopy) == \at(ctx->keys[m].key_state, BeforeOtarStep); @/
        /@ assert \let m = gm;
                  ctx->keys[m].kid == \at(ctx->keys[m].kid, AfterOtarCopy) &&
                  ctx->keys[m].key_type == \at(ctx->keys[m].key_type, AfterOtarCopy) &&
                  ctx->keys[m].key_state == \at(ctx->keys[m].key_state, AfterOtarCopy); @/
        /@ assert \let m = gm;
                  \forall integer kb; 0 <= kb < AES256_KEY_BYTES ==>
                  ctx->keys[m].key[kb] == \at(ctx->keys[m].key[kb], BeforeOtarStep); @/
        /@ assert \let m = gm;
                  ctx->keys[m].kid == \at(ctx->keys[m].kid, Pre) &&
                  ctx->keys[m].key_type == \at(ctx->keys[m].key_type, Pre) &&
                  ctx->keys[m].key_state == \at(ctx->keys[m].key_state, Pre) &&
                  (\forall integer kb; 0 <= kb < AES256_KEY_BYTES ==>
                    ctx->keys[m].key[kb] == \at(ctx->keys[m].key[kb], Pre)); @/
      }
      /@ assert SdlsMasterKeysUnchanged{Pre, Here}(ctx); @/
      uint32_t gs;
      /@
        loop invariant 0 <= gs <= SDLS_MAX_SAS;
        loop invariant \forall integer k; 0 <= k < gs ==>
          (ctx->sas[k].sa_state == \at(ctx->sas[k].sa_state, Pre) &&
           ctx->sas[k].service_type == \at(ctx->sas[k].service_type, Pre) &&
           ctx->sas[k].ekid == \at(ctx->sas[k].ekid, Pre) &&
           SdlsSaIvPrefixU64{Here}(ctx, k) == SdlsSaIvPrefixU64{Pre}(ctx, k) &&
           ctx->sas[k].gvcid.dir == \at(ctx->sas[k].gvcid.dir, Pre) &&
           ctx->sas[k].gvcid.tfvn == \at(ctx->sas[k].gvcid.tfvn, Pre) &&
           ctx->sas[k].gvcid.scid == \at(ctx->sas[k].gvcid.scid, Pre) &&
           ctx->sas[k].gvcid.vcid == \at(ctx->sas[k].gvcid.vcid, Pre));
        loop assigns gs;
        loop variant SDLS_MAX_SAS - gs;
      @/
      for (gs = 0U; gs < SDLS_MAX_SAS; gs++) {
        /@ assert \let k = gs;
                  \at(ctx->sas[k].sa_state, AfterOtarCopy) == \at(ctx->sas[k].sa_state, BeforeOtarStep) &&
                  \at(ctx->sas[k].service_type, AfterOtarCopy) == \at(ctx->sas[k].service_type, BeforeOtarStep) &&
                  \at(ctx->sas[k].ekid, AfterOtarCopy) == \at(ctx->sas[k].ekid, BeforeOtarStep) &&
                  SdlsSaIvPrefixU64{AfterOtarCopy}(ctx, k) == SdlsSaIvPrefixU64{BeforeOtarStep}(ctx, k) &&
                  \at(ctx->sas[k].gvcid.dir, AfterOtarCopy) == \at(ctx->sas[k].gvcid.dir, BeforeOtarStep) &&
                  \at(ctx->sas[k].gvcid.tfvn, AfterOtarCopy) == \at(ctx->sas[k].gvcid.tfvn, BeforeOtarStep) &&
                  \at(ctx->sas[k].gvcid.scid, AfterOtarCopy) == \at(ctx->sas[k].gvcid.scid, BeforeOtarStep) &&
                  \at(ctx->sas[k].gvcid.vcid, AfterOtarCopy) == \at(ctx->sas[k].gvcid.vcid, BeforeOtarStep); @/
        /@ assert \let k = gs;
                  \forall integer b; 0 <= b < SDLS_IV_PREFIX_BYTES ==>
                    ctx->sas[k].iv_prefix[b] == \at(ctx->sas[k].iv_prefix[b], AfterOtarCopy); @/
        /@ assert \let k = gs;
                  SdlsSaIvPrefixU64{Here}(ctx, k) == SdlsSaIvPrefixU64{AfterOtarCopy}(ctx, k); @/
        /@ assert \let k = gs;
                  ctx->sas[k].sa_state == \at(ctx->sas[k].sa_state, AfterOtarCopy) &&
                  ctx->sas[k].service_type == \at(ctx->sas[k].service_type, AfterOtarCopy) &&
                  ctx->sas[k].ekid == \at(ctx->sas[k].ekid, AfterOtarCopy) &&
                  ctx->sas[k].gvcid.dir == \at(ctx->sas[k].gvcid.dir, AfterOtarCopy) &&
                  ctx->sas[k].gvcid.tfvn == \at(ctx->sas[k].gvcid.tfvn, AfterOtarCopy) &&
                  ctx->sas[k].gvcid.scid == \at(ctx->sas[k].gvcid.scid, AfterOtarCopy) &&
                  ctx->sas[k].gvcid.vcid == \at(ctx->sas[k].gvcid.vcid, AfterOtarCopy); @/
        /@ assert \let k = gs;
                  \at(ctx->sas[k].sa_state, BeforeOtarStep) == \at(ctx->sas[k].sa_state, Pre) &&
                  \at(ctx->sas[k].service_type, BeforeOtarStep) == \at(ctx->sas[k].service_type, Pre) &&
                  \at(ctx->sas[k].ekid, BeforeOtarStep) == \at(ctx->sas[k].ekid, Pre) &&
                  SdlsSaIvPrefixU64{BeforeOtarStep}(ctx, k) == SdlsSaIvPrefixU64{Pre}(ctx, k) &&
                  \at(ctx->sas[k].gvcid.dir, BeforeOtarStep) == \at(ctx->sas[k].gvcid.dir, Pre) &&
                  \at(ctx->sas[k].gvcid.tfvn, BeforeOtarStep) == \at(ctx->sas[k].gvcid.tfvn, Pre) &&
                  \at(ctx->sas[k].gvcid.scid, BeforeOtarStep) == \at(ctx->sas[k].gvcid.scid, Pre) &&
                  \at(ctx->sas[k].gvcid.vcid, BeforeOtarStep) == \at(ctx->sas[k].gvcid.vcid, Pre); @/
        /@ assert \let k = gs;
                  ctx->sas[k].sa_state == \at(ctx->sas[k].sa_state, Pre) &&
                  ctx->sas[k].service_type == \at(ctx->sas[k].service_type, Pre) &&
                  ctx->sas[k].ekid == \at(ctx->sas[k].ekid, Pre) &&
                  SdlsSaIvPrefixU64{Here}(ctx, k) == SdlsSaIvPrefixU64{Pre}(ctx, k) &&
                  ctx->sas[k].gvcid.dir == \at(ctx->sas[k].gvcid.dir, Pre) &&
                  ctx->sas[k].gvcid.tfvn == \at(ctx->sas[k].gvcid.tfvn, Pre) &&
                  ctx->sas[k].gvcid.scid == \at(ctx->sas[k].gvcid.scid, Pre) &&
                  ctx->sas[k].gvcid.vcid == \at(ctx->sas[k].gvcid.vcid, Pre); @/
      }
      /@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); @/
    */
  }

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
         ((ctx->sas[q].sa_state == SA_KEYED || ctx->sas[q].sa_state == SA_OPERATIONAL) &&
          ctx->sas[q].service_type != SDLS_SVC_CLEAR ==>
           ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)));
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
           ((ctx->sas[k].sa_state == SA_KEYED || ctx->sas[k].sa_state == SA_OPERATIONAL) &&
            ctx->sas[k].service_type != SDLS_SVC_CLEAR ==>
             ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); @/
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
  /*@ assert SdlsMasterKeysUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsOtarTagValid{Pre}(ctx, mkid, data, ct_len); */
  /*@ assert \forall integer idx; 0 <= idx < ct_len ==>
        \at(pt[idx], AfterOtarVal) == SdlsOtarDecByte{Pre}(ctx, mkid, data, idx); */
  /*@ assert \forall integer q; 0 <= q < k_cnt ==>
        (\let ek = SdlsOtarDecEkid{Pre}(ctx, mkid, data, q);
         ek == ekids[q] &&
         0 <= ek < SDLS_MAX_KEYS &&
         ctx->keys[ek].key_type == KEY_TYPE_SESSION &&
         ctx->keys[ek].key_state == KEY_PREACTIVE &&
         (\forall integer kb; 0 <= kb < AES256_KEY_BYTES ==>
           ctx->keys[ek].key[kb] ==
             SdlsOtarDecByte{Pre}(ctx, mkid, data, q * SDLS_OTAR_KEY_BLOCK_BYTES + 2 + kb))); */
  /*@ ghost BeforeOtarZero: ; */
  ep_zero_buf_ctx(ctx, pt, (uint32_t)sizeof(pt));
  /*@ assert \forall integer m; 0 <= m < SDLS_MASTER_KEY_COUNT ==>
        (ctx->keys[m].kid == \at(ctx->keys[m].kid, Pre) &&
         ctx->keys[m].key_type == \at(ctx->keys[m].key_type, Pre) &&
         ctx->keys[m].key_state == \at(ctx->keys[m].key_state, Pre) &&
         (\forall integer b; 0 <= b < AES256_KEY_BYTES ==>
           ctx->keys[m].key[b] == \at(ctx->keys[m].key[b], Pre))); */
  /*@ assert SdlsMasterKeysUnchanged{Pre, Here}(ctx); */
  return SDLS_OK;
}

int32_t sdls_ep_key_activate(sdls_ctx_t *ctx,
                             const uint8_t *data,
                             uint32_t data_len) {
  uint32_t k_cnt;
  uint16_t kids[SDLS_OTAR_MAX_KEYS];
  uint32_t i;
  uint32_t p;

  if (data_len == 0U || (data_len % 2U) != 0U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  k_cnt = data_len / 2U;
  if (k_cnt < 1U || k_cnt > SDLS_OTAR_MAX_KEYS) {
    return SDLS_ERR_BAD_EP_PDU;
  }

  /*@
    loop invariant 0 <= i <= SDLS_OTAR_MAX_KEYS;
    loop assigns i, kids[0 .. SDLS_OTAR_MAX_KEYS - 1];
    loop variant SDLS_OTAR_MAX_KEYS - i;
  */
  for (i = 0U; i < SDLS_OTAR_MAX_KEYS; i++) {
    kids[i] = 0U;
  }

  /*@
    loop invariant 0 <= i <= k_cnt;
    loop invariant \forall integer q; 0 <= q < i ==>
      (kids[q] == (integer)data[2 * q] * 256 + (integer)data[2 * q + 1] &&
       kids[q] < SDLS_MAX_KEYS &&
       ctx->keys[kids[q]].key_type == KEY_TYPE_SESSION &&
       ctx->keys[kids[q]].key_state == KEY_PREACTIVE);
    loop invariant \forall integer a, c; 0 <= a < c < i ==> kids[a] != kids[c];
    loop assigns i, p, kids[0 .. SDLS_OTAR_MAX_KEYS - 1];
    loop variant k_cnt - i;
  */
  for (i = 0U; i < k_cnt; i++) {
    uint16_t kid = ep_load_u16_be(data + 2U * i);
    if (kid >= SDLS_MAX_KEYS) {
      return SDLS_ERR_KEY_NOT_FOUND;
    }
    /*@
      loop invariant 0 <= p <= i;
      loop invariant \forall integer a; 0 <= a < p ==> kids[a] != kid;
      loop assigns p;
      loop variant i - p;
    */
    for (p = 0U; p < i; p++) {
      if (kids[p] == kid) {
        return SDLS_ERR_INVALID_ARG;
      }
    }
    if (ctx->keys[kid].key_type != KEY_TYPE_SESSION) {
      sdls_ctx_log_event(ctx, SDLS_EID_MKID_STATE_ERR, kid, SDLS_ERR_KEY_TYPE, 1U);
      return SDLS_ERR_KEY_TYPE;
    }
    if (ctx->keys[kid].key_state != KEY_PREACTIVE) {
      sdls_ctx_log_event(ctx, SDLS_EID_KEY_TRANSITION_ERR, kid, SDLS_ERR_KEY_STATE, 0U);
      return SDLS_ERR_KEY_STATE;
    }
    kids[i] = kid;
  }

  /*@
    loop invariant 0 <= i <= k_cnt;
    loop invariant SdlsSasNonArsnUnchanged{Pre, Here}(ctx);
    loop invariant \forall integer q; 0 <= q < i ==>
      ctx->keys[kids[q]].key_state == KEY_ACTIVE;
    loop invariant \forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
      (ctx->keys[k].kid == \at(ctx->keys[k].kid, Pre) &&
       ctx->keys[k].key_type == \at(ctx->keys[k].key_type, Pre) &&
       ctx->keys[k].key_state <= KEY_EMPTY &&
       (ctx->keys[k].key_state == \at(ctx->keys[k].key_state, Pre) ||
        (\at(ctx->keys[k].key_type, Pre) == KEY_TYPE_SESSION &&
         \at(ctx->keys[k].key_state, Pre) == KEY_PREACTIVE &&
         ctx->keys[k].key_state == KEY_ACTIVE)));
    loop assigns i, ctx->keys[0 .. SDLS_MAX_KEYS - 1].key_state;
    loop variant k_cnt - i;
  */
  for (i = 0U; i < k_cnt; i++) {
    ctx->keys[kids[i]].key_state = KEY_ACTIVE;
  }

  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  return SDLS_OK;
}

int32_t sdls_ep_key_deactivate(sdls_ctx_t *ctx,
                               const uint8_t *data,
                               uint32_t data_len) {
  uint32_t k_cnt;
  uint16_t kids[SDLS_OTAR_MAX_KEYS];
  uint32_t i;
  uint32_t p;
  uint32_t s;

  if (data_len == 0U || (data_len % 2U) != 0U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  k_cnt = data_len / 2U;
  if (k_cnt < 1U || k_cnt > SDLS_OTAR_MAX_KEYS) {
    return SDLS_ERR_BAD_EP_PDU;
  }

  /*@
    loop invariant 0 <= i <= SDLS_OTAR_MAX_KEYS;
    loop assigns i, kids[0 .. SDLS_OTAR_MAX_KEYS - 1];
    loop variant SDLS_OTAR_MAX_KEYS - i;
  */
  for (i = 0U; i < SDLS_OTAR_MAX_KEYS; i++) {
    kids[i] = 0U;
  }

  /*@
    loop invariant 0 <= i <= k_cnt;
    loop invariant \forall integer q; 0 <= q < i ==>
      (kids[q] == (integer)data[2 * q] * 256 + (integer)data[2 * q + 1] &&
       kids[q] < SDLS_MAX_KEYS &&
       ctx->keys[kids[q]].key_type == KEY_TYPE_SESSION &&
       ctx->keys[kids[q]].key_state == KEY_ACTIVE &&
       !SdlsKeyInUse{Pre}(ctx, kids[q]));
    loop invariant \forall integer a, c; 0 <= a < c < i ==> kids[a] != kids[c];
    loop assigns i, p, s, kids[0 .. SDLS_OTAR_MAX_KEYS - 1];
    loop variant k_cnt - i;
  */
  for (i = 0U; i < k_cnt; i++) {
    uint16_t kid = ep_load_u16_be(data + 2U * i);
    if (kid >= SDLS_MAX_KEYS) {
      return SDLS_ERR_KEY_NOT_FOUND;
    }
    /*@
      loop invariant 0 <= p <= i;
      loop invariant \forall integer a; 0 <= a < p ==> kids[a] != kid;
      loop assigns p;
      loop variant i - p;
    */
    for (p = 0U; p < i; p++) {
      if (kids[p] == kid) {
        return SDLS_ERR_INVALID_ARG;
      }
    }
    if (ctx->keys[kid].key_type != KEY_TYPE_SESSION) {
      sdls_ctx_log_event(ctx, SDLS_EID_MKID_STATE_ERR, kid, SDLS_ERR_KEY_TYPE, 1U);
      return SDLS_ERR_KEY_TYPE;
    }
    if (ctx->keys[kid].key_state != KEY_ACTIVE) {
      sdls_ctx_log_event(ctx, SDLS_EID_KEY_TRANSITION_ERR, kid, SDLS_ERR_KEY_STATE, 0U);
      return SDLS_ERR_KEY_STATE;
    }
    /* Block deactivation while any KEYED or OPERATIONAL non-CLEAR SA references kid */
    /*@
      loop invariant 0 <= s <= SDLS_MAX_SAS;
      loop invariant \forall integer r; 0 <= r < s ==>
        !((ctx->sas[r].sa_state == SA_KEYED || ctx->sas[r].sa_state == SA_OPERATIONAL) &&
          ctx->sas[r].service_type != SDLS_SVC_CLEAR &&
          ctx->sas[r].ekid == kid);
      loop assigns s;
      loop variant SDLS_MAX_SAS - s;
    */
    for (s = 0U; s < SDLS_MAX_SAS; s++) {
      if (ctx->sas[s].sa_state == SA_OPERATIONAL || ctx->sas[s].sa_state == SA_KEYED) {
        if (ctx->sas[s].service_type != SDLS_SVC_CLEAR) {
          if (ctx->sas[s].ekid == kid) {
            sdls_ctx_log_event(ctx, SDLS_EID_KEY_TRANSITION_ERR, kid, SDLS_ERR_KEY_STATE, 0U);
            return SDLS_ERR_KEY_STATE;
          }
        }
      }
    }
    kids[i] = kid;
  }

  /*@
    loop invariant 0 <= i <= k_cnt;
    loop invariant SdlsSasNonArsnUnchanged{Pre, Here}(ctx);
    loop invariant \forall integer q; 0 <= q < i ==>
      ctx->keys[kids[q]].key_state == KEY_DEACTIVATED;
    loop invariant \forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
      (ctx->keys[k].kid == \at(ctx->keys[k].kid, Pre) &&
       ctx->keys[k].key_type == \at(ctx->keys[k].key_type, Pre) &&
       ctx->keys[k].key_state <= KEY_EMPTY &&
       (SdlsKeyInUse{Pre}(ctx, k) ==>
         ctx->keys[k].key_state == \at(ctx->keys[k].key_state, Pre)));
    loop assigns i, ctx->keys[0 .. SDLS_MAX_KEYS - 1].key_state;
    loop variant k_cnt - i;
  */
  for (i = 0U; i < k_cnt; i++) {
    ctx->keys[kids[i]].key_state = KEY_DEACTIVATED;
  }

  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  return SDLS_OK;
}

/*@
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \valid_read(challenge + (0 .. SDLS_KEYV_CHALLENGE_BYTES - 1));
  requires \valid(reply_slot + (0 .. SDLS_KEYV_REPLY_BLK_BYTES - 1));
  requires \separated(reply_slot + (0 .. SDLS_KEYV_REPLY_BLK_BYTES - 1),
                      key + (0 .. AES256_KEY_BYTES - 1),
                      challenge + (0 .. SDLS_KEYV_CHALLENGE_BYTES - 1));
  terminates \true;
  exits \false;
  assigns reply_slot[0 .. SDLS_KEYV_REPLY_BLK_BYTES - 1];
*/
static void ep_key_verify_one_raw(const uint8_t key[AES256_KEY_BYTES],
                                  uint32_t ctr,
                                  uint16_t kid,
                                  const uint8_t challenge[SDLS_KEYV_CHALLENGE_BYTES],
                                  uint8_t reply_slot[SDLS_KEYV_REPLY_BLK_BYTES]) {
  uint8_t iv[SDLS_GCM_IV_BYTES];
  uint8_t ct[SDLS_KEYV_CHALLENGE_BYTES];
  uint8_t tag[SDLS_GCM_TAG_BYTES];
  uint32_t b;

  iv[0] = SDLS_KEYV_IV_PREFIX_B0;
  iv[1] = SDLS_KEYV_IV_PREFIX_B1;
  iv[2] = SDLS_KEYV_IV_PREFIX_B2;
  iv[3] = SDLS_KEYV_IV_PREFIX_B3;
  iv[4] = SDLS_KEYV_IV_PREFIX_B4;
  iv[5] = SDLS_KEYV_IV_PREFIX_B5;
  iv[6] = SDLS_KEYV_IV_PREFIX_B6;
  iv[7] = SDLS_KEYV_IV_PREFIX_B7;
  ep_store_u32_be(iv + 8U, ctr);

  /*@
    loop invariant 0 <= b <= SDLS_KEYV_CHALLENGE_BYTES;
    loop assigns b, ct[0 .. SDLS_KEYV_CHALLENGE_BYTES - 1];
    loop variant SDLS_KEYV_CHALLENGE_BYTES - b;
  */
  for (b = 0U; b < SDLS_KEYV_CHALLENGE_BYTES; b++) {
    ct[b] = 0U;
  }
  /*@
    loop invariant 0 <= b <= SDLS_GCM_TAG_BYTES;
    loop assigns b, tag[0 .. SDLS_GCM_TAG_BYTES - 1];
    loop variant SDLS_GCM_TAG_BYTES - b;
  */
  for (b = 0U; b < SDLS_GCM_TAG_BYTES; b++) {
    tag[b] = 0U;
  }

  (void)ep_gcm_seal_empty_aad(key,
                              iv,
                              challenge,
                              SDLS_KEYV_CHALLENGE_BYTES,
                              ct,
                              tag);

  ep_store_u16_be(reply_slot, kid);
  /*@
    loop invariant 0 <= b <= SDLS_GCM_IV_BYTES;
    loop assigns b, reply_slot[2 .. 13];
    loop variant SDLS_GCM_IV_BYTES - b;
  */
  for (b = 0U; b < SDLS_GCM_IV_BYTES; b++) {
    reply_slot[2U + b] = iv[b];
  }
  /*@
    loop invariant 0 <= b <= SDLS_KEYV_CHALLENGE_BYTES;
    loop assigns b, reply_slot[14 .. 29];
    loop variant SDLS_KEYV_CHALLENGE_BYTES - b;
  */
  for (b = 0U; b < SDLS_KEYV_CHALLENGE_BYTES; b++) {
    reply_slot[14U + b] = ct[b];
  }
  /*@
    loop invariant 0 <= b <= SDLS_GCM_TAG_BYTES;
    loop assigns b, reply_slot[30 .. 45];
    loop variant SDLS_GCM_TAG_BYTES - b;
  */
  for (b = 0U; b < SDLS_GCM_TAG_BYTES; b++) {
    reply_slot[30U + b] = tag[b];
  }

  aes256_secure_zero(iv, SDLS_GCM_IV_BYTES);
  aes256_secure_zero(ct, SDLS_KEYV_CHALLENGE_BYTES);
  aes256_secure_zero(tag, SDLS_GCM_TAG_BYTES);
}

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires kid < SDLS_MAX_KEYS;
  requires ctx->verify_ctr < 0xFFFFFFFFU;
  requires \valid_read(challenge + (0 .. SDLS_KEYV_CHALLENGE_BYTES - 1));
  requires \valid(reply_slot + (0 .. SDLS_KEYV_REPLY_BLK_BYTES - 1));
  requires \separated(ctx,
                      challenge + (0 .. SDLS_KEYV_CHALLENGE_BYTES - 1),
                      reply_slot + (0 .. SDLS_KEYV_REPLY_BLK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns ctx->verify_ctr, reply_slot[0 .. SDLS_KEYV_REPLY_BLK_BYTES - 1];
  ensures SdlsCtxValid(ctx);
  ensures SdlsSasNonArsnUnchanged{Pre, Here}(ctx);
  ensures SdlsKeyMetaUnchanged{Pre, Here}(ctx);
  ensures ctx->verify_ctr == \old(ctx->verify_ctr) + 1;
*/
static void ep_key_verify_one(sdls_ctx_t *ctx,
                              uint16_t kid,
                              const uint8_t challenge[SDLS_KEYV_CHALLENGE_BYTES],
                              uint8_t reply_slot[SDLS_KEYV_REPLY_BLK_BYTES]) {
  uint32_t ctr = ctx->verify_ctr + 1U;
  ctx->verify_ctr = ctr;
  ep_key_verify_one_raw(ctx->keys[kid].key, ctr, kid, challenge, reply_slot);
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid(out + (0 .. SDLS_EP_HDR_BYTES - 1));
  requires \separated(ctx, out + (0 .. SDLS_EP_HDR_BYTES - 1));
  requires sg <= 3 && pid <= 0x0F;
  requires body_len <= SDLS_EP_MAX_PDU_BYTES - SDLS_EP_HDR_BYTES;
  terminates \true;
  exits \false;
  assigns out[0 .. SDLS_EP_HDR_BYTES - 1];
  ensures SdlsCtxValid(ctx);
  ensures SdlsSasNonArsnUnchanged{Pre, Here}(ctx);
  ensures SdlsKeyMetaUnchanged{Pre, Here}(ctx);
  ensures ctx->verify_ctr == \old(ctx->verify_ctr);
*/
static void ep_write_reply_hdr_ctx(const sdls_ctx_t *ctx,
                                   uint8_t out[SDLS_EP_HDR_BYTES],
                                   uint8_t sg,
                                   uint8_t pid,
                                   uint32_t body_len) {
  (void)ctx;
  ep_write_reply_hdr(out, sg, pid, body_len);
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid(len_out);
  requires \separated(ctx, len_out);
  terminates \true;
  exits \false;
  assigns *len_out;
  ensures SdlsCtxValid(ctx);
  ensures *len_out == val;
  ensures ctx->verify_ctr == \old(ctx->verify_ctr);
  ensures ctx->log_count == \old(ctx->log_count);
  ensures ctx->total_events == \old(ctx->total_events);
*/
static void ep_set_reply_len_ctx(const sdls_ctx_t *ctx,
                                 uint32_t *len_out,
                                 uint32_t val) {
  (void)ctx;
  *len_out = val;
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

int32_t sdls_ep_key_verify(sdls_ctx_t *ctx,
                           const uint8_t *data,
                           uint32_t data_len,
                           uint8_t *reply_out,
                           uint32_t *reply_len_out) {
  const uint32_t blk_sz = 2U + SDLS_KEYV_CHALLENGE_BYTES;
  uint16_t kids[SDLS_KEYV_MAX_KEYS];
  uint32_t k_cnt;
  uint32_t body_len;
  uint32_t idx;

  *reply_len_out = 0U;

  if (data_len == 0U || (data_len % blk_sz) != 0U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  k_cnt = data_len / blk_sz;
  if (k_cnt < 1U || k_cnt > SDLS_KEYV_MAX_KEYS) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  //@ assert data_len == k_cnt * blk_sz;

  /* Validate all requested keys (strictly KEY_PREACTIVE) before allocating nonces */
  /*@
    loop invariant 0 <= idx <= k_cnt;
    loop invariant \forall integer q; 0 <= q < idx ==>
      (kids[q] == (integer)data[q * blk_sz] * 256 + (integer)data[q * blk_sz + 1] &&
       kids[q] < SDLS_MAX_KEYS &&
       ctx->keys[kids[q]].key_state == KEY_PREACTIVE);
    loop assigns idx, kids[0 .. SDLS_KEYV_MAX_KEYS - 1];
    loop variant k_cnt - idx;
  */
  for (idx = 0U; idx < k_cnt; idx++) {
    uint32_t off = idx * blk_sz;
    uint16_t kid = ep_load_u16_be(data + off);
    if (kid >= SDLS_MAX_KEYS) {
      return SDLS_ERR_KEY_NOT_FOUND;
    }
    if (ctx->keys[kid].key_state != KEY_PREACTIVE) {
      return SDLS_ERR_KEY_STATE;
    }
    kids[idx] = kid;
  }

  /* Atomic counter exhaustion pre-check before sealing any challenge */
  if ((0xFFFFFFFFU - ctx->verify_ctr) < k_cnt) {
    return SDLS_ERR_KEYV_EXHAUSTED;
  }

  body_len = k_cnt * SDLS_KEYV_REPLY_BLK_BYTES;
  ep_write_reply_hdr_ctx(ctx, reply_out, SG_KEY_MGMT, PID_KEY_VERIFICATION, body_len);

  /*@
    loop invariant 0 <= idx <= k_cnt;
    loop invariant ctx->verify_ctr == \at(ctx->verify_ctr, Pre) + idx;
    loop invariant SdlsCtxValid(ctx);
    loop invariant SdlsSasNonArsnUnchanged{Pre, Here}(ctx);
    loop invariant SdlsKeyMetaUnchanged{Pre, Here}(ctx);
    loop invariant \forall integer q; 0 <= q < k_cnt ==> kids[q] < SDLS_MAX_KEYS;
    loop assigns idx, ctx->verify_ctr,
                 reply_out[SDLS_EP_HDR_BYTES .. SDLS_EP_MAX_PDU_BYTES - 1];
    loop variant k_cnt - idx;
  */
  for (idx = 0U; idx < k_cnt; idx++) {
    uint32_t in_off = idx * blk_sz;
    uint32_t out_off = SDLS_EP_HDR_BYTES + idx * SDLS_KEYV_REPLY_BLK_BYTES;
    uint16_t kid = kids[idx];
    ep_key_verify_one(ctx, kid, data + in_off + 2U, reply_out + out_off);
  }

  ep_set_reply_len_ctx(ctx, reply_len_out, SDLS_EP_HDR_BYTES + body_len);
  return SDLS_OK;
}

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires kid < SDLS_MAX_KEYS;
  requires ctx->keys[kid].key_type == KEY_TYPE_SESSION;
  requires !SdlsKeyInUse{Pre}(ctx, kid);
  terminates \true;
  exits \false;
  assigns ctx->keys[kid].key_state, ctx->keys[kid].key[0 .. AES256_KEY_BYTES - 1];
  ensures SdlsCtxValid(ctx);
  ensures SdlsSasNonArsnUnchanged{Pre, Here}(ctx);
  ensures ctx->keys[kid].key_state == KEY_DESTROYED;
  ensures \forall integer b; 0 <= b < AES256_KEY_BYTES ==> ctx->keys[kid].key[b] == 0;
  ensures \forall integer k; 0 <= k < SDLS_MAX_KEYS && k != kid ==>
    (ctx->keys[k].kid == \old(ctx->keys[k].kid) &&
     ctx->keys[k].key_type == \old(ctx->keys[k].key_type) &&
     ctx->keys[k].key_state == \old(ctx->keys[k].key_state) &&
     (\forall integer b; 0 <= b < AES256_KEY_BYTES ==>
       ctx->keys[k].key[b] == \old(ctx->keys[k].key[b])));
*/
static void ep_destroy_one_key(sdls_ctx_t *ctx, uint16_t kid) {
  ctx->keys[kid].key_state = KEY_DESTROYED;
  aes256_secure_zero(ctx->keys[kid].key, AES256_KEY_BYTES);
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

int32_t sdls_ep_key_destroy(sdls_ctx_t *ctx,
                            const uint8_t *data,
                            uint32_t data_len) {
  uint32_t k_cnt;
  uint16_t kids[SDLS_OTAR_MAX_KEYS];
  uint32_t i;
  uint32_t p;
  uint32_t d_s;

  if (data_len == 0U || (data_len % 2U) != 0U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  k_cnt = data_len / 2U;
  if (k_cnt < 1U || k_cnt > SDLS_OTAR_MAX_KEYS) {
    return SDLS_ERR_BAD_EP_PDU;
  }

  /*@
    loop invariant 0 <= i <= SDLS_OTAR_MAX_KEYS;
    loop assigns i, kids[0 .. SDLS_OTAR_MAX_KEYS - 1];
    loop variant SDLS_OTAR_MAX_KEYS - i;
  */
  for (i = 0U; i < SDLS_OTAR_MAX_KEYS; i++) {
    kids[i] = 0U;
  }

  /*@
    loop invariant 0 <= i <= k_cnt;
    loop invariant \forall integer q; 0 <= q < i ==>
      (kids[q] == (integer)data[2 * q] * 256 + (integer)data[2 * q + 1] &&
       kids[q] < SDLS_MAX_KEYS &&
       ctx->keys[kids[q]].key_type == KEY_TYPE_SESSION &&
       (ctx->keys[kids[q]].key_state == KEY_PREACTIVE ||
        ctx->keys[kids[q]].key_state == KEY_DEACTIVATED) &&
       !SdlsKeyInUse{Pre}(ctx, kids[q]));
    loop invariant \forall integer a, c; 0 <= a < c < i ==> kids[a] != kids[c];
    loop assigns i, p, d_s, kids[0 .. SDLS_OTAR_MAX_KEYS - 1];
    loop variant k_cnt - i;
  */
  for (i = 0U; i < k_cnt; i++) {
    uint16_t kid = ep_load_u16_be(data + 2U * i);
    if (kid >= SDLS_MAX_KEYS) {
      return SDLS_ERR_KEY_NOT_FOUND;
    }
    /*@
      loop invariant 0 <= p <= i;
      loop invariant \forall integer a; 0 <= a < p ==> kids[a] != kid;
      loop assigns p;
      loop variant i - p;
    */
    for (p = 0U; p < i; p++) {
      if (kids[p] == kid) {
        return SDLS_ERR_INVALID_ARG;
      }
    }
    if (ctx->keys[kid].key_type != KEY_TYPE_SESSION) {
      sdls_ctx_log_event(ctx, SDLS_EID_MKID_STATE_ERR, kid, SDLS_ERR_KEY_TYPE, 1U);
      return SDLS_ERR_KEY_TYPE;
    }
    if (ctx->keys[kid].key_state != KEY_PREACTIVE) {
      if (ctx->keys[kid].key_state != KEY_DEACTIVATED) {
        sdls_ctx_log_event(ctx, SDLS_EID_KEY_TRANSITION_ERR, kid, SDLS_ERR_KEY_STATE, 0U);
        return SDLS_ERR_KEY_STATE;
      }
    }
    /* Block destruction while any KEYED or OPERATIONAL non-CLEAR SA references kid */
    /*@
      loop invariant 0 <= d_s <= SDLS_MAX_SAS;
      loop invariant \forall integer r; 0 <= r < d_s ==>
        !((ctx->sas[r].sa_state == SA_KEYED || ctx->sas[r].sa_state == SA_OPERATIONAL) &&
          ctx->sas[r].service_type != SDLS_SVC_CLEAR &&
          ctx->sas[r].ekid == kid);
      loop assigns d_s;
      loop variant SDLS_MAX_SAS - d_s;
    */
    for (d_s = 0U; d_s < SDLS_MAX_SAS; d_s++) {
      uint8_t st = ctx->sas[d_s].sa_state;
      if (st == SA_KEYED || st == SA_OPERATIONAL) {
        if (ctx->sas[d_s].service_type != SDLS_SVC_CLEAR) {
          if (ctx->sas[d_s].ekid == kid) {
            sdls_ctx_log_event(ctx, SDLS_EID_KEY_TRANSITION_ERR, kid, SDLS_ERR_KEY_STATE, 0U);
            return SDLS_ERR_KEY_STATE;
          }
        }
      }
    }
    kids[i] = kid;
  }

  /*@
    loop invariant 0 <= i <= k_cnt;
    loop invariant SdlsCtxValid(ctx);
    loop invariant SdlsSasNonArsnUnchanged{Pre, Here}(ctx);
    loop invariant \forall integer q; 0 <= q < i ==>
      (ctx->keys[kids[q]].key_state == KEY_DESTROYED &&
       (\forall integer kb; 0 <= kb < AES256_KEY_BYTES ==> ctx->keys[kids[q]].key[kb] == 0));
    loop invariant \forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
      (ctx->keys[k].kid == \at(ctx->keys[k].kid, Pre) &&
       ctx->keys[k].key_type == \at(ctx->keys[k].key_type, Pre) &&
       ctx->keys[k].key_state <= KEY_EMPTY &&
       (SdlsKeyInUse{Pre}(ctx, k) ==>
         ctx->keys[k].key_state == \at(ctx->keys[k].key_state, Pre)) &&
       (ctx->keys[k].key_state == \at(ctx->keys[k].key_state, Pre) ||
        (ctx->keys[k].key_state == KEY_DESTROYED &&
         (\forall integer b; 0 <= b < AES256_KEY_BYTES ==> ctx->keys[k].key[b] == 0))));
    loop assigns i, ctx->keys[0 .. SDLS_MAX_KEYS - 1].key_state, ctx->keys[0 .. SDLS_MAX_KEYS - 1].key[0 .. AES256_KEY_BYTES - 1];
    loop variant k_cnt - i;
  */
  for (i = 0U; i < k_cnt; i++) {
    uint16_t kid = kids[i];
    ep_destroy_one_key(ctx, kid);
  }

  return SDLS_OK;
}

int32_t sdls_ep_key_inventory(const sdls_ctx_t *ctx,
                              const uint8_t *data,
                              uint32_t data_len,
                              uint8_t *reply_out,
                              uint32_t *reply_len_out) {
  uint16_t k_first;
  uint16_t k_last;
  uint32_t cnt;
  uint32_t body_len;
  uint32_t i;

  *reply_len_out = 0U;

  if (data_len != 4U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  k_first = ep_load_u16_be(data);
  k_last = ep_load_u16_be(data + 2U);
  if (k_first > k_last || k_last >= SDLS_MAX_KEYS) {
    return SDLS_ERR_KEY_NOT_FOUND;
  }

  cnt = (uint32_t)(k_last - k_first) + 1U;
  body_len = 2U + 3U * cnt;
  ep_write_reply_hdr(reply_out, SG_KEY_MGMT, PID_KEY_INVENTORY, body_len);
  ep_store_u16_be(reply_out + SDLS_EP_HDR_BYTES, (uint16_t)cnt);

  /*@
    loop invariant 0 <= i <= cnt;
    loop assigns i, reply_out[SDLS_EP_HDR_BYTES + 2 .. SDLS_EP_MAX_PDU_BYTES - 1];
    loop variant cnt - i;
  */
  for (i = 0U; i < cnt; i++) {
    uint16_t kid = (uint16_t)((uint32_t)k_first + i);
    uint32_t off = SDLS_EP_HDR_BYTES + 2U + 3U * i;
    ep_store_u16_be(reply_out + off, kid);
    reply_out[off + 2U] = ctx->keys[kid].key_state;
  }

  *reply_len_out = SDLS_EP_HDR_BYTES + body_len;
  return SDLS_OK;
}

/* ============================================================================
 * Security Association Management Procedures (SG_SA_MGMT = 0x01)
 * ============================================================================ */

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  requires ctx->sas[spi].sa_state != SA_OPERATIONAL;
  requires tfvn == 0 && scid <= 0x3FF;
  requires (dir == SDLS_DIR_TC && vcid <= 63) || (dir == SDLS_DIR_TM && vcid <= 7);
  terminates \true;
  exits \false;
  assigns ctx->sas[spi].gvcid;
  ensures SdlsCtxValid(ctx);
  ensures ctx->sas[spi].sa_state == \old(ctx->sas[spi].sa_state);
*/
static void ep_sa_set_gvcid_inactive(sdls_ctx_t *ctx,
                                     uint16_t spi,
                                     uint8_t dir,
                                     uint8_t tfvn,
                                     uint16_t scid,
                                     uint8_t vcid) {
  ctx->sas[spi].gvcid.dir = dir;
  ctx->sas[spi].gvcid.tfvn = tfvn;
  ctx->sas[spi].gvcid.scid = scid;
  ctx->sas[spi].gvcid.vcid = vcid;
  /*@ assert SdlsSaSlotValid(ctx, spi); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS && ctx->sas[k].sa_state == SA_OPERATIONAL ==>
        (k != (integer)spi &&
         ctx->sas[k].gvcid.dir == \at(ctx->sas[k].gvcid.dir, Pre) &&
         ctx->sas[k].gvcid.tfvn == \at(ctx->sas[k].gvcid.tfvn, Pre) &&
         ctx->sas[k].gvcid.scid == \at(ctx->sas[k].gvcid.scid, Pre) &&
         ctx->sas[k].gvcid.vcid == \at(ctx->sas[k].gvcid.vcid, Pre)); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires \valid(sa);
  terminates \true;
  exits \false;
  assigns sa->sa_state, sa->service_type, sa->lpid, sa->ekid, sa->arsn, sa->arsnw;
  ensures sa->sa_state == SA_UNKEYED;
  ensures sa->service_type == svc;
  ensures sa->lpid == tag_byte;
  ensures sa->ekid == 0;
  ensures sa->arsn == 0;
  ensures sa->arsnw == arsnw;
*/
static void ep_sa_write_unkeyed_raw(sdls_sa_t *sa,
                                    uint8_t svc,
                                    uint8_t tag_byte,
                                    uint16_t arsnw) {
  sa->sa_state = SA_UNKEYED;
  sa->service_type = svc;
  sa->lpid = tag_byte;
  sa->ekid = 0U;
  sa->arsn = 0U;
  sa->arsnw = arsnw;
}

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  requires ctx->sas[spi].sa_state == SA_NONE;
  requires svc <= SDLS_SVC_AEAD;
  requires arsnw <= SDLS_ARSNW_MAX;
  terminates \true;
  exits \false;
  assigns ctx->sas[spi].sa_state,
          ctx->sas[spi].service_type,
          ctx->sas[spi].lpid,
          ctx->sas[spi].ekid,
          ctx->sas[spi].arsn,
          ctx->sas[spi].arsnw;
  ensures SdlsCtxValid(ctx);
  ensures ctx->sas[spi].sa_state == SA_UNKEYED;
  ensures ctx->sas[spi].lpid == tag_byte;
  ensures ctx->sas[spi].ekid == 0;
  ensures ctx->sas[spi].arsn == 0;
*/
static void ep_sa_set_meta_unkeyed(sdls_ctx_t *ctx,
                                   uint16_t spi,
                                   uint8_t svc,
                                   uint8_t tag_byte,
                                   uint16_t arsnw) {
  ep_sa_write_unkeyed_raw(&ctx->sas[spi], svc, tag_byte, arsnw);
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS && k != (integer)spi ==>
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
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsSaSlotValid(ctx, spi); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS && k != (integer)spi ==>
        (\let e = ctx->sas[k].ekid;
         0 <= e < SDLS_MAX_KEYS &&
         e == \at(ctx->sas[k].ekid, Pre) &&
         ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
         ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  requires ctx->sas[spi].sa_state == SA_NONE;
  requires svc <= SDLS_SVC_AEAD;
  requires tfvn == 0 && scid <= 0x3FF && arsnw <= SDLS_ARSNW_MAX;
  requires (dir == SDLS_DIR_TC && vcid <= 63) || (dir == SDLS_DIR_TM && vcid <= 7);
  terminates \true;
  exits \false;
  assigns ctx->sas[spi].sa_state,
          ctx->sas[spi].service_type,
          ctx->sas[spi].lpid,
          ctx->sas[spi].ekid,
          ctx->sas[spi].gvcid,
          ctx->sas[spi].arsn,
          ctx->sas[spi].arsnw;
  ensures SdlsCtxValid(ctx);
  ensures ctx->sas[spi].sa_state == SA_UNKEYED;
  ensures ctx->sas[spi].lpid == tag_byte;
  ensures ctx->sas[spi].ekid == 0;
  ensures ctx->sas[spi].arsn == 0;
*/
static void ep_sa_commit_create(sdls_ctx_t *ctx,
                                uint16_t spi,
                                uint8_t svc,
                                uint8_t tag_byte,
                                uint8_t dir,
                                uint8_t tfvn,
                                uint16_t scid,
                                uint8_t vcid,
                                uint16_t arsnw) {
  ep_sa_set_gvcid_inactive(ctx, spi, dir, tfvn, scid, vcid);
  ep_sa_set_meta_unkeyed(ctx, spi, svc, tag_byte, arsnw);
}

/*@
  requires \valid(dst + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \valid_read(src + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \separated(dst + (0 .. SDLS_IV_PREFIX_BYTES - 1), src + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  terminates \true;
  exits \false;
  assigns dst[0 .. SDLS_IV_PREFIX_BYTES - 1];
  ensures \forall integer b; 0 <= b < SDLS_IV_PREFIX_BYTES ==> dst[b] == \old(src[b]);
  ensures SdlsIvPrefixU64{Here}(dst) == SdlsIvPrefixU64{Pre}(src);
*/
static void ep_copy_iv8_raw(uint8_t dst[SDLS_IV_PREFIX_BYTES],
                            const uint8_t src[SDLS_IV_PREFIX_BYTES]) {
  dst[0] = src[0];
  dst[1] = src[1];
  dst[2] = src[2];
  dst[3] = src[3];
  dst[4] = src[4];
  dst[5] = src[5];
  dst[6] = src[6];
  dst[7] = src[7];
}

/*@
  requires \valid(dst + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  terminates \true;
  exits \false;
  assigns dst[0 .. SDLS_IV_PREFIX_BYTES - 1];
  ensures \forall integer b; 0 <= b < SDLS_IV_PREFIX_BYTES ==> dst[b] == 0;
*/
static void ep_zero_iv8_raw(uint8_t dst[SDLS_IV_PREFIX_BYTES]) {
  dst[0] = 0U;
  dst[1] = 0U;
  dst[2] = 0U;
  dst[3] = 0U;
  dst[4] = 0U;
  dst[5] = 0U;
  dst[6] = 0U;
  dst[7] = 0U;
}

/*@
  requires \valid(sa);
  terminates \true;
  exits \false;
  assigns sa->ekid, sa->iv_prefix[0 .. SDLS_IV_PREFIX_BYTES - 1],
          sa->arsn, sa->sa_state, sa->lpid;
  ensures sa->sa_state == SA_KEYED;
  ensures sa->ekid == 0;
  ensures sa->arsn == init_arsn;
  ensures sa->lpid == tag_byte;
  ensures \forall integer b; 0 <= b < SDLS_IV_PREFIX_BYTES ==> sa->iv_prefix[b] == 0;
*/
static void ep_sa_write_rekey_clear_raw(sdls_sa_t *sa,
                                        uint32_t init_arsn,
                                        uint8_t tag_byte) {
  ep_zero_iv8_raw(sa->iv_prefix);
  sa->ekid = 0U;
  sa->arsn = init_arsn;
  sa->sa_state = SA_KEYED;
  sa->lpid = tag_byte;
}

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  requires ctx->sas[spi].sa_state == SA_UNKEYED;
  requires ctx->sas[spi].service_type == SDLS_SVC_CLEAR;
  terminates \true;
  exits \false;
  assigns ctx->sas[spi].ekid,
          ctx->sas[spi].iv_prefix[0 .. SDLS_IV_PREFIX_BYTES - 1],
          ctx->sas[spi].arsn,
          ctx->sas[spi].sa_state,
          ctx->sas[spi].lpid;
  ensures SdlsCtxValid(ctx);
  ensures ctx->sas[spi].sa_state == SA_KEYED;
  ensures ctx->sas[spi].ekid == 0;
  ensures ctx->sas[spi].arsn == init_arsn;
  ensures ctx->sas[spi].lpid == tag_byte;
  ensures \forall integer b; 0 <= b < SDLS_IV_PREFIX_BYTES ==> ctx->sas[spi].iv_prefix[b] == 0;
*/
static void ep_sa_commit_rekey_clear(sdls_ctx_t *ctx,
                                     uint16_t spi,
                                     uint32_t init_arsn,
                                     uint8_t tag_byte) {
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  ep_sa_write_rekey_clear_raw(&ctx->sas[spi], init_arsn, tag_byte);
  /*@ assert ctx->sas[spi].spi == spi &&
             ctx->sas[spi].service_type == \at(ctx->sas[spi].service_type, Pre) &&
             ctx->sas[spi].arsnw == \at(ctx->sas[spi].arsnw, Pre) &&
             ctx->sas[spi].gvcid.dir == \at(ctx->sas[spi].gvcid.dir, Pre) &&
             ctx->sas[spi].gvcid.tfvn == \at(ctx->sas[spi].gvcid.tfvn, Pre) &&
             ctx->sas[spi].gvcid.scid == \at(ctx->sas[spi].gvcid.scid, Pre) &&
             ctx->sas[spi].gvcid.vcid == \at(ctx->sas[spi].gvcid.vcid, Pre); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS && k != (integer)spi ==>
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
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsSaSlotValid{Pre}(ctx, spi); */
  /*@ assert SdlsSaSlotValid(ctx, spi); */
  /*@ ghost
    uint32_t gk;
    /@
      loop invariant 0 <= gk <= SDLS_MAX_SAS;
      loop invariant \forall integer q; 0 <= q < gk ==> SdlsSaSlotValid(ctx, q);
      loop invariant \forall integer q; 0 <= q < gk && q != (integer)spi ==>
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
         k != (integer)spi ==>
           (\let e = ctx->sas[k].ekid;
            0 <= e < SDLS_MAX_KEYS &&
            e == \at(ctx->sas[k].ekid, Pre) &&
            ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
            ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); @/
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
  requires \valid(sa);
  requires \valid_read(iv_src + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \separated(sa, iv_src + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  terminates \true;
  exits \false;
  assigns sa->ekid, sa->iv_prefix[0 .. SDLS_IV_PREFIX_BYTES - 1],
          sa->arsn, sa->sa_state, sa->lpid;
  ensures sa->sa_state == SA_KEYED;
  ensures sa->ekid == ekid;
  ensures sa->arsn == init_arsn;
  ensures sa->lpid == tag_byte;
  ensures \forall integer b; 0 <= b < SDLS_IV_PREFIX_BYTES ==> sa->iv_prefix[b] == \old(iv_src[b]);
  ensures SdlsIvPrefixU64{Here}(&sa->iv_prefix[0]) == SdlsIvPrefixU64{Pre}(iv_src);
*/
static void ep_sa_write_rekey_crypto_raw(sdls_sa_t *sa,
                                         uint16_t ekid,
                                         const uint8_t *iv_src,
                                         uint32_t init_arsn,
                                         uint8_t tag_byte) {
  ep_copy_iv8_raw(sa->iv_prefix, iv_src);
  sa->ekid = ekid;
  sa->arsn = init_arsn;
  sa->sa_state = SA_KEYED;
  sa->lpid = tag_byte;
}

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  requires ctx->sas[spi].sa_state == SA_UNKEYED;
  requires ctx->sas[spi].service_type != SDLS_SVC_CLEAR;
  requires ekid < SDLS_MAX_KEYS;
  requires ctx->keys[ekid].key_type == KEY_TYPE_SESSION;
  requires ctx->keys[ekid].key_state == KEY_PREACTIVE || ctx->keys[ekid].key_state == KEY_ACTIVE;
  requires \valid_read(iv_src + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \separated(ctx, iv_src + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires !SdlsIvPrefixIsKeyv{Pre}(iv_src);
  requires \forall integer k; 0 <= k < SDLS_MAX_SAS && k != (integer)spi &&
             (ctx->sas[k].sa_state == SA_KEYED || ctx->sas[k].sa_state == SA_OPERATIONAL) &&
             ctx->sas[k].service_type != SDLS_SVC_CLEAR &&
             ctx->sas[k].ekid == ekid ==>
               !SdlsSaIvPrefixEqBuf{Pre}(ctx, k, iv_src);
  terminates \true;
  exits \false;
  assigns ctx->sas[spi].ekid,
          ctx->sas[spi].iv_prefix[0 .. SDLS_IV_PREFIX_BYTES - 1],
          ctx->sas[spi].arsn,
          ctx->sas[spi].sa_state,
          ctx->sas[spi].lpid;
  ensures SdlsCtxValid(ctx);
  ensures ctx->sas[spi].sa_state == SA_KEYED;
  ensures ctx->sas[spi].ekid == ekid;
  ensures ctx->sas[spi].arsn == init_arsn;
  ensures ctx->sas[spi].lpid == tag_byte;
  ensures !SdlsSaIvPrefixIsKeyv{Here}(ctx, spi);
*/
static void ep_sa_commit_rekey_crypto(sdls_ctx_t *ctx,
                                      uint16_t spi,
                                      uint16_t ekid,
                                      const uint8_t *iv_src,
                                      uint32_t init_arsn,
                                      uint8_t tag_byte) {
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsSaSlotValid(ctx, spi); */
  ep_sa_write_rekey_crypto_raw(&ctx->sas[spi], ekid, iv_src, init_arsn, tag_byte);
  /*@ assert SdlsSaIvPrefixU64{Here}(ctx, spi) == SdlsIvPrefixU64{Pre}(iv_src); */
  /*@ assert ctx->sas[spi].spi == spi &&
             ctx->sas[spi].service_type == \at(ctx->sas[spi].service_type, Pre) &&
             ctx->sas[spi].arsnw == \at(ctx->sas[spi].arsnw, Pre) &&
             ctx->sas[spi].gvcid.dir == \at(ctx->sas[spi].gvcid.dir, Pre) &&
             ctx->sas[spi].gvcid.tfvn == \at(ctx->sas[spi].gvcid.tfvn, Pre) &&
             ctx->sas[spi].gvcid.scid == \at(ctx->sas[spi].gvcid.scid, Pre) &&
             ctx->sas[spi].gvcid.vcid == \at(ctx->sas[spi].gvcid.vcid, Pre); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS && k != (integer)spi ==>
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
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsSaSlotValid{Pre}(ctx, spi); */
  /*@ assert SdlsSaSlotValid(ctx, spi); */
  /*@ ghost
    uint32_t gk;
    /@
      loop invariant 0 <= gk <= SDLS_MAX_SAS;
      loop invariant \forall integer q; 0 <= q < gk ==> SdlsSaSlotValid(ctx, q);
      loop invariant \forall integer q; 0 <= q < gk && q != (integer)spi ==>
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
      /@ assert \let k = gk; k == (integer)spi ==> SdlsSaSlotValid(ctx, k); @/
      /@ assert \let k = gk; k != (integer)spi ==> SdlsSaSlotValid(ctx, k); @/
      /@ assert \let k = gk; SdlsSaSlotValid(ctx, k); @/
      /@ assert \let k = gk;
         k != (integer)spi ==>
           (\let e = ctx->sas[k].ekid;
            0 <= e < SDLS_MAX_KEYS &&
            e == \at(ctx->sas[k].ekid, Pre) &&
            ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
            ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); @/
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
  requires \valid(sa);
  terminates \true;
  exits \false;
  assigns sa->gvcid, sa->sa_state, sa->lpid;
  ensures sa->gvcid.dir == dir && sa->gvcid.tfvn == tfvn &&
          sa->gvcid.scid == scid && sa->gvcid.vcid == vcid;
  ensures sa->sa_state == SA_OPERATIONAL;
  ensures sa->lpid == tag_byte;
*/
static void ep_sa_write_start_raw(sdls_sa_t *sa,
                                  uint8_t dir,
                                  uint8_t tfvn,
                                  uint16_t scid,
                                  uint8_t vcid,
                                  uint8_t tag_byte) {
  sa->gvcid.dir = dir;
  sa->gvcid.tfvn = tfvn;
  sa->gvcid.scid = scid;
  sa->gvcid.vcid = vcid;
  sa->sa_state = SA_OPERATIONAL;
  sa->lpid = tag_byte;
}

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  requires ctx->sas[spi].sa_state == SA_KEYED;
  requires tfvn == 0 && scid <= 0x3FF;
  requires (dir == SDLS_DIR_TC && vcid <= 63) || (dir == SDLS_DIR_TM && vcid <= 7);
  requires dir == ctx->sas[spi].gvcid.dir;
  requires ctx->sas[spi].service_type != SDLS_SVC_CLEAR ==>
    (ctx->keys[ctx->sas[spi].ekid].key_type == KEY_TYPE_SESSION &&
     ctx->keys[ctx->sas[spi].ekid].key_state == KEY_ACTIVE);
  requires \forall integer k; 0 <= k < SDLS_MAX_SAS && k != (integer)spi &&
             ctx->sas[k].sa_state == SA_OPERATIONAL ==>
               !(ctx->sas[k].gvcid.dir == dir &&
                 ctx->sas[k].gvcid.tfvn == tfvn &&
                 ctx->sas[k].gvcid.scid == scid &&
                 ctx->sas[k].gvcid.vcid == vcid);
  terminates \true;
  exits \false;
  assigns ctx->sas[spi].gvcid,
          ctx->sas[spi].sa_state,
          ctx->sas[spi].lpid;
  ensures SdlsCtxValid(ctx);
  ensures SdlsUniqueActiveGvcid(ctx);
  ensures ctx->sas[spi].sa_state == SA_OPERATIONAL;
  ensures ctx->sas[spi].gvcid.dir == \old(ctx->sas[spi].gvcid.dir);
  ensures ctx->sas[spi].lpid == tag_byte;
  ensures ctx->sas[spi].ekid == \old(ctx->sas[spi].ekid);
*/
static void ep_sa_commit_start(sdls_ctx_t *ctx,
                               uint16_t spi,
                               uint8_t dir,
                               uint8_t tfvn,
                               uint16_t scid,
                               uint8_t vcid,
                               uint8_t tag_byte) {
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  ep_sa_write_start_raw(&ctx->sas[spi], dir, tfvn, scid, vcid, tag_byte);
  /*@ assert ctx->sas[spi].spi == spi &&
             ctx->sas[spi].service_type == \at(ctx->sas[spi].service_type, Pre) &&
             ctx->sas[spi].ekid == \at(ctx->sas[spi].ekid, Pre) &&
             ctx->sas[spi].arsnw == \at(ctx->sas[spi].arsnw, Pre) &&
             SdlsSaIvPrefixU64{Here}(ctx, spi) == SdlsSaIvPrefixU64{Pre}(ctx, spi); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS && k != (integer)spi ==>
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
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsSaSlotValid{Pre}(ctx, spi); */
  /*@ assert SdlsSaSlotValid(ctx, spi); */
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
  requires \valid(sa);
  terminates \true;
  exits \false;
  assigns sa->sa_state, sa->service_type, sa->lpid, sa->ekid,
          sa->gvcid, sa->arsn, sa->arsnw;
  ensures sa->sa_state == SA_NONE && sa->service_type == SDLS_SVC_CLEAR &&
          sa->lpid == tag_byte && sa->ekid == 0 &&
          sa->gvcid.dir == SDLS_DIR_TC && sa->gvcid.tfvn == 0 &&
          sa->gvcid.scid == 0 && sa->gvcid.vcid == 0 &&
          sa->arsn == 0 && sa->arsnw == 0;
*/
static void ep_sa_write_delete_raw(sdls_sa_t *sa, uint8_t tag_byte) {
  sa->sa_state = SA_NONE;
  sa->service_type = SDLS_SVC_CLEAR;
  sa->lpid = tag_byte;
  sa->ekid = 0U;
  sa->gvcid.dir = SDLS_DIR_TC;
  sa->gvcid.tfvn = 0U;
  sa->gvcid.scid = 0U;
  sa->gvcid.vcid = 0U;
  sa->arsn = 0U;
  sa->arsnw = 0U;
}

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  requires ctx->sas[spi].sa_state == SA_UNKEYED || ctx->sas[spi].sa_state == SA_EXPIRED;
  terminates \true;
  exits \false;
  assigns ctx->sas[spi].sa_state,
          ctx->sas[spi].service_type,
          ctx->sas[spi].lpid,
          ctx->sas[spi].ekid,
          ctx->sas[spi].gvcid,
          ctx->sas[spi].arsn,
          ctx->sas[spi].arsnw;
  ensures SdlsCtxValid(ctx);
  ensures ctx->sas[spi].sa_state == SA_NONE;
  ensures ctx->sas[spi].lpid == tag_byte;
*/
static void ep_sa_commit_delete(sdls_ctx_t *ctx,
                                uint16_t spi,
                                uint8_t tag_byte) {
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  ep_sa_write_delete_raw(&ctx->sas[spi], tag_byte);
  /*@ assert ctx->sas[spi].spi == spi; */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS && k != (integer)spi ==>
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
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsSaSlotValid(ctx, spi); */
  /*@ ghost
    uint32_t gk;
    /@
      loop invariant 0 <= gk <= SDLS_MAX_SAS;
      loop invariant \forall integer q; 0 <= q < gk ==> SdlsSaSlotValid(ctx, q);
      loop invariant \forall integer q; 0 <= q < gk && q != (integer)spi ==>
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
         k != (integer)spi ==>
           (\let e = ctx->sas[k].ekid;
            0 <= e < SDLS_MAX_KEYS &&
            e == \at(ctx->sas[k].ekid, Pre) &&
            ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
            ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); @/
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

int32_t sdls_ep_sa_create(sdls_ctx_t *ctx,
                          uint8_t tag_byte,
                          const uint8_t *data,
                          uint32_t data_len,
                          uint16_t control_spi) {
  uint16_t spi;
  uint8_t svc;
  uint8_t dir;
  uint8_t tfvn;
  uint16_t scid;
  uint8_t vcid;
  uint16_t arsnw;
  uint8_t rsvd;

  if (data_len < 2U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  spi = ep_load_u16_be(data);
  if (spi >= SDLS_MAX_SAS) {
    sdls_ctx_log_event(ctx, SDLS_EID_SPI_INVALID, spi, SDLS_ERR_SA_NOT_FOUND, 0U);
    return SDLS_ERR_SA_NOT_FOUND;
  }
  if (data_len != 11U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  if (spi == control_spi) {
    return SDLS_ERR_CONTROL_SA_LOCKED;
  }
  if (ctx->sas[spi].sa_state != SA_NONE) {
    return SDLS_ERR_SA_STATE;
  }

  svc = data[2];
  dir = data[3];
  tfvn = data[4];
  scid = ep_load_u16_be(data + 5U);
  vcid = data[7];
  arsnw = ep_load_u16_be(data + 8U);
  rsvd = data[10];

  if (svc > SDLS_SVC_AEAD) {
    return SDLS_ERR_INVALID_ARG;
  }
  if (dir != SDLS_DIR_TC && dir != SDLS_DIR_TM) {
    return SDLS_ERR_INVALID_ARG;
  }
  if (tfvn != 0U || scid > 0x03FFU || rsvd != 0U) {
    return SDLS_ERR_INVALID_ARG;
  }
  if (dir == SDLS_DIR_TC && vcid > 63U) {
    return SDLS_ERR_INVALID_ARG;
  }
  if (dir == SDLS_DIR_TM && vcid > 7U) {
    return SDLS_ERR_INVALID_ARG;
  }
  if (arsnw > SDLS_ARSNW_MAX) {
    return SDLS_ERR_INVALID_ARG;
  }

  ep_sa_commit_create(ctx, spi, svc, tag_byte, dir, tfvn, scid, vcid, arsnw);
  ep_sa_zero_iv_prefix(ctx, spi);
  return SDLS_OK;
}

int32_t sdls_ep_sa_rekey(sdls_ctx_t *ctx,
                         uint8_t tag_byte,
                         const uint8_t *data,
                         uint32_t data_len,
                         uint16_t control_spi) {
  uint16_t spi;
  uint16_t ekid;
  uint32_t init_arsn;
  uint32_t s;

  if (data_len < 2U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  spi = ep_load_u16_be(data);
  if (spi >= SDLS_MAX_SAS) {
    sdls_ctx_log_event(ctx, SDLS_EID_SPI_INVALID, spi, SDLS_ERR_SA_NOT_FOUND, 0U);
    return SDLS_ERR_SA_NOT_FOUND;
  }
  if (data_len != 16U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  if (spi == control_spi) {
    return SDLS_ERR_CONTROL_SA_LOCKED;
  }
  if (ctx->sas[spi].sa_state != SA_UNKEYED) {
    return SDLS_ERR_SA_STATE;
  }

  ekid = ep_load_u16_be(data + 2U);
  init_arsn = ep_load_u32_be(data + 12U);

  if (ctx->sas[spi].service_type == SDLS_SVC_CLEAR) {
    ep_sa_commit_rekey_clear(ctx, spi, init_arsn, tag_byte);
    return SDLS_OK;
  }

  if (ekid >= SDLS_MAX_KEYS) {
    return SDLS_ERR_KEY_NOT_FOUND;
  }
  if (ctx->keys[ekid].key_type != KEY_TYPE_SESSION) {
    return SDLS_ERR_KEY_TYPE;
  }
  if (ctx->keys[ekid].key_state != KEY_PREACTIVE &&
      ctx->keys[ekid].key_state != KEY_ACTIVE) {
    return SDLS_ERR_KEY_STATE;
  }
  if (ep_iv_prefix_is_keyv(data + 4U) != 0) {
    return SDLS_ERR_DUPLICATE_IV;
  }

  /* Enforce unique (ekid, iv_prefix) across all KEYED/OPERATIONAL non-CLEAR SAs */
  /*@
    loop invariant 0 <= s <= SDLS_MAX_SAS;
    loop invariant \forall integer k; 0 <= k < s ==>
      (k != (integer)spi &&
       (ctx->sas[k].sa_state == SA_KEYED || ctx->sas[k].sa_state == SA_OPERATIONAL) &&
       ctx->sas[k].service_type != SDLS_SVC_CLEAR &&
       ctx->sas[k].ekid == ekid) ==>
         !SdlsSaIvPrefixEqBuf{Pre}(ctx, k, data + 4);
    loop assigns s;
    loop variant SDLS_MAX_SAS - s;
  */
  for (s = 0U; s < SDLS_MAX_SAS; s++) {
    if (s != (uint32_t)spi) {
      uint8_t st = ctx->sas[s].sa_state;
      if (st == SA_KEYED || st == SA_OPERATIONAL) {
        if (ctx->sas[s].service_type != SDLS_SVC_CLEAR) {
          if (ctx->sas[s].ekid == ekid) {
            if (ep_iv_prefix_eq(ctx->sas[s].iv_prefix, data + 4U) != 0) {
              return SDLS_ERR_DUPLICATE_IV;
            }
          }
        }
      }
    }
  }

  ep_sa_commit_rekey_crypto(ctx, spi, ekid, data + 4U, init_arsn, tag_byte);
  return SDLS_OK;
}

int32_t sdls_ep_sa_start(sdls_ctx_t *ctx,
                         uint8_t tag_byte,
                         const uint8_t *data,
                         uint32_t data_len,
                         uint16_t control_spi) {
  uint16_t spi;
  uint8_t dir;
  uint8_t tfvn;
  uint16_t packed;
  uint16_t scid;
  uint8_t vcid;
  uint32_t s;

  if (data_len < 2U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  spi = ep_load_u16_be(data);
  if (spi >= SDLS_MAX_SAS) {
    sdls_ctx_log_event(ctx, SDLS_EID_SPI_INVALID, spi, SDLS_ERR_SA_NOT_FOUND, 0U);
    return SDLS_ERR_SA_NOT_FOUND;
  }
  if (data_len != 6U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  if (spi == control_spi) {
    return SDLS_ERR_CONTROL_SA_LOCKED;
  }
  if (ctx->sas[spi].sa_state != SA_KEYED) {
    sdls_ctx_log_event(ctx, SDLS_EID_SA_STATE_ERR, spi, SDLS_ERR_SA_STATE, 0U);
    return SDLS_ERR_SA_STATE;
  }

  dir = data[2];
  tfvn = data[3];
  packed = ep_load_u16_be(data + 4U);
  scid = (uint16_t)((packed >> 6U) & 0x03FFU);
  vcid = (uint8_t)(packed & 0x3FU);

  if (dir != SDLS_DIR_TC && dir != SDLS_DIR_TM) {
    return SDLS_ERR_INVALID_ARG;
  }
  if (tfvn != 0U) {
    return SDLS_ERR_INVALID_ARG;
  }
  if (dir == SDLS_DIR_TM && vcid > 7U) {
    return SDLS_ERR_INVALID_ARG;
  }
  if (dir != ctx->sas[spi].gvcid.dir) {
    return SDLS_ERR_SA_GVCID_MISMATCH;
  }

  if (ctx->sas[spi].service_type != SDLS_SVC_CLEAR) {
    uint16_t ekid = ctx->sas[spi].ekid;
    /*@ assert ekid < SDLS_MAX_KEYS && ctx->keys[ekid].key_type == KEY_TYPE_SESSION; */
    if (ctx->keys[ekid].key_state != KEY_ACTIVE) {
      return SDLS_ERR_KEY_STATE;
    }
  }

  /* Enforce SdlsUniqueActiveGvcid across all operational SAs */
  /*@
    loop invariant 0 <= s <= SDLS_MAX_SAS;
    loop invariant \forall integer k; 0 <= k < s ==>
      (k != (integer)spi && ctx->sas[k].sa_state == SA_OPERATIONAL) ==>
        !(ctx->sas[k].gvcid.dir == dir &&
          ctx->sas[k].gvcid.tfvn == tfvn &&
          ctx->sas[k].gvcid.scid == scid &&
          ctx->sas[k].gvcid.vcid == vcid);
    loop assigns s;
    loop variant SDLS_MAX_SAS - s;
  */
  for (s = 0U; s < SDLS_MAX_SAS; s++) {
    if (s != (uint32_t)spi) {
      if (ctx->sas[s].sa_state == SA_OPERATIONAL) {
        if (ctx->sas[s].gvcid.dir == dir) {
          if (ctx->sas[s].gvcid.tfvn == tfvn) {
            if (ctx->sas[s].gvcid.scid == scid) {
              if (ctx->sas[s].gvcid.vcid == vcid) {
                sdls_ctx_log_event(ctx, SDLS_EID_SA_STATE_ERR, spi, SDLS_ERR_DUPLICATE_GVCID, 0U);
                return SDLS_ERR_DUPLICATE_GVCID;
              }
            }
          }
        }
      }
    }
  }

  ep_sa_commit_start(ctx, spi, dir, tfvn, scid, vcid, tag_byte);
  return SDLS_OK;
}

int32_t sdls_ep_sa_stop(sdls_ctx_t *ctx,
                        uint8_t tag_byte,
                        const uint8_t *data,
                        uint32_t data_len,
                        uint16_t control_spi) {
  uint16_t spi;

  if (data_len < 2U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  spi = ep_load_u16_be(data);
  if (spi >= SDLS_MAX_SAS) {
    sdls_ctx_log_event(ctx, SDLS_EID_SPI_INVALID, spi, SDLS_ERR_SA_NOT_FOUND, 0U);
    return SDLS_ERR_SA_NOT_FOUND;
  }
  if (data_len != 2U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  if (spi == control_spi) {
    return SDLS_ERR_CONTROL_SA_LOCKED;
  }
  if (ctx->sas[spi].sa_state != SA_OPERATIONAL) {
    return SDLS_ERR_SA_STATE;
  }

  ctx->sas[spi].sa_state = SA_KEYED;
  ctx->sas[spi].lpid = tag_byte;
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS && k != (integer)spi ==>
        (ctx->sas[k].sa_state == \at(ctx->sas[k].sa_state, Pre) &&
         ctx->sas[k].service_type == \at(ctx->sas[k].service_type, Pre) &&
         ctx->sas[k].ekid == \at(ctx->sas[k].ekid, Pre) &&
         SdlsSaIvPrefixU64{Here}(ctx, k) == SdlsSaIvPrefixU64{Pre}(ctx, k) &&
         ctx->sas[k].gvcid.dir == \at(ctx->sas[k].gvcid.dir, Pre) &&
         ctx->sas[k].gvcid.tfvn == \at(ctx->sas[k].gvcid.tfvn, Pre) &&
         ctx->sas[k].gvcid.scid == \at(ctx->sas[k].gvcid.scid, Pre) &&
         ctx->sas[k].gvcid.vcid == \at(ctx->sas[k].gvcid.vcid, Pre)); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  return SDLS_OK;
}

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires spi < SDLS_MAX_SAS;
  requires ctx->sas[spi].sa_state == SA_KEYED;
  terminates \true;
  exits \false;
  assigns ctx->sas[spi].sa_state,
          ctx->sas[spi].ekid,
          ctx->sas[spi].lpid;
  ensures SdlsCtxValid(ctx);
  ensures ctx->sas[spi].sa_state == SA_EXPIRED;
  ensures ctx->sas[spi].ekid == 0;
  ensures ctx->sas[spi].lpid == tag_byte;
*/
static void ep_sa_commit_expire(sdls_ctx_t *ctx,
                                uint16_t spi,
                                uint8_t tag_byte) {
  ctx->sas[spi].sa_state = SA_EXPIRED;
  ctx->sas[spi].ekid = 0U;
  ctx->sas[spi].lpid = tag_byte;
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS && k != (integer)spi ==>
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
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsSaSlotValid(ctx, spi); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

int32_t sdls_ep_sa_expire(sdls_ctx_t *ctx,
                          uint8_t tag_byte,
                          const uint8_t *data,
                          uint32_t data_len,
                          uint16_t control_spi) {
  uint16_t spi;

  if (data_len < 2U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  spi = ep_load_u16_be(data);
  if (spi >= SDLS_MAX_SAS) {
    sdls_ctx_log_event(ctx, SDLS_EID_SPI_INVALID, spi, SDLS_ERR_SA_NOT_FOUND, 0U);
    return SDLS_ERR_SA_NOT_FOUND;
  }
  if (data_len != 2U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  if (spi == control_spi) {
    return SDLS_ERR_CONTROL_SA_LOCKED;
  }
  if (ctx->sas[spi].sa_state != SA_KEYED) {
    return SDLS_ERR_SA_STATE;
  }

  ep_sa_commit_expire(ctx, spi, tag_byte);
  ep_sa_zero_iv_prefix(ctx, spi);
  return SDLS_OK;
}

int32_t sdls_ep_sa_delete(sdls_ctx_t *ctx,
                          uint8_t tag_byte,
                          const uint8_t *data,
                          uint32_t data_len,
                          uint16_t control_spi) {
  uint16_t spi;

  if (data_len < 2U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  spi = ep_load_u16_be(data);
  if (spi >= SDLS_MAX_SAS) {
    sdls_ctx_log_event(ctx, SDLS_EID_SPI_INVALID, spi, SDLS_ERR_SA_NOT_FOUND, 0U);
    return SDLS_ERR_SA_NOT_FOUND;
  }
  if (data_len != 2U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  if (spi == control_spi) {
    return SDLS_ERR_CONTROL_SA_LOCKED;
  }
  if (ctx->sas[spi].sa_state != SA_UNKEYED &&
      ctx->sas[spi].sa_state != SA_EXPIRED) {
    return SDLS_ERR_SA_STATE;
  }

  ep_sa_commit_delete(ctx, spi, tag_byte);
  ep_sa_zero_iv_prefix(ctx, spi);
  return SDLS_OK;
}

int32_t sdls_ep_sa_set_arsn(sdls_ctx_t *ctx,
                            uint8_t tag_byte,
                            const uint8_t *data,
                            uint32_t data_len,
                            uint16_t control_spi) {
  uint16_t spi;
  uint32_t new_arsn;

  if (data_len < 2U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  spi = ep_load_u16_be(data);
  if (spi >= SDLS_MAX_SAS) {
    sdls_ctx_log_event(ctx, SDLS_EID_SPI_INVALID, spi, SDLS_ERR_SA_NOT_FOUND, 0U);
    return SDLS_ERR_SA_NOT_FOUND;
  }
  if (data_len != 6U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  if (spi == control_spi) {
    return SDLS_ERR_CONTROL_SA_LOCKED;
  }
  if (ctx->sas[spi].sa_state != SA_KEYED) {
    return SDLS_ERR_SA_STATE;
  }

  new_arsn = ep_load_u32_be(data + 2U);
  if (new_arsn <= ctx->sas[spi].arsn) {
    return SDLS_ERR_INVALID_ARG;
  }

  ctx->sas[spi].arsn = new_arsn;
  ctx->sas[spi].lpid = tag_byte;
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  return SDLS_OK;
}

int32_t sdls_ep_sa_set_arsnw(sdls_ctx_t *ctx,
                             uint8_t tag_byte,
                             const uint8_t *data,
                             uint32_t data_len,
                             uint16_t control_spi) {
  uint16_t spi;
  uint16_t new_w;

  if (data_len < 2U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  spi = ep_load_u16_be(data);
  if (spi >= SDLS_MAX_SAS) {
    sdls_ctx_log_event(ctx, SDLS_EID_SPI_INVALID, spi, SDLS_ERR_SA_NOT_FOUND, 0U);
    return SDLS_ERR_SA_NOT_FOUND;
  }
  if (data_len != 4U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  if (spi == control_spi) {
    return SDLS_ERR_CONTROL_SA_LOCKED;
  }
  if (ctx->sas[spi].sa_state == SA_NONE) {
    return SDLS_ERR_SA_STATE;
  }

  new_w = ep_load_u16_be(data + 2U);
  if (new_w > SDLS_ARSNW_MAX) {
    return SDLS_ERR_INVALID_ARG;
  }

  ctx->sas[spi].arsnw = new_w;
  ctx->sas[spi].lpid = tag_byte;
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
        (ctx->sas[k].sa_state == \at(ctx->sas[k].sa_state, Pre) &&
         ctx->sas[k].service_type == \at(ctx->sas[k].service_type, Pre) &&
         ctx->sas[k].ekid == \at(ctx->sas[k].ekid, Pre) &&
         SdlsSaIvPrefixU64{Here}(ctx, k) == SdlsSaIvPrefixU64{Pre}(ctx, k) &&
         ctx->sas[k].gvcid.dir == \at(ctx->sas[k].gvcid.dir, Pre) &&
         ctx->sas[k].gvcid.tfvn == \at(ctx->sas[k].gvcid.tfvn, Pre) &&
         ctx->sas[k].gvcid.scid == \at(ctx->sas[k].gvcid.scid, Pre) &&
         ctx->sas[k].gvcid.vcid == \at(ctx->sas[k].gvcid.vcid, Pre)); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  return SDLS_OK;
}

int32_t sdls_ep_sa_read_arsn(sdls_ctx_t *ctx,
                             const uint8_t *data,
                             uint32_t data_len,
                             uint8_t *reply_out,
                             uint32_t *reply_len_out) {
  uint16_t spi;
  uint32_t arsn;

  *reply_len_out = 0U;

  if (data_len < 2U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  spi = ep_load_u16_be(data);
  if (spi >= SDLS_MAX_SAS) {
    sdls_ctx_log_event(ctx, SDLS_EID_SPI_INVALID, spi, SDLS_ERR_SA_NOT_FOUND, 0U);
    return SDLS_ERR_SA_NOT_FOUND;
  }
  if (data_len != 2U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  if (ctx->sas[spi].sa_state == SA_NONE) {
    return SDLS_ERR_SA_STATE;
  }

  arsn = ctx->sas[spi].arsn;
  ep_write_reply_u16_u32(reply_out, SG_SA_MGMT, PID_READ_ARSN, spi, arsn);
  *reply_len_out = SDLS_EP_HDR_BYTES + 6U;
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  return SDLS_OK;
}

int32_t sdls_ep_sa_status(sdls_ctx_t *ctx,
                          const uint8_t *data,
                          uint32_t data_len,
                          uint8_t *reply_out,
                          uint32_t *reply_len_out) {
  uint16_t spi;
  uint8_t state;
  uint8_t lpid;

  *reply_len_out = 0U;

  if (data_len < 2U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  spi = ep_load_u16_be(data);
  if (spi >= SDLS_MAX_SAS) {
    sdls_ctx_log_event(ctx, SDLS_EID_SPI_INVALID, spi, SDLS_ERR_SA_NOT_FOUND, 0U);
    return SDLS_ERR_SA_NOT_FOUND;
  }
  if (data_len != 2U) {
    return SDLS_ERR_BAD_EP_PDU;
  }

  state = ctx->sas[spi].sa_state;
  lpid = ctx->sas[spi].lpid;
  ep_write_reply_u16_u8_u8(reply_out, SG_SA_MGMT, PID_SA_STATUS, spi, state, lpid);
  *reply_len_out = SDLS_EP_HDR_BYTES + 4U;
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  return SDLS_OK;
}

/* ============================================================================
 * Security Monitoring & Control Procedures (SG_SEC_MON_CTRL = 0x03)
 * ============================================================================ */

int32_t sdls_ep_mc_ping(uint8_t *reply_out, uint32_t *reply_len_out) {
  ep_write_reply_hdr(reply_out, SG_SEC_MON_CTRL, PID_PING, 0U);
  *reply_len_out = SDLS_EP_HDR_BYTES;
  return SDLS_OK;
}

int32_t sdls_ep_mc_log_status(const sdls_ctx_t *ctx,
                              uint8_t *reply_out,
                              uint32_t *reply_len_out) {
  uint16_t rem = (uint16_t)(SDLS_MAX_LOG_ENTRIES - ctx->log_count);
  ep_write_reply_u16_u16(reply_out, SG_SEC_MON_CTRL, PID_LOG_STATUS, ctx->total_events, rem);
  *reply_len_out = SDLS_EP_HDR_BYTES + 4U;
  return SDLS_OK;
}

int32_t sdls_ep_mc_dump_log(const sdls_ctx_t *ctx,
                            uint8_t *reply_out,
                            uint32_t *reply_len_out) {
  uint32_t cnt = (uint32_t)ctx->log_count;
  uint32_t body_len = cnt * 7U;
  uint32_t i;

  ep_write_reply_hdr(reply_out, SG_SEC_MON_CTRL, PID_DUMP_LOG, body_len);

  /*@
    loop invariant 0 <= i <= cnt;
    loop assigns i, reply_out[SDLS_EP_HDR_BYTES .. SDLS_EP_MAX_PDU_BYTES - 1];
    loop variant cnt - i;
  */
  for (i = 0U; i < cnt; i++) {
    uint32_t off = SDLS_EP_HDR_BYTES + i * 7U;
    reply_out[off] = ctx->log[i].event_id;
    ep_store_u16_be(reply_out + off + 1U, ctx->log[i].spi_or_kid);
    ep_store_u32_be(reply_out + off + 3U, (uint32_t)ctx->log[i].error_code);
  }

  *reply_len_out = SDLS_EP_HDR_BYTES + body_len;
  return SDLS_OK;
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid(reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1));
  requires \separated(ctx, reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1));
  requires sg <= 3 && pid <= 0x0F;
  terminates \true;
  exits \false;
  assigns reply_out[0 .. SDLS_EP_HDR_BYTES + 3];
  ensures SdlsCtxValid(ctx);
  ensures ctx->log_count == \old(ctx->log_count);
  ensures ctx->total_events == \old(ctx->total_events);
*/
static void ep_write_reply_u16_u16_ctx(const sdls_ctx_t *ctx,
                                       uint8_t *reply_out,
                                       uint8_t sg,
                                       uint8_t pid,
                                       uint16_t a,
                                       uint16_t b) {
  (void)ctx;
  ep_write_reply_u16_u16(reply_out, sg, pid, a, b);
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
        (\let e = ctx->sas[k].ekid;
         0 <= e < SDLS_MAX_KEYS &&
         e == \at(ctx->sas[k].ekid, Pre) &&
         ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
         ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

int32_t sdls_ep_mc_erase_log(sdls_ctx_t *ctx,
                             uint8_t *reply_out,
                             uint32_t *reply_len_out) {
  ep_mc_clear_log_entries(ctx);
  ep_write_reply_u16_u16_ctx(ctx,
                             reply_out,
                             SG_SEC_MON_CTRL,
                             PID_ERASE_LOG,
                             0U,
                             (uint16_t)SDLS_MAX_LOG_ENTRIES);
  ep_set_reply_len_ctx(ctx, reply_len_out, SDLS_EP_HDR_BYTES + 4U);
  return SDLS_OK;
}

int32_t sdls_ep_mc_self_test(sdls_ctx_t *ctx,
                             uint8_t *reply_out,
                             uint32_t *reply_len_out) {
  uint8_t st = ep_run_gcm_selftest();
  ctx->self_test_ok = st;
  ep_write_reply_u8(reply_out, SG_SEC_MON_CTRL, PID_SELF_TEST, st);
  *reply_len_out = SDLS_EP_HDR_BYTES + 1U;
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
        (\let e = ctx->sas[k].ekid;
         0 <= e < SDLS_MAX_KEYS &&
         e == \at(ctx->sas[k].ekid, Pre) &&
         ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
         ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  return SDLS_OK;
}

int32_t sdls_ep_mc_reset_alarm(sdls_ctx_t *ctx) {
  ctx->alarm_flag = 0U;
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  return SDLS_OK;
}

/* ============================================================================
 * Modular Service-Group Sub-Dispatchers & Top-Level Dispatcher
 * ============================================================================ */

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires \valid(reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1));
  requires \valid(reply_len_out);
  requires *reply_len_out == 0;
  requires \separated(ctx, reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1), reply_len_out);
  requires data_len > 0 ==>
    \separated(data + (0 .. data_len - 1),
               ctx,
               reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1),
               reply_len_out);
  terminates \true;
  exits \false;
  assigns *ctx, reply_out[0 .. SDLS_EP_MAX_PDU_BYTES - 1], *reply_len_out;
  ensures SdlsCtxValid(ctx);
  ensures *reply_len_out <= SDLS_EP_MAX_PDU_BYTES;
  ensures \result != SDLS_OK ==> *reply_len_out == 0;
*/
static int32_t ep_dispatch_key_mgmt(sdls_ctx_t *ctx,
                                    uint8_t pid,
                                    const uint8_t *data,
                                    uint32_t data_len,
                                    uint8_t *reply_out,
                                    uint32_t *reply_len_out) {
  if (pid == PID_OTAR) {
    return sdls_ep_key_otar(ctx, data, data_len);
  }
  if (pid == PID_KEY_ACTIVATION) {
    return sdls_ep_key_activate(ctx, data, data_len);
  }
  if (pid == PID_KEY_DEACTIVATION) {
    return sdls_ep_key_deactivate(ctx, data, data_len);
  }
  if (pid == PID_KEY_VERIFICATION) {
    return sdls_ep_key_verify(ctx, data, data_len, reply_out, reply_len_out);
  }
  if (pid == PID_KEY_DESTRUCTION) {
    return sdls_ep_key_destroy(ctx, data, data_len);
  }
  if (pid == PID_KEY_INVENTORY) {
    int32_t rc = sdls_ep_key_inventory(ctx, data, data_len, reply_out, reply_len_out);
    /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
    /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
    /*@ assert SdlsUniqueActiveGvcid(ctx); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
          (\let e = ctx->sas[k].ekid;
           0 <= e < SDLS_MAX_KEYS &&
           e == \at(ctx->sas[k].ekid, Pre) &&
           ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
           ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); */
    /*@ assert SdlsSaKeysValid(ctx); */
    /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
    /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
    return rc;
  }
  return SDLS_ERR_BAD_EP_PDU;
}

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires \valid(reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1));
  requires \valid(reply_len_out);
  requires *reply_len_out == 0;
  requires \separated(ctx, reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1), reply_len_out);
  requires data_len > 0 ==>
    \separated(data + (0 .. data_len - 1),
               ctx,
               reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1),
               reply_len_out);
  terminates \true;
  exits \false;
  assigns *ctx, reply_out[0 .. SDLS_EP_MAX_PDU_BYTES - 1], *reply_len_out;
  ensures SdlsCtxValid(ctx);
  ensures *reply_len_out <= SDLS_EP_MAX_PDU_BYTES;
  ensures \result != SDLS_OK ==> *reply_len_out == 0;
*/
static int32_t ep_dispatch_sa_mgmt(sdls_ctx_t *ctx,
                                   uint8_t pid,
                                   uint8_t tag_byte,
                                   const uint8_t *data,
                                   uint32_t data_len,
                                   uint16_t control_spi,
                                   uint8_t *reply_out,
                                   uint32_t *reply_len_out) {
  if (pid == PID_CREATE_SA) {
    return sdls_ep_sa_create(ctx, tag_byte, data, data_len, control_spi);
  }
  if (pid == PID_REKEY_SA) {
    return sdls_ep_sa_rekey(ctx, tag_byte, data, data_len, control_spi);
  }
  if (pid == PID_START_SA) {
    return sdls_ep_sa_start(ctx, tag_byte, data, data_len, control_spi);
  }
  if (pid == PID_STOP_SA) {
    return sdls_ep_sa_stop(ctx, tag_byte, data, data_len, control_spi);
  }
  if (pid == PID_EXPIRE_SA) {
    return sdls_ep_sa_expire(ctx, tag_byte, data, data_len, control_spi);
  }
  if (pid == PID_DELETE_SA) {
    return sdls_ep_sa_delete(ctx, tag_byte, data, data_len, control_spi);
  }
  if (pid == PID_SET_ARSN) {
    return sdls_ep_sa_set_arsn(ctx, tag_byte, data, data_len, control_spi);
  }
  if (pid == PID_SET_ARSNW) {
    return sdls_ep_sa_set_arsnw(ctx, tag_byte, data, data_len, control_spi);
  }
  if (pid == PID_READ_ARSN) {
    return sdls_ep_sa_read_arsn(ctx, data, data_len, reply_out, reply_len_out);
  }
  if (pid == PID_SA_STATUS) {
    return sdls_ep_sa_status(ctx, data, data_len, reply_out, reply_len_out);
  }
  return SDLS_ERR_BAD_EP_PDU;
}

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid(reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1));
  requires \valid(reply_len_out);
  requires *reply_len_out == 0;
  requires \separated(ctx, reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1), reply_len_out);
  terminates \true;
  exits \false;
  assigns *ctx, reply_out[0 .. SDLS_EP_MAX_PDU_BYTES - 1], *reply_len_out;
  ensures SdlsCtxValid(ctx);
  ensures *reply_len_out <= SDLS_EP_MAX_PDU_BYTES;
  ensures \result != SDLS_OK ==> *reply_len_out == 0;
*/
static int32_t ep_dispatch_mc(sdls_ctx_t *ctx,
                              uint8_t pid,
                              uint32_t data_len,
                              uint8_t *reply_out,
                              uint32_t *reply_len_out) {
  if (data_len != 0U) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  if (pid == PID_PING) {
    int32_t rc = sdls_ep_mc_ping(reply_out, reply_len_out);
    /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
    /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
    /*@ assert SdlsUniqueActiveGvcid(ctx); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
          (\let e = ctx->sas[k].ekid;
           0 <= e < SDLS_MAX_KEYS &&
           e == \at(ctx->sas[k].ekid, Pre) &&
           ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
           ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); */
    /*@ assert SdlsSaKeysValid(ctx); */
    /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
    /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
    return rc;
  }
  if (pid == PID_LOG_STATUS) {
    int32_t rc = sdls_ep_mc_log_status(ctx, reply_out, reply_len_out);
    /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
    /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
    /*@ assert SdlsUniqueActiveGvcid(ctx); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
          (\let e = ctx->sas[k].ekid;
           0 <= e < SDLS_MAX_KEYS &&
           e == \at(ctx->sas[k].ekid, Pre) &&
           ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
           ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); */
    /*@ assert SdlsSaKeysValid(ctx); */
    /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
    /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
    return rc;
  }
  if (pid == PID_DUMP_LOG) {
    int32_t rc = sdls_ep_mc_dump_log(ctx, reply_out, reply_len_out);
    /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
    /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
    /*@ assert SdlsUniqueActiveGvcid(ctx); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
          (\let e = ctx->sas[k].ekid;
           0 <= e < SDLS_MAX_KEYS &&
           e == \at(ctx->sas[k].ekid, Pre) &&
           ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
           ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); */
    /*@ assert SdlsSaKeysValid(ctx); */
    /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
    /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
    return rc;
  }
  if (pid == PID_ERASE_LOG) {
    return sdls_ep_mc_erase_log(ctx, reply_out, reply_len_out);
  }
  if (pid == PID_SELF_TEST) {
    return sdls_ep_mc_self_test(ctx, reply_out, reply_len_out);
  }
  if (pid == PID_ALARM_FLAG) {
    return sdls_ep_mc_reset_alarm(ctx);
  }
  return SDLS_ERR_BAD_EP_PDU;
}

int32_t sdls_ep_dispatch(sdls_ctx_t *ctx,
                         const uint8_t *pdu,
                         uint32_t pdu_len,
                         uint16_t control_spi,
                         uint8_t *reply_out,
                         uint32_t *reply_len_out) {
  sdls_ep_hdr_t hdr;
  const uint8_t *data;
  uint32_t data_len;
  uint8_t tag_byte;
  int32_t rc;

  *reply_len_out = 0U;

  rc = sdls_ep_parse_hdr(pdu, pdu_len, &hdr);
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  if (rc != SDLS_OK) {
    return SDLS_ERR_BAD_EP_PDU;
  }
  if (hdr.pdu_type != SDLS_PDU_TYPE_CMD || hdr.user_flag != SDLS_PDU_USER_CCSDS) {
    return SDLS_ERR_BAD_EP_PDU;
  }

  tag_byte = pdu[0];
  data = pdu + SDLS_EP_HDR_BYTES;
  data_len = pdu_len - SDLS_EP_HDR_BYTES;


  if (hdr.sg == SG_KEY_MGMT) {
    return ep_dispatch_key_mgmt(ctx, hdr.pid, data, data_len, reply_out, reply_len_out);
  }
  if (hdr.sg == SG_SA_MGMT) {
    return ep_dispatch_sa_mgmt(ctx, hdr.pid, tag_byte, data, data_len, control_spi, reply_out, reply_len_out);
  }
  if (hdr.sg == SG_SEC_MON_CTRL) {
    return ep_dispatch_mc(ctx, hdr.pid, data_len, reply_out, reply_len_out);
  }

  return SDLS_ERR_BAD_EP_PDU;
}
