/*
 * sdls_ep_spec.h -- Closed ACSL specification and verified
 * ISO C99 API for Layer 3: CCSDS 355.1-B-1 Extended Procedures (SDLS-EP)
 * PDU codec, Key Management (OTAR, Activate, Deactivate, Verify, Destroy,
 * Inventory), SA Management (Create, Rekey, Start, Stop, Expire, Delete,
 * SetARSN, SetARSNW, ReadARSN, Status), Monitoring & Control (Ping,
 * LogStatus, DumpLog, EraseLog, SelfTest, ResetAlarm), and Dispatcher.
 *
 * Pure ISO C99: no 128-bit extensions, zero dynamic allocation, zero pointer casts,
 * no ACSL axioms, zero struct literals in ACSL, zero nested C comments
 * inside ACSL blocks.
 */
#ifndef SDLS_EP_SPEC_H
#define SDLS_EP_SPEC_H

#include "sdls_sa_spec.h"

/*@
  // CCSDS 355.1-B-1 EP-PDU 4-byte header validity
  predicate SdlsEpHdrValid(sdls_ep_hdr_t h) =
    h.pdu_type <= 1 &&
    h.user_flag <= 1 &&
    h.sg <= 3 &&
    h.pid <= 0x0F &&
    h.reserved == 0 &&
    (h.pdu_len_bits % 8) == 0 &&
    SDLS_EP_HDR_BYTES + ((integer)h.pdu_len_bits / 8) <= SDLS_EP_MAX_PDU_BYTES;

  // Packed Byte 0 Procedure Tag: (pdu_type<<7) | (user_flag<<6) | (sg<<4) | pid
  logic integer SdlsEpTagByte(sdls_ep_hdr_t h) =
    (integer)h.pdu_type * 128 +
    (integer)h.user_flag * 64 +
    (integer)h.sg * 16 +
    (integer)h.pid;

  // Key ring completely unchanged between two program states
  predicate SdlsKeysUnchanged{L1, L2}(sdls_ctx_t *ctx) =
    \forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
      \at(ctx->keys[k].kid, L2) == \at(ctx->keys[k].kid, L1) &&
      \at(ctx->keys[k].key_state, L2) == \at(ctx->keys[k].key_state, L1) &&
      \at(ctx->keys[k].key_type, L2) == \at(ctx->keys[k].key_type, L1) &&
      (\forall integer b; 0 <= b < AES256_KEY_BYTES ==>
        \at(ctx->keys[k].key[b], L2) == \at(ctx->keys[k].key[b], L1));

  // Master keys (0..SDLS_MASTER_KEY_COUNT-1) completely unchanged
  predicate SdlsMasterKeysUnchanged{L1, L2}(sdls_ctx_t *ctx) =
    \forall integer k; 0 <= k < SDLS_MASTER_KEY_COUNT ==>
      \at(ctx->keys[k].kid, L2) == \at(ctx->keys[k].kid, L1) &&
      \at(ctx->keys[k].key_state, L2) == \at(ctx->keys[k].key_state, L1) &&
      \at(ctx->keys[k].key_type, L2) == \at(ctx->keys[k].key_type, L1) &&
      (\forall integer b; 0 <= b < AES256_KEY_BYTES ==>
        \at(ctx->keys[k].key[b], L2) == \at(ctx->keys[k].key[b], L1));

  // Decrypted OTAR plaintext byte at index i under master key mkid and IV data[2..13]
  logic uint8_t SdlsOtarDecByte{L}(sdls_ctx_t *ctx, integer mkid, uint8_t *data, integer i) =
    \let k_val = AES256_KeyFromBytes{L}(&ctx->keys[mkid].key[0]);
    \let j0    = GCM_KeyJ0Block{L}(&ctx->keys[mkid].key[0], data + 2, SDLS_GCM_IV_BYTES);
    GCM_GctrByteKey{L}(k_val, GCM_Inc32Block(j0), data + 14, i);

  // Decrypted OTAR key ID for block j (0 <= j < k_cnt)
  logic integer SdlsOtarDecEkid{L}(sdls_ctx_t *ctx, integer mkid, uint8_t *data, integer j) =
    (integer)SdlsOtarDecByte{L}(ctx, mkid, data, j * SDLS_OTAR_KEY_BLOCK_BYTES) * 256 +
    (integer)SdlsOtarDecByte{L}(ctx, mkid, data, j * SDLS_OTAR_KEY_BLOCK_BYTES + 1);

  // OTAR AES-256-GCM authentication tag validity under master key mkid (empty AAD)
  predicate SdlsOtarTagValid{L}(sdls_ctx_t *ctx, integer mkid, uint8_t *data, integer ct_len) =
    \forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
      data[14 + ct_len + i] ==
        GCM_TagByte{L, L, L}(&ctx->keys[mkid].key[0], data + 2, SDLS_GCM_IV_BYTES,
                             (uint8_t *)\null, 0, data + 14, ct_len, i);
*/

/* ============================================================================
 * EP-PDU Header Codec Contracts
 * ============================================================================ */

/*@
  requires buf_len > 0 ==> \valid_read(buf + (0 .. buf_len - 1));
  requires \valid(hdr);
  requires buf_len > 0 ==> \separated(buf + (0 .. buf_len - 1), hdr);
  terminates \true;
  exits \false;
  assigns *hdr;
  ensures \result == SDLS_OK || \result == SDLS_ERR_BAD_EP_PDU;
  ensures (buf_len < SDLS_EP_HDR_BYTES || buf_len > SDLS_EP_MAX_PDU_BYTES) ==>
    \result == SDLS_ERR_BAD_EP_PDU;
  ensures \result == SDLS_OK ==> (
    SDLS_EP_HDR_BYTES <= buf_len <= SDLS_EP_MAX_PDU_BYTES &&
    SdlsEpHdrValid(*hdr) &&
    SDLS_EP_HDR_BYTES + ((integer)hdr->pdu_len_bits / 8) == buf_len &&
    SdlsEpTagByte(*hdr) == buf[0] &&
    hdr->reserved == 0
  );
*/
int32_t sdls_ep_parse_hdr(const uint8_t *buf,
                          uint32_t buf_len,
                          sdls_ep_hdr_t *hdr);

/*@
  requires \valid_read(hdr);
  requires \valid(out + (0 .. SDLS_EP_HDR_BYTES - 1));
  requires \separated(hdr, out + (0 .. SDLS_EP_HDR_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. SDLS_EP_HDR_BYTES - 1];
  ensures \result == SDLS_OK || \result == SDLS_ERR_BAD_EP_PDU;
  ensures !SdlsEpHdrValid(*hdr) ==> \result == SDLS_ERR_BAD_EP_PDU;
  ensures SdlsEpHdrValid(*hdr) ==> \result == SDLS_OK;
  ensures \result == SDLS_OK ==> (
    out[0] == SdlsEpTagByte(*hdr) &&
    out[1] == hdr->reserved &&
    out[2] == hdr->pdu_len_bits / 256 &&
    out[3] == hdr->pdu_len_bits % 256
  );
*/
int32_t sdls_ep_encode_hdr(const sdls_ep_hdr_t *hdr,
                           uint8_t out[SDLS_EP_HDR_BYTES]);

/* ============================================================================
 * Key Management Procedures (SG_KEY_MGMT = 0x00)
 * ============================================================================ */

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires data_len > 0 ==> \separated(ctx, data + (0 .. data_len - 1));
  terminates \true;
  exits \false;
  assigns ctx->keys[0 .. SDLS_MAX_KEYS - 1],
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag;
  ensures SdlsCtxValid(ctx);
  ensures SdlsMasterKeysUnchanged{Pre, Here}(ctx);
  ensures \result != SDLS_OK ==> SdlsKeysUnchanged{Pre, Here}(ctx);
  ensures (data_len >= 30 + SDLS_OTAR_KEY_BLOCK_BYTES &&
           ((data_len - 30) % SDLS_OTAR_KEY_BLOCK_BYTES) == 0 &&
           1 <= (data_len - 30) / SDLS_OTAR_KEY_BLOCK_BYTES <= SDLS_OTAR_MAX_KEYS &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) < SDLS_MAX_KEYS &&
           \old(ctx->keys[(integer)\old(data[0]) * 256 + (integer)\old(data[1])].key_type) != KEY_TYPE_MASTER) ==>
    \result == SDLS_ERR_KEY_TYPE;
  ensures (data_len >= 30 + SDLS_OTAR_KEY_BLOCK_BYTES &&
           ((data_len - 30) % SDLS_OTAR_KEY_BLOCK_BYTES) == 0 &&
           1 <= (data_len - 30) / SDLS_OTAR_KEY_BLOCK_BYTES <= SDLS_OTAR_MAX_KEYS &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) < SDLS_MAX_KEYS &&
           \old(ctx->keys[(integer)\old(data[0]) * 256 + (integer)\old(data[1])].key_type) == KEY_TYPE_MASTER &&
           \old(ctx->keys[(integer)\old(data[0]) * 256 + (integer)\old(data[1])].key_state) != KEY_ACTIVE) ==>
    \result == SDLS_ERR_KEY_STATE;
  ensures \result == SDLS_OK ==> (
    data_len >= 30 + SDLS_OTAR_KEY_BLOCK_BYTES &&
    ((data_len - 30) % SDLS_OTAR_KEY_BLOCK_BYTES) == 0 &&
    1 <= (data_len - 30) / SDLS_OTAR_KEY_BLOCK_BYTES <= SDLS_OTAR_MAX_KEYS &&
    (\let ct_len = data_len - 30;
     \let k_cnt  = ct_len / SDLS_OTAR_KEY_BLOCK_BYTES;
     \let mkid   = (integer)\old(data[0]) * 256 + (integer)\old(data[1]);
     mkid < SDLS_MAX_KEYS &&
     \old(ctx->keys[mkid].key_type) == KEY_TYPE_MASTER &&
     \old(ctx->keys[mkid].key_state) == KEY_ACTIVE &&
     SdlsOtarTagValid{Pre}(ctx, mkid, data, ct_len) &&
     (\forall integer p, q; 0 <= p < q < k_cnt ==>
       SdlsOtarDecEkid{Pre}(ctx, mkid, data, p) != SdlsOtarDecEkid{Pre}(ctx, mkid, data, q)) &&
     (\forall integer j; 0 <= j < k_cnt ==>
       (\let ekid = SdlsOtarDecEkid{Pre}(ctx, mkid, data, j);
        0 <= ekid < SDLS_MAX_KEYS &&
        \old(ctx->keys[ekid].key_type) == KEY_TYPE_SESSION &&
        \old(ctx->keys[ekid].key_state) != KEY_ACTIVE &&
        !SdlsKeyInUse{Pre}(ctx, ekid) &&
        ctx->keys[ekid].key_type == KEY_TYPE_SESSION &&
        ctx->keys[ekid].key_state == KEY_PREACTIVE &&
        (\forall integer b; 0 <= b < AES256_KEY_BYTES ==>
          ctx->keys[ekid].key[b] ==
            SdlsOtarDecByte{Pre}(ctx, mkid, data, j * SDLS_OTAR_KEY_BLOCK_BYTES + 2 + b)))) &&
     (\forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
       (ctx->keys[k].key_state == \old(ctx->keys[k].key_state) ||
        (ctx->keys[k].key_type == KEY_TYPE_SESSION &&
         ctx->keys[k].key_state == KEY_PREACTIVE))))
  );
*/
int32_t sdls_ep_key_otar(sdls_ctx_t *ctx,
                         const uint8_t *data,
                         uint32_t data_len);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires data_len > 0 ==> \separated(ctx, data + (0 .. data_len - 1));
  terminates \true;
  exits \false;
  assigns ctx->keys[0 .. SDLS_MAX_KEYS - 1],
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag;
  ensures SdlsCtxValid(ctx);
  ensures \result != SDLS_OK ==> SdlsKeysUnchanged{Pre, Here}(ctx);
  ensures \result == SDLS_OK ==> (
    data_len >= 2 && (data_len % 2) == 0 &&
    1 <= data_len / 2 <= SDLS_OTAR_MAX_KEYS &&
    (\forall integer p, q; 0 <= p < q < data_len / 2 ==>
      ((integer)\old(data[2 * p]) * 256 + (integer)\old(data[2 * p + 1])) !=
      ((integer)\old(data[2 * q]) * 256 + (integer)\old(data[2 * q + 1]))) &&
    (\forall integer i; 0 <= i < data_len / 2 ==>
      (\let kid = (integer)\old(data[2 * i]) * 256 + (integer)\old(data[2 * i + 1]);
       kid < SDLS_MAX_KEYS &&
       \old(ctx->keys[kid].key_type) == KEY_TYPE_SESSION &&
       \old(ctx->keys[kid].key_state) == KEY_PREACTIVE &&
       ctx->keys[kid].key_state == KEY_ACTIVE)) &&
    (\forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
      (ctx->keys[k].key_state == \old(ctx->keys[k].key_state) ||
       (\old(ctx->keys[k].key_type) == KEY_TYPE_SESSION &&
        \old(ctx->keys[k].key_state) == KEY_PREACTIVE &&
        ctx->keys[k].key_state == KEY_ACTIVE)))
  );
*/
int32_t sdls_ep_key_activate(sdls_ctx_t *ctx,
                             const uint8_t *data,
                             uint32_t data_len);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires data_len > 0 ==> \separated(ctx, data + (0 .. data_len - 1));
  terminates \true;
  exits \false;
  assigns ctx->keys[0 .. SDLS_MAX_KEYS - 1],
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag;
  ensures SdlsCtxValid(ctx);
  ensures \result != SDLS_OK ==> SdlsKeysUnchanged{Pre, Here}(ctx);
  ensures \forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
    SdlsKeyInUse{Pre}(ctx, k) ==>
      ctx->keys[k].key_state == \old(ctx->keys[k].key_state);
  ensures (data_len >= 2 && (data_len % 2) == 0 &&
           (data_len / 2) <= SDLS_OTAR_MAX_KEYS &&
           (\exists integer i; 0 <= i < data_len / 2 &&
             ((integer)\old(data[2 * i]) * 256 + (integer)\old(data[2 * i + 1])) < SDLS_MAX_KEYS &&
             SdlsKeyInUse{Pre}(ctx, (integer)\old(data[2 * i]) * 256 + (integer)\old(data[2 * i + 1])))) ==>
    \result != SDLS_OK;
  ensures \result == SDLS_OK ==> (
    data_len >= 2 && (data_len % 2) == 0 &&
    1 <= data_len / 2 <= SDLS_OTAR_MAX_KEYS &&
    (\forall integer p, q; 0 <= p < q < data_len / 2 ==>
      ((integer)\old(data[2 * p]) * 256 + (integer)\old(data[2 * p + 1])) !=
      ((integer)\old(data[2 * q]) * 256 + (integer)\old(data[2 * q + 1]))) &&
    (\forall integer i; 0 <= i < data_len / 2 ==>
      (\let kid = (integer)\old(data[2 * i]) * 256 + (integer)\old(data[2 * i + 1]);
       kid < SDLS_MAX_KEYS &&
       \old(ctx->keys[kid].key_type) == KEY_TYPE_SESSION &&
       \old(ctx->keys[kid].key_state) == KEY_ACTIVE &&
       !SdlsKeyInUse{Pre}(ctx, kid) &&
       ctx->keys[kid].key_state == KEY_DEACTIVATED))
  );
*/
int32_t sdls_ep_key_deactivate(sdls_ctx_t *ctx,
                               const uint8_t *data,
                               uint32_t data_len);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires \valid(reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1));
  requires \valid(reply_len_out);
  requires \separated(ctx, reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1), reply_len_out);
  requires data_len > 0 ==>
    \separated(data + (0 .. data_len - 1),
               ctx,
               reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1),
               reply_len_out);
  terminates \true;
  exits \false;
  assigns ctx->verify_ctr, reply_out[0 .. SDLS_EP_MAX_PDU_BYTES - 1], *reply_len_out;
  ensures SdlsCtxValid(ctx);
  ensures *reply_len_out <= SDLS_EP_MAX_PDU_BYTES;
  ensures \result != SDLS_OK ==>
    (*reply_len_out == 0 && ctx->verify_ctr == \old(ctx->verify_ctr));
  ensures \result == SDLS_OK ==> (
    data_len >= 18 && (data_len % 18) == 0 &&
    1 <= data_len / 18 <= SDLS_KEYV_MAX_KEYS &&
    (\let k_cnt = data_len / 18;
     \old(ctx->verify_ctr) <= 4294967295 - k_cnt &&
     ctx->verify_ctr == \old(ctx->verify_ctr) + k_cnt &&
     ctx->verify_ctr > \old(ctx->verify_ctr) &&
     *reply_len_out == SDLS_EP_HDR_BYTES + k_cnt * SDLS_KEYV_REPLY_BLK_BYTES &&
     (\forall integer q; 0 <= q < k_cnt ==>
       (\let kid = (integer)\old(data[q * 18]) * 256 + (integer)\old(data[q * 18 + 1]);
        kid < SDLS_MAX_KEYS &&
        \old(ctx->keys[kid].key_state) == KEY_PREACTIVE)))
  );
*/
int32_t sdls_ep_key_verify(sdls_ctx_t *ctx,
                           const uint8_t *data,
                           uint32_t data_len,
                           uint8_t *reply_out,
                           uint32_t *reply_len_out);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires data_len > 0 ==> \separated(ctx, data + (0 .. data_len - 1));
  terminates \true;
  exits \false;
  assigns ctx->keys[0 .. SDLS_MAX_KEYS - 1],
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag;
  ensures SdlsCtxValid(ctx);
  ensures \result != SDLS_OK ==> SdlsKeysUnchanged{Pre, Here}(ctx);
  ensures \forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
    SdlsKeyInUse{Pre}(ctx, k) ==>
      ctx->keys[k].key_state == \old(ctx->keys[k].key_state);
  ensures \result == SDLS_OK ==> (
    data_len >= 2 && (data_len % 2) == 0 &&
    1 <= data_len / 2 <= SDLS_OTAR_MAX_KEYS &&
    (\forall integer p, q; 0 <= p < q < data_len / 2 ==>
      ((integer)\old(data[2 * p]) * 256 + (integer)\old(data[2 * p + 1])) !=
      ((integer)\old(data[2 * q]) * 256 + (integer)\old(data[2 * q + 1]))) &&
    (\forall integer i; 0 <= i < data_len / 2 ==>
      (\let kid = (integer)\old(data[2 * i]) * 256 + (integer)\old(data[2 * i + 1]);
       kid < SDLS_MAX_KEYS &&
       \old(ctx->keys[kid].key_type) == KEY_TYPE_SESSION &&
       (\old(ctx->keys[kid].key_state) == KEY_PREACTIVE ||
        \old(ctx->keys[kid].key_state) == KEY_DEACTIVATED) &&
       !SdlsKeyInUse{Pre}(ctx, kid) &&
       ctx->keys[kid].key_state == KEY_DESTROYED &&
       (\forall integer b; 0 <= b < AES256_KEY_BYTES ==> ctx->keys[kid].key[b] == 0))) &&
    (\forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
      (ctx->keys[k].key_state == \old(ctx->keys[k].key_state) ||
       (ctx->keys[k].key_state == KEY_DESTROYED &&
        (\forall integer b; 0 <= b < AES256_KEY_BYTES ==> ctx->keys[k].key[b] == 0))))
  );
*/
int32_t sdls_ep_key_destroy(sdls_ctx_t *ctx,
                            const uint8_t *data,
                            uint32_t data_len);

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires \valid(reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1));
  requires \valid(reply_len_out);
  requires \separated(ctx, reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1), reply_len_out);
  requires data_len > 0 ==>
    \separated(data + (0 .. data_len - 1),
               reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1),
               reply_len_out);
  terminates \true;
  exits \false;
  assigns reply_out[0 .. SDLS_EP_MAX_PDU_BYTES - 1], *reply_len_out;
  ensures *reply_len_out <= SDLS_EP_MAX_PDU_BYTES;
  ensures \result != SDLS_OK ==> *reply_len_out == 0;
  ensures \result == SDLS_OK ==> SDLS_EP_HDR_BYTES <= *reply_len_out <= SDLS_EP_MAX_PDU_BYTES;
*/
int32_t sdls_ep_key_inventory(const sdls_ctx_t *ctx,
                              const uint8_t *data,
                              uint32_t data_len,
                              uint8_t *reply_out,
                              uint32_t *reply_len_out);

/* ============================================================================
 * Security Association Management Procedures (SG_SA_MGMT = 0x01)
 * ============================================================================ */

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires data_len > 0 ==> \separated(ctx, data + (0 .. data_len - 1));
  terminates \true;
  exits \false;
  assigns ctx->sas[0 .. SDLS_MAX_SAS - 1],
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag;
  ensures SdlsCtxValid(ctx);
  ensures (data_len == 11 &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) < SDLS_MAX_SAS &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) == (integer)control_spi) ==>
    \result == SDLS_ERR_CONTROL_SA_LOCKED;
  ensures \result == SDLS_OK ==> (
    data_len == 11 &&
    (\let spi = (integer)\old(data[0]) * 256 + (integer)\old(data[1]);
     spi < SDLS_MAX_SAS &&
     spi != (integer)control_spi &&
     \old(ctx->sas[spi].sa_state) == SA_NONE &&
     ctx->sas[spi].sa_state == SA_UNKEYED &&
     ctx->sas[spi].lpid == tag_byte &&
     ctx->sas[spi].ekid == 0 &&
     ctx->sas[spi].arsn == 0)
  );
*/
int32_t sdls_ep_sa_create(sdls_ctx_t *ctx,
                          uint8_t tag_byte,
                          const uint8_t *data,
                          uint32_t data_len,
                          uint16_t control_spi);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires data_len > 0 ==> \separated(ctx, data + (0 .. data_len - 1));
  terminates \true;
  exits \false;
  assigns ctx->sas[0 .. SDLS_MAX_SAS - 1],
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag;
  ensures SdlsCtxValid(ctx);
  ensures (data_len == 16 &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) < SDLS_MAX_SAS &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) == (integer)control_spi) ==>
    \result == SDLS_ERR_CONTROL_SA_LOCKED;
  ensures \result == SDLS_OK ==> (
    data_len == 16 &&
    (\let spi = (integer)\old(data[0]) * 256 + (integer)\old(data[1]);
     spi < SDLS_MAX_SAS &&
     spi != (integer)control_spi &&
     \old(ctx->sas[spi].sa_state) == SA_UNKEYED &&
     ctx->sas[spi].sa_state == SA_KEYED &&
     ctx->sas[spi].lpid == tag_byte &&
     (\old(ctx->sas[spi].service_type) == SDLS_SVC_CLEAR ==>
       (ctx->sas[spi].ekid == 0 &&
        (\forall integer b; 0 <= b < SDLS_IV_PREFIX_BYTES ==> ctx->sas[spi].iv_prefix[b] == 0))) &&
     (\old(ctx->sas[spi].service_type) != SDLS_SVC_CLEAR ==>
       (ctx->sas[spi].ekid == (integer)\old(data[2]) * 256 + (integer)\old(data[3]) &&
        !SdlsSaIvPrefixIsKeyv{Here}(ctx, spi))))
  );
*/
int32_t sdls_ep_sa_rekey(sdls_ctx_t *ctx,
                         uint8_t tag_byte,
                         const uint8_t *data,
                         uint32_t data_len,
                         uint16_t control_spi);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires data_len > 0 ==> \separated(ctx, data + (0 .. data_len - 1));
  terminates \true;
  exits \false;
  assigns ctx->sas[0 .. SDLS_MAX_SAS - 1],
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag;
  ensures SdlsCtxValid(ctx);
  ensures SdlsUniqueActiveGvcid(ctx);
  ensures (data_len == 6 &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) < SDLS_MAX_SAS &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) == (integer)control_spi) ==>
    \result == SDLS_ERR_CONTROL_SA_LOCKED;
  ensures \result == SDLS_OK ==> (
    data_len == 6 &&
    (\let spi = (integer)\old(data[0]) * 256 + (integer)\old(data[1]);
     spi < SDLS_MAX_SAS &&
     spi != (integer)control_spi &&
     \old(ctx->sas[spi].sa_state) == SA_KEYED &&
     ctx->sas[spi].sa_state == SA_OPERATIONAL &&
     ctx->sas[spi].gvcid.dir == \old(ctx->sas[spi].gvcid.dir) &&
     ctx->sas[spi].lpid == tag_byte &&
     (\old(ctx->sas[spi].service_type) != SDLS_SVC_CLEAR ==>
       (ctx->keys[ctx->sas[spi].ekid].key_type == KEY_TYPE_SESSION &&
        ctx->keys[ctx->sas[spi].ekid].key_state == KEY_ACTIVE)))
  );
*/
int32_t sdls_ep_sa_start(sdls_ctx_t *ctx,
                         uint8_t tag_byte,
                         const uint8_t *data,
                         uint32_t data_len,
                         uint16_t control_spi);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires data_len > 0 ==> \separated(ctx, data + (0 .. data_len - 1));
  terminates \true;
  exits \false;
  assigns ctx->sas[0 .. SDLS_MAX_SAS - 1],
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag;
  ensures SdlsCtxValid(ctx);
  ensures (data_len == 2 &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) < SDLS_MAX_SAS &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) == (integer)control_spi) ==>
    \result == SDLS_ERR_CONTROL_SA_LOCKED;
  ensures \result == SDLS_OK ==> (
    data_len == 2 &&
    (\let spi = (integer)\old(data[0]) * 256 + (integer)\old(data[1]);
     spi < SDLS_MAX_SAS &&
     spi != (integer)control_spi &&
     \old(ctx->sas[spi].sa_state) == SA_OPERATIONAL &&
     ctx->sas[spi].sa_state == SA_KEYED &&
     ctx->sas[spi].lpid == tag_byte)
  );
*/
int32_t sdls_ep_sa_stop(sdls_ctx_t *ctx,
                        uint8_t tag_byte,
                        const uint8_t *data,
                        uint32_t data_len,
                        uint16_t control_spi);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires data_len > 0 ==> \separated(ctx, data + (0 .. data_len - 1));
  terminates \true;
  exits \false;
  assigns ctx->sas[0 .. SDLS_MAX_SAS - 1],
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag;
  ensures SdlsCtxValid(ctx);
  ensures (data_len == 2 &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) < SDLS_MAX_SAS &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) == (integer)control_spi) ==>
    \result == SDLS_ERR_CONTROL_SA_LOCKED;
  ensures \result == SDLS_OK ==> (
    data_len == 2 &&
    (\let spi = (integer)\old(data[0]) * 256 + (integer)\old(data[1]);
     spi < SDLS_MAX_SAS &&
     spi != (integer)control_spi &&
     \old(ctx->sas[spi].sa_state) == SA_KEYED &&
     ctx->sas[spi].sa_state == SA_EXPIRED &&
     ctx->sas[spi].ekid == 0 &&
     ctx->sas[spi].lpid == tag_byte &&
     (\forall integer b; 0 <= b < SDLS_IV_PREFIX_BYTES ==> ctx->sas[spi].iv_prefix[b] == 0))
  );
*/
int32_t sdls_ep_sa_expire(sdls_ctx_t *ctx,
                          uint8_t tag_byte,
                          const uint8_t *data,
                          uint32_t data_len,
                          uint16_t control_spi);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires data_len > 0 ==> \separated(ctx, data + (0 .. data_len - 1));
  terminates \true;
  exits \false;
  assigns ctx->sas[0 .. SDLS_MAX_SAS - 1],
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag;
  ensures SdlsCtxValid(ctx);
  ensures (data_len == 2 &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) < SDLS_MAX_SAS &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) == (integer)control_spi) ==>
    \result == SDLS_ERR_CONTROL_SA_LOCKED;
  ensures \result == SDLS_OK ==> (
    data_len == 2 &&
    (\let spi = (integer)\old(data[0]) * 256 + (integer)\old(data[1]);
     spi < SDLS_MAX_SAS &&
     spi != (integer)control_spi &&
     (\old(ctx->sas[spi].sa_state) == SA_UNKEYED ||
      \old(ctx->sas[spi].sa_state) == SA_EXPIRED) &&
     ctx->sas[spi].sa_state == SA_NONE &&
     ctx->sas[spi].lpid == tag_byte)
  );
*/
int32_t sdls_ep_sa_delete(sdls_ctx_t *ctx,
                          uint8_t tag_byte,
                          const uint8_t *data,
                          uint32_t data_len,
                          uint16_t control_spi);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires data_len > 0 ==> \separated(ctx, data + (0 .. data_len - 1));
  terminates \true;
  exits \false;
  assigns ctx->sas[0 .. SDLS_MAX_SAS - 1],
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag;
  ensures SdlsCtxValid(ctx);
  ensures (data_len == 6 &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) < SDLS_MAX_SAS &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) == (integer)control_spi) ==>
    \result == SDLS_ERR_CONTROL_SA_LOCKED;
  ensures \result == SDLS_OK ==> (
    data_len == 6 &&
    (\let spi = (integer)\old(data[0]) * 256 + (integer)\old(data[1]);
     \let new_arsn = (integer)\old(data[2]) * 16777216 +
                     (integer)\old(data[3]) * 65536 +
                     (integer)\old(data[4]) * 256 +
                     (integer)\old(data[5]);
     spi < SDLS_MAX_SAS &&
     spi != (integer)control_spi &&
     \old(ctx->sas[spi].sa_state) == SA_KEYED &&
     ctx->sas[spi].sa_state == SA_KEYED &&
     ctx->sas[spi].arsn == new_arsn &&
     ctx->sas[spi].arsn > \old(ctx->sas[spi].arsn) &&
     ctx->sas[spi].lpid == tag_byte)
  );
*/
int32_t sdls_ep_sa_set_arsn(sdls_ctx_t *ctx,
                            uint8_t tag_byte,
                            const uint8_t *data,
                            uint32_t data_len,
                            uint16_t control_spi);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires data_len > 0 ==> \separated(ctx, data + (0 .. data_len - 1));
  terminates \true;
  exits \false;
  assigns ctx->sas[0 .. SDLS_MAX_SAS - 1],
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag;
  ensures SdlsCtxValid(ctx);
  ensures (data_len == 4 &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) < SDLS_MAX_SAS &&
           ((integer)\old(data[0]) * 256 + (integer)\old(data[1])) == (integer)control_spi) ==>
    \result == SDLS_ERR_CONTROL_SA_LOCKED;
  ensures \result == SDLS_OK ==> (
    data_len == 4 &&
    (\let spi = (integer)\old(data[0]) * 256 + (integer)\old(data[1]);
     \let new_w = (integer)\old(data[2]) * 256 + (integer)\old(data[3]);
     spi < SDLS_MAX_SAS &&
     spi != (integer)control_spi &&
     \old(ctx->sas[spi].sa_state) != SA_NONE &&
     new_w <= SDLS_ARSNW_MAX &&
     ctx->sas[spi].arsnw == new_w &&
     ctx->sas[spi].lpid == tag_byte)
  );
*/
int32_t sdls_ep_sa_set_arsnw(sdls_ctx_t *ctx,
                             uint8_t tag_byte,
                             const uint8_t *data,
                             uint32_t data_len,
                             uint16_t control_spi);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires \valid(reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1));
  requires \valid(reply_len_out);
  requires \separated(ctx, reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1), reply_len_out);
  requires data_len > 0 ==>
    \separated(data + (0 .. data_len - 1),
               ctx,
               reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1),
               reply_len_out);
  terminates \true;
  exits \false;
  assigns ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag,
          reply_out[0 .. SDLS_EP_MAX_PDU_BYTES - 1],
          *reply_len_out;
  ensures SdlsCtxValid(ctx);
  ensures *reply_len_out <= SDLS_EP_MAX_PDU_BYTES;
  ensures \result != SDLS_OK ==> *reply_len_out == 0;
  ensures \result == SDLS_OK ==> *reply_len_out == 10;
*/
int32_t sdls_ep_sa_read_arsn(sdls_ctx_t *ctx,
                             const uint8_t *data,
                             uint32_t data_len,
                             uint8_t *reply_out,
                             uint32_t *reply_len_out);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires data_len <= SDLS_EP_MAX_PDU_BYTES;
  requires data_len > 0 ==> \valid_read(data + (0 .. data_len - 1));
  requires \valid(reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1));
  requires \valid(reply_len_out);
  requires \separated(ctx, reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1), reply_len_out);
  requires data_len > 0 ==>
    \separated(data + (0 .. data_len - 1),
               ctx,
               reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1),
               reply_len_out);
  terminates \true;
  exits \false;
  assigns ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag,
          reply_out[0 .. SDLS_EP_MAX_PDU_BYTES - 1],
          *reply_len_out;
  ensures SdlsCtxValid(ctx);
  ensures *reply_len_out <= SDLS_EP_MAX_PDU_BYTES;
  ensures \result != SDLS_OK ==> *reply_len_out == 0;
  ensures \result == SDLS_OK ==> *reply_len_out == 8;
*/
int32_t sdls_ep_sa_status(sdls_ctx_t *ctx,
                          const uint8_t *data,
                          uint32_t data_len,
                          uint8_t *reply_out,
                          uint32_t *reply_len_out);

/* ============================================================================
 * Security Monitoring & Control Procedures (SG_SEC_MON_CTRL = 0x03)
 * ============================================================================ */

/*@
  requires \valid(reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1));
  requires \valid(reply_len_out);
  requires \separated(reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1), reply_len_out);
  terminates \true;
  exits \false;
  assigns reply_out[0 .. SDLS_EP_HDR_BYTES - 1], *reply_len_out;
  ensures \result == SDLS_OK;
  ensures *reply_len_out == SDLS_EP_HDR_BYTES;
*/
int32_t sdls_ep_mc_ping(uint8_t *reply_out, uint32_t *reply_len_out);

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid(reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1));
  requires \valid(reply_len_out);
  requires \separated(ctx, reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1), reply_len_out);
  terminates \true;
  exits \false;
  assigns reply_out[0 .. 7], *reply_len_out;
  ensures \result == SDLS_OK;
  ensures *reply_len_out == 8;
*/
int32_t sdls_ep_mc_log_status(const sdls_ctx_t *ctx,
                              uint8_t *reply_out,
                              uint32_t *reply_len_out);

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid(reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1));
  requires \valid(reply_len_out);
  requires \separated(ctx, reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1), reply_len_out);
  terminates \true;
  exits \false;
  assigns reply_out[0 .. SDLS_EP_MAX_PDU_BYTES - 1], *reply_len_out;
  ensures \result == SDLS_OK;
  ensures *reply_len_out == SDLS_EP_HDR_BYTES + (integer)ctx->log_count * 7;
  ensures *reply_len_out <= SDLS_EP_MAX_PDU_BYTES;
*/
int32_t sdls_ep_mc_dump_log(const sdls_ctx_t *ctx,
                            uint8_t *reply_out,
                            uint32_t *reply_len_out);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid(reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1));
  requires \valid(reply_len_out);
  requires \separated(ctx, reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1), reply_len_out);
  terminates \true;
  exits \false;
  assigns ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          reply_out[0 .. 7],
          *reply_len_out;
  ensures SdlsCtxValid(ctx);
  ensures \result == SDLS_OK;
  ensures ctx->log_count == 0 && ctx->total_events == 0;
  ensures *reply_len_out == 8;
*/
int32_t sdls_ep_mc_erase_log(sdls_ctx_t *ctx,
                             uint8_t *reply_out,
                             uint32_t *reply_len_out);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid(reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1));
  requires \valid(reply_len_out);
  requires \separated(ctx, reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1), reply_len_out);
  terminates \true;
  exits \false;
  assigns ctx->self_test_ok, reply_out[0 .. 4], *reply_len_out;
  ensures SdlsCtxValid(ctx);
  ensures \result == SDLS_OK;
  ensures *reply_len_out == 5;
  ensures ctx->self_test_ok == SDLS_ST_OK || ctx->self_test_ok == SDLS_ST_NOK;
*/
int32_t sdls_ep_mc_self_test(sdls_ctx_t *ctx,
                             uint8_t *reply_out,
                             uint32_t *reply_len_out);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  terminates \true;
  exits \false;
  assigns ctx->alarm_flag;
  ensures SdlsCtxValid(ctx);
  ensures \result == SDLS_OK;
  ensures ctx->alarm_flag == 0;
*/
int32_t sdls_ep_mc_reset_alarm(sdls_ctx_t *ctx);

/* ============================================================================
 * Top-Level CCSDS 355.1-B-1 Extended Procedures Dispatcher
 * ============================================================================ */

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires pdu_len > 0 ==> \valid_read(pdu + (0 .. pdu_len - 1));
  requires \valid(reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1));
  requires \valid(reply_len_out);
  requires \separated(ctx, reply_out + (0 .. SDLS_EP_MAX_PDU_BYTES - 1), reply_len_out);
  requires pdu_len > 0 ==>
    \separated(pdu + (0 .. pdu_len - 1),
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
int32_t sdls_ep_dispatch(sdls_ctx_t *ctx,
                         const uint8_t *pdu,
                         uint32_t pdu_len,
                         uint16_t control_spi,
                         uint8_t *reply_out,
                         uint32_t *reply_len_out);

#endif /* SDLS_EP_SPEC_H */
