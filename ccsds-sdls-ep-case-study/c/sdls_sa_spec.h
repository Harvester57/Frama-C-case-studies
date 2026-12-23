/*
 * sdls_sa_spec.h -- Closed, axiom-free ACSL specification and verified ISO C99
 * API for Layer 1: CCSDS 355.0-B-2 / 355.1-B-1 Security Association (SA)
 * database, Key Ring invariants, anti-replay window arithmetic, event logging,
 * nonce derivation, and context initialization/zeroization.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero bitfields, zero ACSL axioms, zero nested C comments inside ACSL blocks.
 */
#ifndef SDLS_SA_SPEC_H
#define SDLS_SA_SPEC_H

#include "sdls_ep_types.h"

/*@
  // CCSDS 232.0-B-4 / 132.0-B-3 Global Virtual Channel ID (GVCID) validity
  predicate SdlsGvcidValid(sdls_gvcid_t g) =
    g.tfvn == 0 &&
    g.scid <= 0x3FF &&
    ((g.dir == SDLS_DIR_TC && g.vcid <= 63) ||
     (g.dir == SDLS_DIR_TM && g.vcid <= 7));

  predicate SdlsGvcidEq(sdls_gvcid_t a, sdls_gvcid_t b) =
    a.dir == b.dir &&
    a.tfvn == b.tfvn &&
    a.scid == b.scid &&
    a.vcid == b.vcid;

  // CCSDS 355.0-B-2 Security Association slot invariant
  predicate SdlsSaValid(sdls_sa_t sa, integer idx) =
    sa.spi == idx &&
    sa.sa_state <= SA_EXPIRED &&
    sa.service_type <= SDLS_SVC_AEAD &&
    sa.ekid < SDLS_MAX_KEYS &&
    sa.arsnw <= SDLS_ARSNW_MAX &&
    SdlsGvcidValid(sa.gvcid);

  // CCSDS 355.1-B-1 Key Ring slot invariant (0..3 MASTER, 4..31 SESSION)
  predicate SdlsKeyValid(sdls_key_entry_t k, integer idx) =
    k.kid == idx &&
    k.key_state <= KEY_EMPTY &&
    k.key_type == (idx < SDLS_MASTER_KEY_COUNT ? KEY_TYPE_MASTER : KEY_TYPE_SESSION);

  // Pointer-field slot invariants (logically identical to SdlsSaValid / SdlsKeyValid
  // without struct-by-value loads, enabling O(1) Qed frame preservation in WP)
  predicate SdlsSaSlotValid{L}(sdls_ctx_t *ctx, integer idx) =
    ctx->sas[idx].spi == idx &&
    ctx->sas[idx].sa_state <= SA_EXPIRED &&
    ctx->sas[idx].service_type <= SDLS_SVC_AEAD &&
    ctx->sas[idx].ekid < SDLS_MAX_KEYS &&
    ctx->sas[idx].arsnw <= SDLS_ARSNW_MAX &&
    ctx->sas[idx].gvcid.tfvn == 0 &&
    ctx->sas[idx].gvcid.scid <= 0x3FF &&
    ((ctx->sas[idx].gvcid.dir == SDLS_DIR_TC && ctx->sas[idx].gvcid.vcid <= 63) ||
     (ctx->sas[idx].gvcid.dir == SDLS_DIR_TM && ctx->sas[idx].gvcid.vcid <= 7));

  predicate SdlsKeySlotValid{L}(sdls_ctx_t *ctx, integer idx) =
    ctx->keys[idx].kid == idx &&
    ctx->keys[idx].key_state <= KEY_EMPTY &&
    ctx->keys[idx].key_type ==
      (idx < SDLS_MASTER_KEY_COUNT ? KEY_TYPE_MASTER : KEY_TYPE_SESSION);

  // Bijective 64-bit big-endian encoding of an 8-byte IV prefix (quantifier-free)
  logic integer SdlsIvPrefixU64{L}(uint8_t *iv) =
    (integer)iv[0] * 72057594037927936 +
    (integer)iv[1] * 281474976710656 +
    (integer)iv[2] * 1099511627776 +
    (integer)iv[3] * 4294967296 +
    (integer)iv[4] * 16777216 +
    (integer)iv[5] * 65536 +
    (integer)iv[6] * 256 +
    (integer)iv[7];

  logic integer SdlsSaIvPrefixU64{L}(sdls_ctx_t *ctx, integer i) =
    (integer)ctx->sas[i].iv_prefix[0] * 72057594037927936 +
    (integer)ctx->sas[i].iv_prefix[1] * 281474976710656 +
    (integer)ctx->sas[i].iv_prefix[2] * 1099511627776 +
    (integer)ctx->sas[i].iv_prefix[3] * 4294967296 +
    (integer)ctx->sas[i].iv_prefix[4] * 16777216 +
    (integer)ctx->sas[i].iv_prefix[5] * 65536 +
    (integer)ctx->sas[i].iv_prefix[6] * 256 +
    (integer)ctx->sas[i].iv_prefix[7];

  // Reserved KeyVerification 8-byte prefix 0xFFFE000000000000 as exact integer
  logic integer SdlsKeyvPrefixU64 =
    (integer)SDLS_KEYV_IV_PREFIX_B0 * 72057594037927936 +
    (integer)SDLS_KEYV_IV_PREFIX_B1 * 281474976710656 +
    (integer)SDLS_KEYV_IV_PREFIX_B2 * 1099511627776 +
    (integer)SDLS_KEYV_IV_PREFIX_B3 * 4294967296 +
    (integer)SDLS_KEYV_IV_PREFIX_B4 * 16777216 +
    (integer)SDLS_KEYV_IV_PREFIX_B5 * 65536 +
    (integer)SDLS_KEYV_IV_PREFIX_B6 * 256 +
    (integer)SDLS_KEYV_IV_PREFIX_B7;

  predicate SdlsIvPrefixIsKeyv{L}(uint8_t *iv) =
    SdlsIvPrefixU64{L}(iv) == SdlsKeyvPrefixU64;

  predicate SdlsIvPrefixEq{L}(uint8_t *a, uint8_t *b) =
    SdlsIvPrefixU64{L}(a) == SdlsIvPrefixU64{L}(b);

  predicate SdlsSaIvPrefixIsKeyv{L}(sdls_ctx_t *ctx, integer i) =
    SdlsSaIvPrefixU64{L}(ctx, i) == SdlsKeyvPrefixU64;

  predicate SdlsSaIvPrefixEq{L}(sdls_ctx_t *ctx, integer i, integer j) =
    SdlsSaIvPrefixU64{L}(ctx, i) == SdlsSaIvPrefixU64{L}(ctx, j);

  predicate SdlsSaIvPrefixEqBuf{L}(sdls_ctx_t *ctx, integer i, uint8_t *buf) =
    SdlsSaIvPrefixU64{L}(ctx, i) == SdlsIvPrefixU64{L}(buf);

  // Framing helpers for O(1) Mint_0 invariance across separated byte-buffer writes
  predicate SdlsSasNonArsnUnchanged{L1, L2}(sdls_ctx_t *ctx) =
    \forall integer i; 0 <= i < SDLS_MAX_SAS ==>
      \at(ctx->sas[i].spi, L2)          == \at(ctx->sas[i].spi, L1) &&
      \at(ctx->sas[i].sa_state, L2)     == \at(ctx->sas[i].sa_state, L1) &&
      \at(ctx->sas[i].service_type, L2) == \at(ctx->sas[i].service_type, L1) &&
      \at(ctx->sas[i].ekid, L2)         == \at(ctx->sas[i].ekid, L1) &&
      \at(ctx->sas[i].arsnw, L2)        == \at(ctx->sas[i].arsnw, L1) &&
      \at(ctx->sas[i].gvcid.dir, L2)    == \at(ctx->sas[i].gvcid.dir, L1) &&
      \at(ctx->sas[i].gvcid.tfvn, L2)   == \at(ctx->sas[i].gvcid.tfvn, L1) &&
      \at(ctx->sas[i].gvcid.scid, L2)   == \at(ctx->sas[i].gvcid.scid, L1) &&
      \at(ctx->sas[i].gvcid.vcid, L2)   == \at(ctx->sas[i].gvcid.vcid, L1) &&
      SdlsSaIvPrefixU64{L2}(ctx, i)     == SdlsSaIvPrefixU64{L1}(ctx, i);

  predicate SdlsKeyMetaUnchanged{L1, L2}(sdls_ctx_t *ctx) =
    \forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
      \at(ctx->keys[k].kid, L2)       == \at(ctx->keys[k].kid, L1) &&
      \at(ctx->keys[k].key_type, L2)  == \at(ctx->keys[k].key_type, L1) &&
      \at(ctx->keys[k].key_state, L2) == \at(ctx->keys[k].key_state, L1);

  // At most one SA_OPERATIONAL SA may be bound to any given GVCID
  predicate SdlsUniqueActiveGvcid{L}(sdls_ctx_t *ctx) =
    \forall integer i, j;
      0 <= i < SDLS_MAX_SAS && 0 <= j < SDLS_MAX_SAS && i != j &&
      ctx->sas[i].sa_state == SA_OPERATIONAL &&
      ctx->sas[j].sa_state == SA_OPERATIONAL ==>
        !(ctx->sas[i].gvcid.dir  == ctx->sas[j].gvcid.dir  &&
          ctx->sas[i].gvcid.tfvn == ctx->sas[j].gvcid.tfvn &&
          ctx->sas[i].gvcid.scid == ctx->sas[j].gvcid.scid &&
          ctx->sas[i].gvcid.vcid == ctx->sas[j].gvcid.vcid);

  // Every SA_OPERATIONAL non-CLEAR SA binds an ACTIVE SESSION key;
  // every SA_KEYED non-CLEAR SA binds a PREACTIVE or ACTIVE SESSION key.
  predicate SdlsSaKeysValid{L}(sdls_ctx_t *ctx) =
    \forall integer i; 0 <= i < SDLS_MAX_SAS ==>
      ((ctx->sas[i].sa_state == SA_OPERATIONAL &&
        ctx->sas[i].service_type != SDLS_SVC_CLEAR) ==>
         (ctx->keys[ctx->sas[i].ekid].key_type == KEY_TYPE_SESSION &&
          ctx->keys[ctx->sas[i].ekid].key_state == KEY_ACTIVE)) &&
      ((ctx->sas[i].sa_state == SA_KEYED &&
        ctx->sas[i].service_type != SDLS_SVC_CLEAR) ==>
         (ctx->keys[ctx->sas[i].ekid].key_type == KEY_TYPE_SESSION &&
          ctx->keys[ctx->sas[i].ekid].key_state <= KEY_ACTIVE));

  // Keyed/Operational non-CLEAR SAs never use the reserved KeyV IV prefix
  predicate SdlsSaNoReservedKeyvPrefix{L}(sdls_ctx_t *ctx) =
    \forall integer i;
      0 <= i < SDLS_MAX_SAS &&
      SA_KEYED <= ctx->sas[i].sa_state <= SA_OPERATIONAL &&
      ctx->sas[i].service_type != SDLS_SVC_CLEAR ==>
        SdlsSaIvPrefixU64{L}(ctx, i) != SdlsKeyvPrefixU64;

  // Distinct Keyed/Operational non-CLEAR SAs never share (ekid, iv_prefix)
  predicate SdlsUniqueKeyIvPrefix{L}(sdls_ctx_t *ctx) =
    \forall integer i, j;
      0 <= i < SDLS_MAX_SAS && 0 <= j < SDLS_MAX_SAS && i != j &&
      SA_KEYED <= ctx->sas[i].sa_state <= SA_OPERATIONAL &&
      SA_KEYED <= ctx->sas[j].sa_state <= SA_OPERATIONAL &&
      ctx->sas[i].service_type != SDLS_SVC_CLEAR &&
      ctx->sas[j].service_type != SDLS_SVC_CLEAR &&
      ctx->sas[i].ekid == ctx->sas[j].ekid ==>
        SdlsSaIvPrefixU64{L}(ctx, i) != SdlsSaIvPrefixU64{L}(ctx, j);

  // Top-level SDLS-EP context invariant
  predicate SdlsCtxValid{L}(sdls_ctx_t *ctx) =
    (\forall integer i; 0 <= i < SDLS_MAX_SAS ==> SdlsSaSlotValid{L}(ctx, i)) &&
    (\forall integer i; 0 <= i < SDLS_MAX_KEYS ==> SdlsKeySlotValid{L}(ctx, i)) &&
    ctx->log_count <= SDLS_MAX_LOG_ENTRIES &&
    ctx->alarm_flag <= 1 &&
    (ctx->self_test_ok == SDLS_ST_OK || ctx->self_test_ok == SDLS_ST_NOK) &&
    SdlsUniqueActiveGvcid{L}(ctx) &&
    SdlsSaKeysValid{L}(ctx) &&
    SdlsSaNoReservedKeyvPrefix{L}(ctx) &&
    SdlsUniqueKeyIvPrefix{L}(ctx);

  // True iff key `kid` is referenced by an operational non-CLEAR SA
  predicate SdlsKeyInUseOperational{L}(sdls_ctx_t *ctx, integer kid) =
    \exists integer i;
      0 <= i < SDLS_MAX_SAS &&
      ctx->sas[i].sa_state == SA_OPERATIONAL &&
      ctx->sas[i].service_type != SDLS_SVC_CLEAR &&
      ctx->sas[i].ekid == kid;

  // True iff key `kid` is referenced by a KEYED or OPERATIONAL non-CLEAR SA
  predicate SdlsKeyInUse{L}(sdls_ctx_t *ctx, integer kid) =
    \exists integer i;
      0 <= i < SDLS_MAX_SAS &&
      SA_KEYED <= ctx->sas[i].sa_state <= SA_OPERATIONAL &&
      ctx->sas[i].service_type != SDLS_SVC_CLEAR &&
      ctx->sas[i].ekid == kid;

  // Wrap-safe mod-2^32 ARSN forward distance: (rx_arsn - last_arsn) mod 2^32
  logic integer SdlsArsnDelta(uint32_t last_arsn, uint32_t rx_arsn) =
    (rx_arsn >= last_arsn)
      ? ((integer)rx_arsn - (integer)last_arsn)
      : (4294967296 + (integer)rx_arsn - (integer)last_arsn);

  // Anti-replay acceptance predicate (arsnw == 0 disables window check)
  predicate SdlsArsnInWindow(uint32_t last_arsn, uint32_t rx_arsn, uint16_t arsnw) =
    arsnw == 0 ||
    (1 <= SdlsArsnDelta(last_arsn, rx_arsn) <= (integer)arsnw);

  // GCM authentication tag length (16B for AEAD/AUTH, 0B for CLEAR/ENC)
  logic integer SdlsTagLen(uint8_t svc) =
    (svc == SDLS_SVC_AEAD || svc == SDLS_SVC_AUTH) ? SDLS_GCM_TAG_BYTES : 0;

  // 12-byte SP 800-38D nonce byte at index idx: iv_prefix[0..7] || BE32(arsn)
  logic uint8_t SdlsNonceByte{L}(uint8_t *iv_prefix, uint32_t arsn, integer idx) =
    (idx < 0 || idx >= SDLS_GCM_IV_BYTES) ? (uint8_t)0 :
    (idx < 8)   ? iv_prefix[idx] :
    (idx == 8)  ? (uint8_t)((arsn >> 24U) & 0xFFU) :
    (idx == 9)  ? (uint8_t)((arsn >> 16U) & 0xFFU) :
    (idx == 10) ? (uint8_t)((arsn >>  8U) & 0xFFU) :
                  (uint8_t)( arsn         & 0xFFU);
*/

/* ============================================================================
 * Public Verified C99 API Contracts (Layer 1)
 * ============================================================================ */

/*@
  requires \valid(ctx);
  terminates \true;
  exits \false;
  assigns *ctx;
  ensures SdlsCtxValid(ctx);
  ensures \forall integer i; 0 <= i < SDLS_MAX_SAS ==>
    (ctx->sas[i].spi == i &&
     ctx->sas[i].sa_state == SA_NONE &&
     ctx->sas[i].service_type == SDLS_SVC_CLEAR &&
     ctx->sas[i].lpid == 0 &&
     ctx->sas[i].ekid == 0 &&
     ctx->sas[i].arsn == 0 &&
     ctx->sas[i].arsnw == 0 &&
     (\forall integer b; 0 <= b < SDLS_IV_PREFIX_BYTES ==> ctx->sas[i].iv_prefix[b] == 0));
  ensures \forall integer i; 0 <= i < SDLS_MAX_KEYS ==>
    (ctx->keys[i].kid == i &&
     ctx->keys[i].key_state == KEY_EMPTY &&
     ctx->keys[i].key_type == (i < SDLS_MASTER_KEY_COUNT ? KEY_TYPE_MASTER : KEY_TYPE_SESSION) &&
     (\forall integer b; 0 <= b < AES256_KEY_BYTES ==> ctx->keys[i].key[b] == 0));
  ensures ctx->log_count == 0 &&
          ctx->total_events == 0 &&
          ctx->verify_ctr == 0 &&
          ctx->alarm_flag == 0 &&
          ctx->self_test_ok == SDLS_ST_OK;
*/
void sdls_ctx_init(sdls_ctx_t *ctx);

/*@
  requires \valid(ctx);
  terminates \true;
  exits \false;
  assigns *ctx;
  ensures SdlsCtxValid(ctx);
  ensures \forall integer i; 0 <= i < SDLS_MAX_SAS ==>
    (ctx->sas[i].sa_state == SA_NONE &&
     (\forall integer b; 0 <= b < SDLS_IV_PREFIX_BYTES ==> ctx->sas[i].iv_prefix[b] == 0));
  ensures \forall integer i; 0 <= i < SDLS_MAX_KEYS ==>
    (ctx->keys[i].key_state == KEY_EMPTY &&
     (\forall integer b; 0 <= b < AES256_KEY_BYTES ==> ctx->keys[i].key[b] == 0));
  ensures ctx->log_count == 0 &&
          ctx->total_events == 0 &&
          ctx->verify_ctr == 0 &&
          ctx->alarm_flag == 0 &&
          ctx->self_test_ok == SDLS_ST_OK;
*/
void sdls_ctx_zeroize(sdls_ctx_t *ctx);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  terminates \true;
  exits \false;
  assigns ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag;
  ensures SdlsCtxValid(ctx);
  ensures ctx->total_events == (uint16_t)((\old(ctx->total_events) + 1) % 65536);
  ensures \old(ctx->log_count) < SDLS_MAX_LOG_ENTRIES ==>
    (ctx->log_count == \old(ctx->log_count) + 1 &&
     ctx->log[\old(ctx->log_count)].event_id == event_id &&
     ctx->log[\old(ctx->log_count)].spi_or_kid == spi_or_kid &&
     ctx->log[\old(ctx->log_count)].error_code == error_code);
  ensures \old(ctx->log_count) == SDLS_MAX_LOG_ENTRIES ==>
    ctx->log_count == SDLS_MAX_LOG_ENTRIES;
  ensures raise_alarm != 0 ==> ctx->alarm_flag == 1;
  ensures raise_alarm == 0 ==> ctx->alarm_flag == \old(ctx->alarm_flag);
  ensures \forall integer i; 0 <= i < SDLS_MAX_SAS ==>
    ctx->sas[i].arsn == \old(ctx->sas[i].arsn);
  ensures \forall integer k; 0 <= k < SDLS_MAX_KEYS ==>
    (ctx->keys[k].kid == \old(ctx->keys[k].kid) &&
     ctx->keys[k].key_state == \old(ctx->keys[k].key_state) &&
     ctx->keys[k].key_type == \old(ctx->keys[k].key_type) &&
     (\forall integer b; 0 <= b < AES256_KEY_BYTES ==>
       ctx->keys[k].key[b] == \old(ctx->keys[k].key[b])));
*/
void sdls_ctx_log_event(sdls_ctx_t *ctx,
                        uint8_t event_id,
                        uint16_t spi_or_kid,
                        int32_t error_code,
                        uint8_t raise_alarm);

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == SDLS_OK || \result == SDLS_ERR_REPLAY;
  ensures \result == SDLS_OK <==> SdlsArsnInWindow(last_arsn, rx_arsn, arsnw);
  ensures arsnw == 0 ==> \result == SDLS_OK;
  ensures (arsnw > 0 && rx_arsn == last_arsn) ==> \result == SDLS_ERR_REPLAY;
*/
int32_t sdls_arsn_check_window(uint32_t last_arsn,
                               uint32_t rx_arsn,
                               uint16_t arsnw);

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures (spi < SDLS_MAX_SAS && ctx->sas[spi].sa_state != SA_NONE) ==>
    \result == (int32_t)spi;
  ensures (spi >= SDLS_MAX_SAS || ctx->sas[spi].sa_state == SA_NONE) ==>
    \result == SDLS_ERR_SA_NOT_FOUND;
  ensures \result == SDLS_ERR_SA_NOT_FOUND ||
    (0 <= \result < SDLS_MAX_SAS && \result == (int32_t)spi &&
     ctx->sas[\result].sa_state != SA_NONE);
*/
int32_t sdls_sa_find_by_spi(const sdls_ctx_t *ctx, uint16_t spi);

/*@
  requires \valid_read(ctx);
  requires \valid_read(gvcid);
  requires SdlsCtxValid(ctx);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == SDLS_ERR_SA_NOT_FOUND ||
    (0 <= \result < SDLS_MAX_SAS &&
     ctx->sas[\result].sa_state == SA_OPERATIONAL &&
     SdlsGvcidEq(ctx->sas[\result].gvcid, *gvcid));
  ensures \result == SDLS_ERR_SA_NOT_FOUND <==>
    (\forall integer i; 0 <= i < SDLS_MAX_SAS ==>
      !(ctx->sas[i].sa_state == SA_OPERATIONAL &&
        SdlsGvcidEq(ctx->sas[i].gvcid, *gvcid)));
*/
int32_t sdls_sa_find_active_gvcid(const sdls_ctx_t *ctx,
                                  const sdls_gvcid_t *gvcid);

/*@
  requires \valid(ctx);
  requires \valid_read(key + (0 .. AES256_KEY_BYTES - 1));
  requires \separated(ctx, key + (0 .. AES256_KEY_BYTES - 1));
  requires SdlsCtxValid(ctx);
  terminates \true;
  exits \false;
  assigns ctx->keys[(mkid < SDLS_MASTER_KEY_COUNT) ? (integer)mkid : 0 ..
                    (mkid < SDLS_MASTER_KEY_COUNT) ? (integer)mkid : -1];
  ensures SdlsCtxValid(ctx);
  ensures mkid >= SDLS_MAX_KEYS ==> \result == SDLS_ERR_KEY_NOT_FOUND;
  ensures (SDLS_MASTER_KEY_COUNT <= mkid < SDLS_MAX_KEYS) ==>
    \result == SDLS_ERR_KEY_TYPE;
  ensures mkid < SDLS_MASTER_KEY_COUNT ==>
    (\result == SDLS_OK &&
     ctx->keys[mkid].kid == mkid &&
     ctx->keys[mkid].key_type == KEY_TYPE_MASTER &&
     ctx->keys[mkid].key_state == KEY_ACTIVE &&
     (\forall integer i; 0 <= i < AES256_KEY_BYTES ==>
       ctx->keys[mkid].key[i] == \old(key[i])));
*/
int32_t sdls_key_provision_master(sdls_ctx_t *ctx,
                                  uint16_t mkid,
                                  const uint8_t key[AES256_KEY_BYTES]);

/*@
  requires \valid_read(iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1));
  requires \valid(nonce + (0 .. SDLS_GCM_IV_BYTES - 1));
  requires \separated(iv_prefix + (0 .. SDLS_IV_PREFIX_BYTES - 1),
                      nonce + (0 .. SDLS_GCM_IV_BYTES - 1));
  terminates \true;
  exits \false;
  assigns nonce[0 .. SDLS_GCM_IV_BYTES - 1];
  ensures nonce[0]  == iv_prefix[0];
  ensures nonce[1]  == iv_prefix[1];
  ensures nonce[2]  == iv_prefix[2];
  ensures nonce[3]  == iv_prefix[3];
  ensures nonce[4]  == iv_prefix[4];
  ensures nonce[5]  == iv_prefix[5];
  ensures nonce[6]  == iv_prefix[6];
  ensures nonce[7]  == iv_prefix[7];
  ensures \forall integer i; 0 <= i < SDLS_IV_PREFIX_BYTES ==>
    nonce[i] == iv_prefix[i];
  ensures nonce[8]  == (uint8_t)((arsn >> 24U) & 0xFFU);
  ensures nonce[9]  == (uint8_t)((arsn >> 16U) & 0xFFU);
  ensures nonce[10] == (uint8_t)((arsn >>  8U) & 0xFFU);
  ensures nonce[11] == (uint8_t)( arsn         & 0xFFU);
  ensures \forall integer i; 0 <= i < SDLS_GCM_IV_BYTES ==>
    nonce[i] == SdlsNonceByte{Pre}(iv_prefix, arsn, i);
*/
void sdls_build_nonce(const uint8_t iv_prefix[SDLS_IV_PREFIX_BYTES],
                      uint32_t arsn,
                      uint8_t nonce[SDLS_GCM_IV_BYTES]);

#endif /* SDLS_SA_SPEC_H */
