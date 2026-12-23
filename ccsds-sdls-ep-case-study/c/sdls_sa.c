/*
 * sdls_sa.c -- Clean-room verified ISO C99 implementation of Layer 1:
 * CCSDS 355.0-B-2 / 355.1-B-1 SA database, Key Ring management, wrap-safe
 * anti-replay window check, event logging, nonce construction, and context
 * initialization/zeroization.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero bitfields, zero signed-shift UB.
 */
#include "sdls_sa_spec.h"

void sdls_ctx_init(sdls_ctx_t *ctx) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= SDLS_MAX_SAS;
    loop invariant \forall integer k; 0 <= k < i ==> ctx->sas[k].spi == k;
    loop invariant \forall integer k; 0 <= k < i ==> ctx->sas[k].sa_state == SA_NONE;
    loop invariant \forall integer k; 0 <= k < i ==> ctx->sas[k].service_type == SDLS_SVC_CLEAR;
    loop invariant \forall integer k; 0 <= k < i ==> ctx->sas[k].lpid == 0;
    loop invariant \forall integer k; 0 <= k < i ==> ctx->sas[k].ekid == 0;
    loop invariant \forall integer k; 0 <= k < i ==> ctx->sas[k].arsn == 0;
    loop invariant \forall integer k; 0 <= k < i ==> ctx->sas[k].arsnw == 0;
    loop invariant \forall integer k; 0 <= k < i ==> ctx->sas[k].gvcid.dir == SDLS_DIR_TC;
    loop invariant \forall integer k; 0 <= k < i ==> ctx->sas[k].gvcid.tfvn == 0;
    loop invariant \forall integer k; 0 <= k < i ==> ctx->sas[k].gvcid.scid == 0;
    loop invariant \forall integer k; 0 <= k < i ==> ctx->sas[k].gvcid.vcid == 0;
    loop invariant \forall integer k, b;
      0 <= k < i && 0 <= b < SDLS_IV_PREFIX_BYTES ==> ctx->sas[k].iv_prefix[b] == 0;
    loop assigns i, ctx->sas[0 .. SDLS_MAX_SAS - 1];
    loop variant SDLS_MAX_SAS - i;
  */
  for (i = 0U; i < SDLS_MAX_SAS; i++) {
    ctx->sas[i].spi = (uint16_t)i;
    ctx->sas[i].sa_state = SA_NONE;
    ctx->sas[i].service_type = SDLS_SVC_CLEAR;
    ctx->sas[i].lpid = 0U;
    ctx->sas[i].ekid = 0U;
    ctx->sas[i].gvcid.dir = SDLS_DIR_TC;
    ctx->sas[i].gvcid.tfvn = 0U;
    ctx->sas[i].gvcid.scid = 0U;
    ctx->sas[i].gvcid.vcid = 0U;
    ctx->sas[i].iv_prefix[0] = 0U;
    ctx->sas[i].iv_prefix[1] = 0U;
    ctx->sas[i].iv_prefix[2] = 0U;
    ctx->sas[i].iv_prefix[3] = 0U;
    ctx->sas[i].iv_prefix[4] = 0U;
    ctx->sas[i].iv_prefix[5] = 0U;
    ctx->sas[i].iv_prefix[6] = 0U;
    ctx->sas[i].iv_prefix[7] = 0U;
    ctx->sas[i].arsn = 0U;
    ctx->sas[i].arsnw = 0U;
  }

  /*@
    loop invariant 0 <= i <= SDLS_MAX_KEYS;
    loop invariant \forall integer k; 0 <= k < i ==> ctx->keys[k].kid == k;
    loop invariant \forall integer k; 0 <= k < i ==> ctx->keys[k].key_state == KEY_EMPTY;
    loop invariant \forall integer k; 0 <= k < i ==>
      ctx->keys[k].key_type == (k < SDLS_MASTER_KEY_COUNT ? KEY_TYPE_MASTER : KEY_TYPE_SESSION);
    loop invariant \forall integer k, b;
      0 <= k < i && 0 <= b < AES256_KEY_BYTES ==> ctx->keys[k].key[b] == 0;
    loop assigns i, ctx->keys[0 .. SDLS_MAX_KEYS - 1];
    loop variant SDLS_MAX_KEYS - i;
  */
  for (i = 0U; i < SDLS_MAX_KEYS; i++) {
    uint32_t b;
    ctx->keys[i].kid = (uint16_t)i;
    ctx->keys[i].key_state = KEY_EMPTY;
    if (i < SDLS_MASTER_KEY_COUNT) {
      ctx->keys[i].key_type = KEY_TYPE_MASTER;
    } else {
      ctx->keys[i].key_type = KEY_TYPE_SESSION;
    }
    /*@
      loop invariant 0 <= b <= AES256_KEY_BYTES;
      loop invariant \forall integer k, j;
        0 <= k < i && 0 <= j < AES256_KEY_BYTES ==> ctx->keys[k].key[j] == 0;
      loop invariant \forall integer j; 0 <= j < b ==>
        ctx->keys[i].key[j] == 0;
      loop assigns b, ctx->keys[i].key[0 .. AES256_KEY_BYTES - 1];
      loop variant AES256_KEY_BYTES - b;
    */
    for (b = 0U; b < AES256_KEY_BYTES; b++) {
      ctx->keys[i].key[b] = 0U;
    }
  }

  /*@
    loop invariant 0 <= i <= SDLS_MAX_LOG_ENTRIES;
    loop assigns i, ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1];
    loop variant SDLS_MAX_LOG_ENTRIES - i;
  */
  for (i = 0U; i < SDLS_MAX_LOG_ENTRIES; i++) {
    ctx->log[i].event_id = 0U;
    ctx->log[i].spi_or_kid = 0U;
    ctx->log[i].error_code = 0;
  }

  ctx->log_count = 0U;
  ctx->total_events = 0U;
  ctx->verify_ctr = 0U;
  ctx->alarm_flag = 0U;
  ctx->self_test_ok = SDLS_ST_OK;
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> ctx->sas[k].sa_state == SA_NONE; */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

void sdls_ctx_zeroize(sdls_ctx_t *ctx) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= SDLS_MAX_KEYS;
    loop assigns i, ctx->keys[0 .. SDLS_MAX_KEYS - 1];
    loop variant SDLS_MAX_KEYS - i;
  */
  for (i = 0U; i < SDLS_MAX_KEYS; i++) {
    aes256_secure_zero(ctx->keys[i].key, AES256_KEY_BYTES);
  }

  /*@
    loop invariant 0 <= i <= SDLS_MAX_SAS;
    loop assigns i, ctx->sas[0 .. SDLS_MAX_SAS - 1];
    loop variant SDLS_MAX_SAS - i;
  */
  for (i = 0U; i < SDLS_MAX_SAS; i++) {
    aes256_secure_zero(ctx->sas[i].iv_prefix, SDLS_IV_PREFIX_BYTES);
  }

  sdls_ctx_init(ctx);
}

void sdls_ctx_log_event(sdls_ctx_t *ctx,
                        uint8_t event_id,
                        uint16_t spi_or_kid,
                        int32_t error_code,
                        uint8_t raise_alarm) {
  if (ctx->total_events == 0xFFFFU) {
    ctx->total_events = 0U;
  } else {
    ctx->total_events = (uint16_t)(ctx->total_events + 1U);
  }

  if (ctx->log_count < SDLS_MAX_LOG_ENTRIES) {
    uint16_t idx = ctx->log_count;
    ctx->log[idx].event_id = event_id;
    ctx->log[idx].spi_or_kid = spi_or_kid;
    ctx->log[idx].error_code = error_code;
    ctx->log_count = (uint16_t)(idx + 1U);
  }

  if (raise_alarm != 0U) {
    ctx->alarm_flag = 1U;
  }

  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer i; 0 <= i < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, i); */
  /*@ assert \forall integer i; 0 <= i < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, i); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

int32_t sdls_arsn_check_window(uint32_t last_arsn,
                               uint32_t rx_arsn,
                               uint16_t arsnw) {
  uint32_t delta;

  if (arsnw == 0U) {
    return SDLS_OK;
  }

  delta = (uint32_t)(rx_arsn - last_arsn);
  if (delta == 0U) {
    return SDLS_ERR_REPLAY;
  }
  if (delta > (uint32_t)arsnw) {
    return SDLS_ERR_REPLAY;
  }
  return SDLS_OK;
}

int32_t sdls_sa_find_by_spi(const sdls_ctx_t *ctx, uint16_t spi) {
  if (spi >= SDLS_MAX_SAS) {
    return SDLS_ERR_SA_NOT_FOUND;
  }
  if (ctx->sas[spi].sa_state == SA_NONE) {
    return SDLS_ERR_SA_NOT_FOUND;
  }
  return (int32_t)spi;
}

int32_t sdls_sa_find_active_gvcid(const sdls_ctx_t *ctx,
                                  const sdls_gvcid_t *gvcid) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= SDLS_MAX_SAS;
    loop invariant \forall integer k; 0 <= k < i ==>
      !(ctx->sas[k].sa_state == SA_OPERATIONAL &&
        SdlsGvcidEq(ctx->sas[k].gvcid, *gvcid));
    loop assigns i;
    loop variant SDLS_MAX_SAS - i;
  */
  for (i = 0U; i < SDLS_MAX_SAS; i++) {
    if (ctx->sas[i].sa_state == SA_OPERATIONAL) {
      if (ctx->sas[i].gvcid.dir == gvcid->dir) {
        if (ctx->sas[i].gvcid.tfvn == gvcid->tfvn) {
          if (ctx->sas[i].gvcid.scid == gvcid->scid) {
            if (ctx->sas[i].gvcid.vcid == gvcid->vcid) {
              return (int32_t)i;
            }
          }
        }
      }
    }
  }
  return SDLS_ERR_SA_NOT_FOUND;
}

int32_t sdls_key_provision_master(sdls_ctx_t *ctx,
                                  uint16_t mkid,
                                  const uint8_t key[AES256_KEY_BYTES]) {
  uint32_t i;

  if (mkid >= SDLS_MAX_KEYS) {
    return SDLS_ERR_KEY_NOT_FOUND;
  }
  if (mkid >= SDLS_MASTER_KEY_COUNT) {
    return SDLS_ERR_KEY_TYPE;
  }

  /*@ assert SdlsKeySlotValid(ctx, mkid); */
  /*@ assert ctx->keys[mkid].key_type == KEY_TYPE_MASTER; */
  /*@ assert \forall integer s; 0 <= s < SDLS_MAX_SAS &&
        SA_KEYED <= ctx->sas[s].sa_state <= SA_OPERATIONAL &&
        ctx->sas[s].service_type != SDLS_SVC_CLEAR ==>
          ctx->sas[s].ekid != (integer)mkid; */

  /*@
    loop invariant 0 <= i <= AES256_KEY_BYTES;
    loop invariant \forall integer b; 0 <= b < i ==>
      ctx->keys[mkid].key[b] == key[b];
    loop invariant SdlsSasNonArsnUnchanged{Pre, Here}(ctx);
    loop invariant SdlsKeyMetaUnchanged{Pre, Here}(ctx);
    loop assigns i, ctx->keys[mkid].key[0 .. AES256_KEY_BYTES - 1];
    loop variant AES256_KEY_BYTES - i;
  */
  for (i = 0U; i < AES256_KEY_BYTES; i++) {
    ctx->keys[mkid].key[i] = key[i];
  }

  ctx->keys[mkid].kid = mkid;
  ctx->keys[mkid].key_type = KEY_TYPE_MASTER;
  ctx->keys[mkid].key_state = KEY_ACTIVE;

  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS && k != (integer)mkid ==>
        (ctx->keys[k].kid == \at(ctx->keys[k].kid, Pre) &&
         ctx->keys[k].key_type == \at(ctx->keys[k].key_type, Pre) &&
         ctx->keys[k].key_state == \at(ctx->keys[k].key_state, Pre)); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  return SDLS_OK;
}

void sdls_build_nonce(const uint8_t iv_prefix[SDLS_IV_PREFIX_BYTES],
                      uint32_t arsn,
                      uint8_t nonce[SDLS_GCM_IV_BYTES]) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= SDLS_IV_PREFIX_BYTES;
    loop invariant \forall integer k; 0 <= k < i ==>
      nonce[k] == iv_prefix[k];
    loop assigns i, nonce[0 .. SDLS_IV_PREFIX_BYTES - 1];
    loop variant SDLS_IV_PREFIX_BYTES - i;
  */
  for (i = 0U; i < SDLS_IV_PREFIX_BYTES; i++) {
    nonce[i] = iv_prefix[i];
  }

  nonce[8]  = (uint8_t)((arsn >> 24U) & 0xFFU);
  nonce[9]  = (uint8_t)((arsn >> 16U) & 0xFFU);
  nonce[10] = (uint8_t)((arsn >>  8U) & 0xFFU);
  nonce[11] = (uint8_t)( arsn         & 0xFFU);
}
