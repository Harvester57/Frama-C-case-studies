/*
 * tls13_state.c -- Verified ISO C99 implementation of Layer 2:
 * TLS 1.3 CNSA 2.0 connection initialization, peer PK pinning, constant-time
 * secret zeroization, fail-closed abort/close, running SHA-384 transcript
 * update/snapshot, and RFC 8446 Section 7.2 KeyUpdate traffic-secret ratchet.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero bitfields, zero signed-shift UB.
 */
#include "tls13_state_spec.h"

/*@
  requires len > 0 ==> \valid(dst + (0 .. len - 1));
  requires len > 0 ==> \valid_read(src + (0 .. len - 1));
  requires len > 0 ==> \separated(dst + (0 .. len - 1), src + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns dst[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> dst[i] == \at(src[i], Pre);
*/
static void tls13_state_copy_bytes(uint8_t *dst, const uint8_t *src, uint32_t len) {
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
  requires \valid(a);
  terminates \true;
  exits \false;
  assigns a->key[0 .. AES256_KEY_BYTES - 1],
          a->iv[0 .. GCM_IV96_BYTES - 1],
          a->seq;
  ensures Tls13AeadZero{Here}(a);
*/
static void tls13_aead_ctx_zeroize(tls13_aead_ctx_t *a) {
  aes256_secure_zero(a->key, AES256_KEY_BYTES);
  aes256_secure_zero(a->iv, GCM_IV96_BYTES);
  a->seq = 0ULL;
}

void tls13_conn_zeroize_ephem(tls13_conn_t *c) {
  aes256_secure_zero(c->ephem_ec_sk, P384_SCALAR_BYTES);
  aes256_secure_zero(c->ephem_mlkem_dk, MLKEM_DK_BYTES);
  c->ephem_active = 0U;
}

void tls13_conn_zeroize_hs_keys(tls13_conn_t *c) {
  aes256_secure_zero(c->handshake_secret, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(c->client_hs_traffic_secret, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(c->server_hs_traffic_secret, TLS13_SHA384_HASH_LEN);
  tls13_aead_ctx_zeroize(&c->hs_tx_aead);
  tls13_aead_ctx_zeroize(&c->hs_rx_aead);
  c->hs_keys_active = 0U;
}

void tls13_conn_zeroize_app_keys(tls13_conn_t *c) {
  aes256_secure_zero(c->master_secret, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(c->sf_transcript_hash, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(c->client_app_traffic_secret, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(c->server_app_traffic_secret, TLS13_SHA384_HASH_LEN);
  tls13_aead_ctx_zeroize(&c->app_tx_aead);
  tls13_aead_ctx_zeroize(&c->app_rx_aead);
  c->app_keys_active = 0U;
}

/*@
  requires \valid(c);
  terminates \true;
  exits \false;
  assigns c->ephem_ec_sk[0 .. P384_SCALAR_BYTES - 1],
          c->ephem_mlkem_dk[0 .. MLKEM_DK_BYTES - 1],
          c->ephem_active,
          c->handshake_secret[0 .. TLS13_SHA384_HASH_LEN - 1],
          c->client_hs_traffic_secret[0 .. TLS13_SHA384_HASH_LEN - 1],
          c->server_hs_traffic_secret[0 .. TLS13_SHA384_HASH_LEN - 1],
          c->hs_tx_aead.key[0 .. AES256_KEY_BYTES - 1],
          c->hs_tx_aead.iv[0 .. GCM_IV96_BYTES - 1],
          c->hs_tx_aead.seq,
          c->hs_rx_aead.key[0 .. AES256_KEY_BYTES - 1],
          c->hs_rx_aead.iv[0 .. GCM_IV96_BYTES - 1],
          c->hs_rx_aead.seq,
          c->hs_keys_active,
          c->master_secret[0 .. TLS13_SHA384_HASH_LEN - 1],
          c->sf_transcript_hash[0 .. TLS13_SHA384_HASH_LEN - 1],
          c->client_app_traffic_secret[0 .. TLS13_SHA384_HASH_LEN - 1],
          c->server_app_traffic_secret[0 .. TLS13_SHA384_HASH_LEN - 1],
          c->app_tx_aead.key[0 .. AES256_KEY_BYTES - 1],
          c->app_tx_aead.iv[0 .. GCM_IV96_BYTES - 1],
          c->app_tx_aead.seq,
          c->app_rx_aead.key[0 .. AES256_KEY_BYTES - 1],
          c->app_rx_aead.iv[0 .. GCM_IV96_BYTES - 1],
          c->app_rx_aead.seq,
          c->app_keys_active;
  ensures Tls13EphemScrubbed{Here}(c);
  ensures Tls13HsKeysScrubbed{Here}(c);
  ensures Tls13AppKeysScrubbed{Here}(c);
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->require_client_auth == \old(c->require_client_auth) &&
          c->cert_requested == \old(c->cert_requested) &&
          c->peer_cert_received == \old(c->peer_cert_received) &&
          c->peer_cv_verified == \old(c->peer_cv_verified) &&
          c->peer_fin_verified == \old(c->peer_fin_verified) &&
          c->key_updates_tx == \old(c->key_updates_tx) &&
          c->key_updates_rx == \old(c->key_updates_rx) &&
          c->last_alert == \old(c->last_alert) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
          c->pending_key_update_tx == \old(c->pending_key_update_tx) &&
          c->transcript.buf_len == \old(c->transcript.buf_len) &&
          c->transcript.len_hi == \old(c->transcript.len_hi);
*/
static void tls13_conn_zeroize_all_secrets(tls13_conn_t *c) {
  tls13_conn_zeroize_ephem(c);
  /*@ assert c->role == \at(c->role, Pre) &&
             c->state == \at(c->state, Pre) &&
             c->require_client_auth == \at(c->require_client_auth, Pre) &&
             c->cert_requested == \at(c->cert_requested, Pre) &&
             c->peer_cert_received == \at(c->peer_cert_received, Pre) &&
             c->peer_cv_verified == \at(c->peer_cv_verified, Pre) &&
             c->peer_fin_verified == \at(c->peer_fin_verified, Pre) &&
             c->key_updates_tx == \at(c->key_updates_tx, Pre) &&
             c->key_updates_rx == \at(c->key_updates_rx, Pre) &&
             c->last_alert == \at(c->last_alert, Pre) &&
             c->peer_pk_pinned == \at(c->peer_pk_pinned, Pre) &&
             c->pending_key_update_tx == \at(c->pending_key_update_tx, Pre); */

  tls13_conn_zeroize_hs_keys(c);
  /*@ assert c->ephem_active == 0U; */
  /*@ assert Tls13BytesZero{Here}(&c->ephem_ec_sk[0], P384_SCALAR_BYTES); */
  /*@ assert Tls13BytesZero{Here}(&c->ephem_mlkem_dk[0], MLKEM_DK_BYTES); */
  /*@ assert c->role == \at(c->role, Pre) &&
             c->state == \at(c->state, Pre) &&
             c->require_client_auth == \at(c->require_client_auth, Pre) &&
             c->cert_requested == \at(c->cert_requested, Pre) &&
             c->peer_cert_received == \at(c->peer_cert_received, Pre) &&
             c->peer_cv_verified == \at(c->peer_cv_verified, Pre) &&
             c->peer_fin_verified == \at(c->peer_fin_verified, Pre) &&
             c->key_updates_tx == \at(c->key_updates_tx, Pre) &&
             c->key_updates_rx == \at(c->key_updates_rx, Pre) &&
             c->last_alert == \at(c->last_alert, Pre) &&
             c->peer_pk_pinned == \at(c->peer_pk_pinned, Pre) &&
             c->pending_key_update_tx == \at(c->pending_key_update_tx, Pre); */

  tls13_conn_zeroize_app_keys(c);
  /*@ assert c->ephem_active == 0U; */
  /*@ assert Tls13BytesZero{Here}(&c->ephem_ec_sk[0], P384_SCALAR_BYTES); */
  /*@ assert Tls13BytesZero{Here}(&c->ephem_mlkem_dk[0], MLKEM_DK_BYTES); */
  /*@ assert c->hs_keys_active == 0U; */
  /*@ assert Tls13BytesZero{Here}(&c->handshake_secret[0], TLS13_SHA384_HASH_LEN); */
  /*@ assert Tls13BytesZero{Here}(&c->client_hs_traffic_secret[0], TLS13_SHA384_HASH_LEN); */
  /*@ assert Tls13BytesZero{Here}(&c->server_hs_traffic_secret[0], TLS13_SHA384_HASH_LEN); */
  /*@ assert Tls13BytesZero{Here}(&c->hs_tx_aead.key[0], AES256_KEY_BYTES); */
  /*@ assert Tls13BytesZero{Here}(&c->hs_tx_aead.iv[0], GCM_IV96_BYTES); */
  /*@ assert Tls13BytesZero{Here}(&c->hs_rx_aead.key[0], AES256_KEY_BYTES); */
  /*@ assert Tls13BytesZero{Here}(&c->hs_rx_aead.iv[0], GCM_IV96_BYTES); */
  /*@ assert c->hs_tx_aead.seq == 0ULL && c->hs_rx_aead.seq == 0ULL; */
}

/*@ ghost
/@
  requires \valid_read(c);
  requires c->role == TLS13_ROLE_CLIENT || c->role == TLS13_ROLE_SERVER;
  requires c->role == TLS13_ROLE_CLIENT ==>
    (c->state == TLS13_ST_INIT ||
     c->state == TLS13_ST_CLOSED ||
     c->state == TLS13_ST_ERROR);
  requires c->role == TLS13_ROLE_SERVER ==>
    (c->state == TLS13_ST_S_WAIT_CH ||
     c->state == TLS13_ST_CLOSED ||
     c->state == TLS13_ST_ERROR);
  requires c->role == TLS13_ROLE_CLIENT ==> c->require_client_auth == 0U;
  requires c->require_client_auth <= 1U &&
           c->cert_requested <= 1U &&
           c->peer_cert_received <= 1U &&
           c->peer_cv_verified <= 1U &&
           c->peer_fin_verified <= 1U &&
           c->peer_pk_pinned <= 1U &&
           c->pending_key_update_tx == 0U;
  requires c->transcript.buf_len < SHA384_BLOCK_LEN &&
           c->transcript.len_hi < 0xFFFFFFFFFFFFFFFFULL;
  requires c->key_updates_tx <= TLS13_MAX_KEY_UPDATES &&
           c->key_updates_rx <= TLS13_MAX_KEY_UPDATES;
  requires Tls13EphemScrubbed{Pre}(c);
  requires Tls13HsKeysScrubbed{Pre}(c);
  requires Tls13AppKeysScrubbed{Pre}(c);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures Tls13ConnValid{Here}(c);
@/
static void tls13_lemma_conn_valid_scrubbed(const tls13_conn_t *c) {
  (void)c;
}

/@
  requires \valid_read(c);
  requires c->role == TLS13_ROLE_CLIENT || c->role == TLS13_ROLE_SERVER;
  requires c->state == TLS13_ST_CONNECTED;
  requires c->role == TLS13_ROLE_CLIENT ==> c->require_client_auth == 0U;
  requires c->require_client_auth <= 1U &&
           c->cert_requested <= 1U &&
           c->peer_cert_received <= 1U &&
           c->peer_cv_verified <= 1U &&
           c->peer_fin_verified == 1U &&
           c->app_keys_active == 1U &&
           c->peer_pk_pinned <= 1U &&
           c->pending_key_update_tx <= 1U;
  requires c->role == TLS13_ROLE_CLIENT ==>
    (c->peer_cert_received == 1U && c->peer_cv_verified == 1U);
  requires (c->role == TLS13_ROLE_SERVER && c->require_client_auth != 0U) ==>
    (c->peer_cert_received == 1U && c->peer_cv_verified == 1U);
  requires c->transcript.buf_len < SHA384_BLOCK_LEN &&
           c->transcript.len_hi < 0xFFFFFFFFFFFFFFFFULL;
  requires c->key_updates_tx <= TLS13_MAX_KEY_UPDATES &&
           c->key_updates_rx <= TLS13_MAX_KEY_UPDATES;
  requires Tls13EphemScrubbed{Pre}(c);
  requires Tls13HsKeysScrubbed{Pre}(c);
  requires Tls13BytesZero{Pre}(&c->master_secret[0], TLS13_SHA384_HASH_LEN);
  requires Tls13BytesZero{Pre}(&c->sf_transcript_hash[0], TLS13_SHA384_HASH_LEN);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures Tls13ConnValid{Here}(c);
@/
static void tls13_lemma_conn_valid_connected(const tls13_conn_t *c) {
  (void)c;
}
*/

int tls13_conn_init(tls13_conn_t *c, uint8_t role, uint8_t require_client_auth) {
  if (role != TLS13_ROLE_CLIENT && role != TLS13_ROLE_SERVER) {
    return TLS13_ERR_INVALID_ARG;
  }

  sha384_init(&c->transcript);
  aes256_secure_zero(c->client_random, TLS13_RANDOM_LEN);
  aes256_secure_zero(c->server_random, TLS13_RANDOM_LEN);
  aes256_secure_zero(c->expected_peer_pk, MLDSA_PK_BYTES);
  aes256_secure_zero(c->peer_pk, MLDSA_PK_BYTES);
  aes256_secure_zero(c->sf_transcript_hash, TLS13_SHA384_HASH_LEN);

  {
    uint8_t init_state = TLS13_ST_S_WAIT_CH;
    uint8_t init_req_auth = 0U;
    if (role == TLS13_ROLE_CLIENT) {
      init_state = TLS13_ST_INIT;
    } else {
      if (require_client_auth != 0U) {
        init_req_auth = 1U;
      }
    }
    c->role = role;
    c->state = init_state;
    c->require_client_auth = init_req_auth;
  }
  c->cert_requested = 0U;
  c->peer_cert_received = 0U;
  c->peer_cv_verified = 0U;
  c->peer_fin_verified = 0U;
  c->key_updates_tx = 0U;
  c->key_updates_rx = 0U;
  c->last_alert = 0U;
  c->peer_pk_pinned = 0U;
  c->pending_key_update_tx = 0U;

  tls13_conn_zeroize_all_secrets(c);
  //@ ghost tls13_lemma_conn_valid_scrubbed(c);
  return TLS13_OK;
}

int tls13_conn_pin_peer_pk(tls13_conn_t *c, const uint8_t pk[MLDSA_PK_BYTES]) {
  if ((c->role == TLS13_ROLE_CLIENT && c->state != TLS13_ST_INIT) ||
      (c->role == TLS13_ROLE_SERVER && c->state != TLS13_ST_S_WAIT_CH)) {
    return TLS13_ERR_STATE;
  }
  tls13_state_copy_bytes(c->expected_peer_pk, pk, (uint32_t)MLDSA_PK_BYTES);
  c->peer_pk_pinned = 1U;
  return TLS13_OK;
}

void tls13_conn_abort(tls13_conn_t *c, uint8_t alert_desc) {
  c->state = TLS13_ST_ERROR;
  c->last_alert = alert_desc;
  c->pending_key_update_tx = 0U;
  tls13_conn_zeroize_all_secrets(c);
  //@ ghost tls13_lemma_conn_valid_scrubbed(c);
}

void tls13_conn_close(tls13_conn_t *c) {
  c->state = TLS13_ST_CLOSED;
  c->pending_key_update_tx = 0U;
  tls13_conn_zeroize_all_secrets(c);
  //@ ghost tls13_lemma_conn_valid_scrubbed(c);
}

int tls13_transcript_update(tls13_conn_t *c, const uint8_t *msg, uint32_t len) {
  if (len > SHA384_MAX_MSG_LEN || c->transcript.len_hi >= 0xFFFFFFFFFFFFFFFEULL) {
    return TLS13_ERR_INVALID_ARG;
  }
  sha384_update(&c->transcript, msg, len);
  return TLS13_OK;
}

void tls13_transcript_snapshot(const tls13_conn_t *c,
                               uint8_t hash_out[TLS13_SHA384_HASH_LEN]) {
  sha384_state_t copy;
  volatile uint64_t *vh;
  volatile uint32_t *vbl;
  volatile uint64_t *vlh;
  volatile uint64_t *vll;
  uint32_t i;

  copy = c->transcript;
  sha384_final(&copy, hash_out);
  aes256_secure_zero(copy.buf, SHA384_BLOCK_LEN);
  vh = copy.h;
  /*@
    loop invariant 0 <= i <= SHA384_STATE_WORDS;
    loop assigns i, copy.h[0 .. SHA384_STATE_WORDS - 1];
    loop variant SHA384_STATE_WORDS - i;
  */
  for (i = 0U; i < SHA384_STATE_WORDS; i++) {
    vh[i] = 0ULL;
    copy.h[i] = 0ULL;
  }
  vbl = &copy.buf_len;
  vlh = &copy.len_hi;
  vll = &copy.len_lo;
  *vbl = 0U;
  *vlh = 0ULL;
  *vll = 0ULL;
  copy.buf_len = 0U;
  copy.len_hi = 0ULL;
  copy.len_lo = 0ULL;
}

int tls13_key_update_tx(tls13_conn_t *c) {
  const uint8_t k_label_traffic_upd[11] = {
    0x74U, 0x72U, 0x61U, 0x66U, 0x66U, 0x69U,
    0x63U, 0x20U, 0x75U, 0x70U, 0x64U
  };
  uint8_t next_secret[TLS13_SHA384_HASH_LEN];
  tls13_traffic_keys_t next_keys;

  if (c->state != TLS13_ST_CONNECTED || c->app_keys_active == 0U) {
    return TLS13_ERR_STATE;
  }
  if (c->key_updates_tx >= TLS13_MAX_KEY_UPDATES) {
    return TLS13_ERR_KEY_UPDATE_LIMIT;
  }

  if (c->role == TLS13_ROLE_CLIENT) {
    (void)tls13_hkdf_expand_label(c->client_app_traffic_secret,
                                  k_label_traffic_upd, 11U,
                                  NULL, 0U,
                                  next_secret, TLS13_SHA384_HASH_LEN);
    tls13_state_copy_bytes(c->client_app_traffic_secret,
                           next_secret, TLS13_SHA384_HASH_LEN);
    (void)tls13_derive_traffic_keys(c->client_app_traffic_secret, &next_keys);
  } else {
    (void)tls13_hkdf_expand_label(c->server_app_traffic_secret,
                                  k_label_traffic_upd, 11U,
                                  NULL, 0U,
                                  next_secret, TLS13_SHA384_HASH_LEN);
    tls13_state_copy_bytes(c->server_app_traffic_secret,
                           next_secret, TLS13_SHA384_HASH_LEN);
    (void)tls13_derive_traffic_keys(c->server_app_traffic_secret, &next_keys);
  }
  /*@ assert Tls13HsKeysScrubbed{Here}(c); */

  tls13_state_copy_bytes(c->app_tx_aead.key, next_keys.key, AES256_KEY_BYTES);
  tls13_state_copy_bytes(c->app_tx_aead.iv, next_keys.iv, GCM_IV96_BYTES);
  c->app_tx_aead.seq = 0ULL;
  c->key_updates_tx = (uint8_t)(c->key_updates_tx + 1U);

  aes256_secure_zero(next_secret, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(next_keys.key, TLS13_AES256_GCM_KEY_LEN);
  aes256_secure_zero(next_keys.iv, TLS13_AES256_GCM_IV_LEN);
  //@ ghost tls13_lemma_conn_valid_connected(c);
  return TLS13_OK;
}

int tls13_key_update_rx(tls13_conn_t *c) {
  const uint8_t k_label_traffic_upd[11] = {
    0x74U, 0x72U, 0x61U, 0x66U, 0x66U, 0x69U,
    0x63U, 0x20U, 0x75U, 0x70U, 0x64U
  };
  uint8_t next_secret[TLS13_SHA384_HASH_LEN];
  tls13_traffic_keys_t next_keys;

  if (c->state != TLS13_ST_CONNECTED || c->app_keys_active == 0U) {
    return TLS13_ERR_STATE;
  }
  if (c->key_updates_rx >= TLS13_MAX_KEY_UPDATES) {
    return TLS13_ERR_KEY_UPDATE_LIMIT;
  }

  if (c->role == TLS13_ROLE_CLIENT) {
    (void)tls13_hkdf_expand_label(c->server_app_traffic_secret,
                                  k_label_traffic_upd, 11U,
                                  NULL, 0U,
                                  next_secret, TLS13_SHA384_HASH_LEN);
    tls13_state_copy_bytes(c->server_app_traffic_secret,
                           next_secret, TLS13_SHA384_HASH_LEN);
    (void)tls13_derive_traffic_keys(c->server_app_traffic_secret, &next_keys);
  } else {
    (void)tls13_hkdf_expand_label(c->client_app_traffic_secret,
                                  k_label_traffic_upd, 11U,
                                  NULL, 0U,
                                  next_secret, TLS13_SHA384_HASH_LEN);
    tls13_state_copy_bytes(c->client_app_traffic_secret,
                           next_secret, TLS13_SHA384_HASH_LEN);
    (void)tls13_derive_traffic_keys(c->client_app_traffic_secret, &next_keys);
  }
  /*@ assert Tls13HsKeysScrubbed{Here}(c); */

  tls13_state_copy_bytes(c->app_rx_aead.key, next_keys.key, AES256_KEY_BYTES);
  tls13_state_copy_bytes(c->app_rx_aead.iv, next_keys.iv, GCM_IV96_BYTES);
  c->app_rx_aead.seq = 0ULL;
  c->key_updates_rx = (uint8_t)(c->key_updates_rx + 1U);

  aes256_secure_zero(next_secret, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(next_keys.key, TLS13_AES256_GCM_KEY_LEN);
  aes256_secure_zero(next_keys.iv, TLS13_AES256_GCM_IV_LEN);
  //@ ghost tls13_lemma_conn_valid_connected(c);
  return TLS13_OK;
}
