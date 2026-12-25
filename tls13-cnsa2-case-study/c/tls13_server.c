/*
 * tls13_server.c -- Verified ISO C99 implementation of Layer 4:
 * TLS 1.3 CNSA 2.0 1-RTT Server Handshake FSM and Post-Handshake
 * Application Data, KeyUpdate, and CloseNotify Record I/O.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero bitfields, zero signed-shift UB.
 */
#include "tls13_server_spec.h"

/*@
  requires len > 0 ==> \valid(dst + (0 .. len - 1));
  requires len > 0 ==> \valid_read(src + (0 .. len - 1));
  requires len > 0 ==> \separated(dst + (0 .. len - 1), src + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns dst[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> dst[i] == \at(src[i], Pre);
*/
static void server_copy_bytes(uint8_t *dst, const uint8_t *src, uint32_t len) {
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
  requires len > 0 ==> \valid(dst + (0 .. len - 1));
  requires len > 0 ==> \valid_read(src + (0 .. len - 1));
  requires len > 0 ==> \separated(dst + (0 .. len - 1), src + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns dst[0 .. (len > 0 ? (integer)len - 1 : -1)];
*/
static void server_copy_opaque(uint8_t *dst, const uint8_t *src, uint32_t len) {
  uint32_t i;
  /*@
    loop invariant 0 <= i <= len;
    loop assigns i, dst[0 .. (len > 0 ? (integer)len - 1 : -1)];
    loop variant len - i;
  */
  for (i = 0U; i < len; i++) {
    dst[i] = src[i];
  }
}

/*@ ghost
/@
  requires \valid_read(c);
  requires c->role == TLS13_ROLE_CLIENT || c->role == TLS13_ROLE_SERVER;
  requires c->role == TLS13_ROLE_CLIENT ==> Tls13ClientState(c->state);
  requires c->role == TLS13_ROLE_SERVER ==> Tls13ServerState(c->state);
  requires c->role == TLS13_ROLE_CLIENT ==> c->require_client_auth == 0U;
  requires c->require_client_auth <= 1U;
  requires c->cert_requested <= 1U;
  requires c->peer_cert_received <= 1U;
  requires c->peer_cv_verified <= 1U;
  requires c->peer_fin_verified <= 1U;
  requires c->hs_keys_active <= 1U;
  requires c->app_keys_active <= 1U;
  requires c->ephem_active <= 1U;
  requires c->peer_pk_pinned <= 1U;
  requires c->pending_key_update_tx <= 1U;
  requires c->state != TLS13_ST_CONNECTED ==> c->pending_key_update_tx == 0U;
  requires c->transcript.buf_len < SHA384_BLOCK_LEN;
  requires c->transcript.len_hi < 0xFFFFFFFFFFFFFFFFULL;
  requires c->key_updates_tx <= TLS13_MAX_KEY_UPDATES;
  requires c->key_updates_rx <= TLS13_MAX_KEY_UPDATES;
  requires (c->state == TLS13_ST_ERROR || c->state == TLS13_ST_CLOSED) ==>
    (c->ephem_active == 0U && c->hs_keys_active == 0U && c->app_keys_active == 0U);
  requires c->state == TLS13_ST_CONNECTED ==>
    (c->ephem_active == 0U &&
     c->hs_keys_active == 0U &&
     c->app_keys_active == 1U &&
     c->peer_fin_verified == 1U &&
     (c->role == TLS13_ROLE_CLIENT ==>
       (c->peer_cert_received == 1U && c->peer_cv_verified == 1U)) &&
     ((c->role == TLS13_ROLE_SERVER && c->require_client_auth != 0U) ==>
       (c->peer_cert_received == 1U && c->peer_cv_verified == 1U)));
  requires c->state == TLS13_ST_CONNECTED ==>
    Tls13BytesZero{Pre}(&c->master_secret[0], TLS13_SHA384_HASH_LEN);
  requires c->state == TLS13_ST_CONNECTED ==>
    Tls13BytesZero{Pre}(&c->sf_transcript_hash[0], TLS13_SHA384_HASH_LEN);
  requires c->ephem_active == 0U ==>
    Tls13BytesZero{Pre}(&c->ephem_ec_sk[0], P384_SCALAR_BYTES);
  requires c->ephem_active == 0U ==>
    Tls13BytesZero{Pre}(&c->ephem_mlkem_dk[0], MLKEM_DK_BYTES);
  requires c->hs_keys_active == 0U ==>
    Tls13BytesZero{Pre}(&c->handshake_secret[0], TLS13_SHA384_HASH_LEN);
  requires c->hs_keys_active == 0U ==>
    Tls13BytesZero{Pre}(&c->client_hs_traffic_secret[0], TLS13_SHA384_HASH_LEN);
  requires c->hs_keys_active == 0U ==>
    Tls13BytesZero{Pre}(&c->server_hs_traffic_secret[0], TLS13_SHA384_HASH_LEN);
  requires c->hs_keys_active == 0U ==>
    Tls13BytesZero{Pre}(&c->hs_tx_aead.key[0], AES256_KEY_BYTES);
  requires c->hs_keys_active == 0U ==>
    Tls13BytesZero{Pre}(&c->hs_tx_aead.iv[0], GCM_IV96_BYTES);
  requires c->hs_keys_active == 0U ==>
    c->hs_tx_aead.seq == 0ULL;
  requires c->hs_keys_active == 0U ==>
    Tls13BytesZero{Pre}(&c->hs_rx_aead.key[0], AES256_KEY_BYTES);
  requires c->hs_keys_active == 0U ==>
    Tls13BytesZero{Pre}(&c->hs_rx_aead.iv[0], GCM_IV96_BYTES);
  requires c->hs_keys_active == 0U ==>
    c->hs_rx_aead.seq == 0ULL;
  requires c->app_keys_active == 0U ==>
    Tls13BytesZero{Pre}(&c->master_secret[0], TLS13_SHA384_HASH_LEN);
  requires c->app_keys_active == 0U ==>
    Tls13BytesZero{Pre}(&c->sf_transcript_hash[0], TLS13_SHA384_HASH_LEN);
  requires c->app_keys_active == 0U ==>
    Tls13BytesZero{Pre}(&c->client_app_traffic_secret[0], TLS13_SHA384_HASH_LEN);
  requires c->app_keys_active == 0U ==>
    Tls13BytesZero{Pre}(&c->server_app_traffic_secret[0], TLS13_SHA384_HASH_LEN);
  requires c->app_keys_active == 0U ==>
    Tls13BytesZero{Pre}(&c->app_tx_aead.key[0], AES256_KEY_BYTES);
  requires c->app_keys_active == 0U ==>
    Tls13BytesZero{Pre}(&c->app_tx_aead.iv[0], GCM_IV96_BYTES);
  requires c->app_keys_active == 0U ==>
    c->app_tx_aead.seq == 0ULL;
  requires c->app_keys_active == 0U ==>
    Tls13BytesZero{Pre}(&c->app_rx_aead.key[0], AES256_KEY_BYTES);
  requires c->app_keys_active == 0U ==>
    Tls13BytesZero{Pre}(&c->app_rx_aead.iv[0], GCM_IV96_BYTES);
  requires c->app_keys_active == 0U ==>
    c->app_rx_aead.seq == 0ULL;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures Tls13ConnValid{Here}(c);
@/
static void server_lemma_conn_valid(const tls13_conn_t *c) {
  (void)c;
}

/@
  requires \valid_read(c);
  requires c->role == TLS13_ROLE_SERVER;
  requires c->state == TLS13_ST_CONNECTED;
  requires c->require_client_auth <= 1U;
  requires c->cert_requested <= 1U;
  requires c->peer_cert_received <= 1U;
  requires c->peer_cv_verified <= 1U;
  requires c->require_client_auth != 0U ==>
    (c->peer_cert_received == 1U && c->peer_cv_verified == 1U);
  requires c->peer_fin_verified == 1U;
  requires c->app_keys_active == 1U;
  requires c->peer_pk_pinned <= 1U;
  requires c->pending_key_update_tx <= 1U;
  requires c->transcript.buf_len < SHA384_BLOCK_LEN;
  requires c->transcript.len_hi < 0xFFFFFFFFFFFFFFFFULL;
  requires c->key_updates_tx <= TLS13_MAX_KEY_UPDATES;
  requires c->key_updates_rx <= TLS13_MAX_KEY_UPDATES;
  requires Tls13EphemScrubbed{Pre}(c);
  requires Tls13HsKeysScrubbed{Pre}(c);
  requires Tls13BytesZero{Pre}(&c->master_secret[0], TLS13_SHA384_HASH_LEN);
  requires Tls13BytesZero{Pre}(&c->sf_transcript_hash[0], TLS13_SHA384_HASH_LEN);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures Tls13ConnValid{Here}(c);
@/
static void server_lemma_connected(const tls13_conn_t *c) {
  (void)c;
}
*/

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  terminates \true;
  exits \false;
  assigns *c;
  ensures c->role == \old(c->role);
  ensures c->state == TLS13_ST_ERROR;
  ensures c->last_alert == alert_desc;
  ensures c->peer_cv_verified == \old(c->peer_cv_verified);
  ensures Tls13EphemScrubbed{Here}(c);
  ensures Tls13HsKeysScrubbed{Here}(c);
  ensures Tls13AppKeysScrubbed{Here}(c);
  ensures Tls13ConnValid{Here}(c);
*/
static void server_abort(tls13_conn_t *c, uint8_t alert_desc) {
  tls13_conn_abort(c, alert_desc);
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  terminates \true;
  exits \false;
  assigns *c;
  ensures c->role == \old(c->role);
  ensures c->state == TLS13_ST_CLOSED;
  ensures c->last_alert == alert_desc;
  ensures Tls13EphemScrubbed{Here}(c);
  ensures Tls13HsKeysScrubbed{Here}(c);
  ensures Tls13AppKeysScrubbed{Here}(c);
  ensures Tls13ConnValid{Here}(c);
*/
static void server_close_with_alert(tls13_conn_t *c, uint8_t alert_desc) {
  c->last_alert = alert_desc;
  //@ ghost server_lemma_conn_valid(c);
  tls13_conn_close(c);
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid(pt_out + (0 .. TLS13_ALERT_LEN - 1));
  requires \valid(pt_len_out);
  requires \separated(c, pt_out + (0 .. TLS13_ALERT_LEN - 1), pt_len_out);
  terminates \true;
  exits \false;
  assigns pt_out[0 .. TLS13_ALERT_LEN - 1], *pt_len_out;
  ensures pt_out[0] == lvl && pt_out[1] == desc && *pt_len_out == TLS13_ALERT_LEN;
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->last_alert == \old(c->last_alert);
  ensures Tls13ConnValid{Here}(c);
  ensures Tls13EphemScrubbed{Pre}(c) ==> Tls13EphemScrubbed{Here}(c);
  ensures Tls13HsKeysScrubbed{Pre}(c) ==> Tls13HsKeysScrubbed{Here}(c);
  ensures Tls13AppKeysScrubbed{Pre}(c) ==> Tls13AppKeysScrubbed{Here}(c);
*/
static void server_store_alert_preserving(const tls13_conn_t *c,
                                          uint8_t lvl,
                                          uint8_t desc,
                                          uint8_t *pt_out,
                                          uint32_t *pt_len_out) {
  pt_out[0] = lvl;
  pt_out[1] = desc;
  *pt_len_out = TLS13_ALERT_LEN;
  //@ ghost server_lemma_conn_valid(c);
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires len > 0U ==> \valid(buf + (0 .. len - 1));
  requires len > 0U ==> \separated(c, buf + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns buf[0 .. (len > 0U ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> buf[i] == 0U;
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->require_client_auth == \old(c->require_client_auth) &&
          c->cert_requested == \old(c->cert_requested) &&
          c->peer_cert_received == \old(c->peer_cert_received) &&
          c->peer_cv_verified == \old(c->peer_cv_verified) &&
          c->peer_fin_verified == \old(c->peer_fin_verified) &&
          c->hs_keys_active == \old(c->hs_keys_active) &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
          c->pending_key_update_tx == \old(c->pending_key_update_tx) &&
          c->key_updates_tx == \old(c->key_updates_tx) &&
          c->key_updates_rx == \old(c->key_updates_rx) &&
          c->last_alert == \old(c->last_alert) &&
          (\forall integer i; 0 <= i < MLDSA_PK_BYTES ==>
            c->peer_pk[i] == \old(c->peer_pk[i])) &&
          (\forall integer i; 0 <= i < MLDSA_PK_BYTES ==>
            c->expected_peer_pk[i] == \old(c->expected_peer_pk[i]));
  ensures Tls13ConnValid{Here}(c);
  ensures Tls13EphemScrubbed{Pre}(c) ==> Tls13EphemScrubbed{Here}(c);
  ensures Tls13HsKeysScrubbed{Pre}(c) ==> Tls13HsKeysScrubbed{Here}(c);
  ensures Tls13AppKeysScrubbed{Pre}(c) ==> Tls13AppKeysScrubbed{Here}(c);
*/
static void server_zero_preserving(const tls13_conn_t *c,
                                   uint8_t *buf,
                                   uint32_t len) {
  aes256_secure_zero(buf, len);
  //@ ghost server_lemma_conn_valid(c);
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires len > 0U ==> \valid(dst + (0 .. len - 1));
  requires len > 0U ==> \valid_read(src + (0 .. len - 1));
  requires len > 0U ==> \separated(c, dst + (0 .. len - 1));
  requires len > 0U ==> \separated(dst + (0 .. len - 1), src + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns dst[0 .. (len > 0U ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> dst[i] == \at(src[i], Pre);
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->require_client_auth == \old(c->require_client_auth) &&
          c->cert_requested == \old(c->cert_requested) &&
          c->peer_cert_received == \old(c->peer_cert_received) &&
          c->peer_cv_verified == \old(c->peer_cv_verified) &&
          c->peer_fin_verified == \old(c->peer_fin_verified) &&
          c->hs_keys_active == \old(c->hs_keys_active) &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned);
  ensures Tls13ConnValid{Here}(c);
  ensures Tls13EphemScrubbed{Pre}(c) ==> Tls13EphemScrubbed{Here}(c);
  ensures Tls13HsKeysScrubbed{Pre}(c) ==> Tls13HsKeysScrubbed{Here}(c);
  ensures Tls13AppKeysScrubbed{Pre}(c) ==> Tls13AppKeysScrubbed{Here}(c);
*/
static void server_copy_preserving(const tls13_conn_t *c,
                                   uint8_t *dst,
                                   const uint8_t *src,
                                   uint32_t len) {
  server_copy_bytes(dst, src, len);
  //@ ghost server_lemma_conn_valid(c);
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid(hash_out + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \separated(c, hash_out + (0 .. TLS13_SHA384_HASH_LEN - 1));
  terminates \true;
  exits \false;
  assigns hash_out[0 .. TLS13_SHA384_HASH_LEN - 1];
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->require_client_auth == \old(c->require_client_auth) &&
          c->cert_requested == \old(c->cert_requested) &&
          c->peer_cert_received == \old(c->peer_cert_received) &&
          c->peer_cv_verified == \old(c->peer_cv_verified) &&
          c->peer_fin_verified == \old(c->peer_fin_verified) &&
          c->hs_keys_active == \old(c->hs_keys_active) &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned);
  ensures Tls13ConnValid{Here}(c);
  ensures Tls13EphemScrubbed{Pre}(c) ==> Tls13EphemScrubbed{Here}(c);
  ensures Tls13HsKeysScrubbed{Pre}(c) ==> Tls13HsKeysScrubbed{Here}(c);
  ensures Tls13AppKeysScrubbed{Pre}(c) ==> Tls13AppKeysScrubbed{Here}(c);
*/
static void server_transcript_snapshot_preserving(
    const tls13_conn_t *c,
    uint8_t hash_out[TLS13_SHA384_HASH_LEN]) {
  tls13_transcript_snapshot(c, hash_out);
  //@ ghost server_lemma_conn_valid(c);
}

/*@
  requires \valid(k);
  terminates \true;
  exits \false;
  assigns *k;
  ensures Tls13BytesZero{Here}(&k->early_secret[0], TLS13_SHA384_HASH_LEN);
  ensures Tls13BytesZero{Here}(&k->derived_early[0], TLS13_SHA384_HASH_LEN);
  ensures Tls13BytesZero{Here}(&k->handshake_secret[0], TLS13_SHA384_HASH_LEN);
  ensures Tls13BytesZero{Here}(&k->client_hs_traffic_secret[0], TLS13_SHA384_HASH_LEN);
  ensures Tls13BytesZero{Here}(&k->server_hs_traffic_secret[0], TLS13_SHA384_HASH_LEN);
  ensures Tls13BytesZero{Here}(&k->client_hs_keys.key[0], TLS13_AES256_GCM_KEY_LEN);
  ensures Tls13BytesZero{Here}(&k->client_hs_keys.iv[0], TLS13_AES256_GCM_IV_LEN);
  ensures Tls13BytesZero{Here}(&k->server_hs_keys.key[0], TLS13_AES256_GCM_KEY_LEN);
  ensures Tls13BytesZero{Here}(&k->server_hs_keys.iv[0], TLS13_AES256_GCM_IV_LEN);
*/
static void server_zeroize_hs_keys_tmp(tls13_handshake_keys_t *k) {
  aes256_secure_zero(k->early_secret, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(k->derived_early, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(k->handshake_secret, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(k->client_hs_traffic_secret, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(k->server_hs_traffic_secret, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(k->client_hs_keys.key, TLS13_AES256_GCM_KEY_LEN);
  aes256_secure_zero(k->client_hs_keys.iv, TLS13_AES256_GCM_IV_LEN);
  aes256_secure_zero(k->server_hs_keys.key, TLS13_AES256_GCM_KEY_LEN);
  aes256_secure_zero(k->server_hs_keys.iv, TLS13_AES256_GCM_IV_LEN);
}

/*@
  requires \valid(k);
  terminates \true;
  exits \false;
  assigns *k;
  ensures Tls13BytesZero{Here}(&k->derived_hs[0], TLS13_SHA384_HASH_LEN);
  ensures Tls13BytesZero{Here}(&k->master_secret[0], TLS13_SHA384_HASH_LEN);
  ensures Tls13BytesZero{Here}(&k->client_app_traffic_secret_0[0], TLS13_SHA384_HASH_LEN);
  ensures Tls13BytesZero{Here}(&k->server_app_traffic_secret_0[0], TLS13_SHA384_HASH_LEN);
  ensures Tls13BytesZero{Here}(&k->client_app_keys.key[0], TLS13_AES256_GCM_KEY_LEN);
  ensures Tls13BytesZero{Here}(&k->client_app_keys.iv[0], TLS13_AES256_GCM_IV_LEN);
  ensures Tls13BytesZero{Here}(&k->server_app_keys.key[0], TLS13_AES256_GCM_KEY_LEN);
  ensures Tls13BytesZero{Here}(&k->server_app_keys.iv[0], TLS13_AES256_GCM_IV_LEN);
*/
static void server_zeroize_app_keys_tmp(tls13_app_keys_t *k) {
  aes256_secure_zero(k->derived_hs, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(k->master_secret, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(k->client_app_traffic_secret_0, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(k->server_app_traffic_secret_0, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(k->client_app_keys.key, TLS13_AES256_GCM_KEY_LEN);
  aes256_secure_zero(k->client_app_keys.iv, TLS13_AES256_GCM_IV_LEN);
  aes256_secure_zero(k->server_app_keys.key, TLS13_AES256_GCM_KEY_LEN);
  aes256_secure_zero(k->server_app_keys.iv, TLS13_AES256_GCM_IV_LEN);
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid(k);
  requires \separated(c, k);
  terminates \true;
  exits \false;
  assigns *k;
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->hs_keys_active == \old(c->hs_keys_active) &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->require_client_auth == \old(c->require_client_auth) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned);
  ensures Tls13EphemScrubbed{Pre}(c) ==> Tls13EphemScrubbed{Here}(c);
  ensures Tls13ConnValid{Here}(c);
*/
static void server_zeroize_hs_keys_tmp_preserving(const tls13_conn_t *c,
                                                  tls13_handshake_keys_t *k) {
  server_zeroize_hs_keys_tmp(k);
  //@ ghost server_lemma_conn_valid(c);
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid(k);
  requires \separated(c, k);
  terminates \true;
  exits \false;
  assigns *k;
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->hs_keys_active == \old(c->hs_keys_active) &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->require_client_auth == \old(c->require_client_auth) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned);
  ensures Tls13EphemScrubbed{Pre}(c) ==> Tls13EphemScrubbed{Here}(c);
  ensures Tls13ConnValid{Here}(c);
*/
static void server_zeroize_app_keys_tmp_preserving(const tls13_conn_t *c,
                                                   tls13_app_keys_t *k) {
  server_zeroize_app_keys_tmp(k);
  //@ ghost server_lemma_conn_valid(c);
}

/*@
  requires \valid(f);
  terminates \true;
  exits \false;
  assigns *f;
  ensures f->has_cert_req == 0U &&
          f->ee_enc_len == 0U &&
          f->cr_enc_len == 0U &&
          f->cert_enc_len == 0U &&
          f->cv_enc_len == 0U &&
          f->sf_enc_len == 0U;
*/
static void server_zeroize_flight_raw(tls13_server_flight_t *f) {
  aes256_secure_zero(f->sh_msg, TLS13_SH_MSG_LEN);
  aes256_secure_zero(f->ee_aad, TLS13_RECORD_AAD_BYTES);
  aes256_secure_zero(f->ee_enc, TLS13_EE_MSG_LEN + 1U + GCM_TAG_BYTES);
  f->ee_enc_len = 0U;
  f->has_cert_req = 0U;
  aes256_secure_zero(f->cr_aad, TLS13_RECORD_AAD_BYTES);
  aes256_secure_zero(f->cr_enc, TLS13_CR_MSG_LEN + 1U + GCM_TAG_BYTES);
  f->cr_enc_len = 0U;
  aes256_secure_zero(f->cert_aad, TLS13_RECORD_AAD_BYTES);
  aes256_secure_zero(f->cert_enc, TLS13_CERT_MSG_LEN + 1U + GCM_TAG_BYTES);
  f->cert_enc_len = 0U;
  aes256_secure_zero(f->cv_aad, TLS13_RECORD_AAD_BYTES);
  aes256_secure_zero(f->cv_enc, TLS13_CV_MSG_LEN + 1U + GCM_TAG_BYTES);
  f->cv_enc_len = 0U;
  aes256_secure_zero(f->sf_aad, TLS13_RECORD_AAD_BYTES);
  aes256_secure_zero(f->sf_enc, TLS13_FINISHED_MSG_LEN + 1U + GCM_TAG_BYTES);
  f->sf_enc_len = 0U;
  aes256_secure_zero(f->ch_sh_hash, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(f->server_verify_data, TLS13_FINISHED_LEN);
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid(f);
  requires \separated(c, f);
  terminates \true;
  exits \false;
  assigns *f;
  ensures f->has_cert_req == 0U &&
          f->ee_enc_len == 0U &&
          f->cr_enc_len == 0U &&
          f->cert_enc_len == 0U &&
          f->cv_enc_len == 0U &&
          f->sf_enc_len == 0U;
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->require_client_auth == \old(c->require_client_auth) &&
          c->hs_keys_active == \old(c->hs_keys_active) &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned);
  ensures Tls13ConnValid{Here}(c);
  ensures Tls13EphemScrubbed{Pre}(c) ==> Tls13EphemScrubbed{Here}(c);
  ensures Tls13HsKeysScrubbed{Pre}(c) ==> Tls13HsKeysScrubbed{Here}(c);
  ensures Tls13AppKeysScrubbed{Pre}(c) ==> Tls13AppKeysScrubbed{Here}(c);
*/
static void server_zeroize_flight_preserving(const tls13_conn_t *c,
                                             tls13_server_flight_t *f) {
  server_zeroize_flight_raw(f);
  //@ ghost server_lemma_conn_valid(c);
}

/* ============================================================================
 * Thin Abstract Wrappers Isolating Heavy Primitive Logic from FSM VCs
 * ============================================================================ */

/*@
  requires \valid_read(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == -1;
  ensures \result == 0 <==> HybridClientShareValid{Pre}(client_share);
*/
static int server_validate_client_share(
    const uint8_t client_share[HYBRID_CLIENT_SHARE_BYTES]) {
  return secp384r1_mlkem1024_validate_client_share(client_share);
}

/*@
  requires \valid_read(ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid_read(mlkem_m + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid_read(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  requires \valid(server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1));
  requires \valid(shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(ec_sk + (0 .. P384_SCALAR_BYTES - 1),
                      server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(mlkem_m + (0 .. MLKEM_SEED_BYTES - 1),
                      server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1),
                      server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  terminates \true;
  exits \false;
  assigns server_share[0 .. HYBRID_SERVER_SHARE_BYTES - 1],
          shared_secret[0 .. HYBRID_SS_BYTES - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==>
    (Bytes48ValidScalar{Pre}(ec_sk) && HybridClientShareValid{Pre}(client_share));
*/
static int server_hybrid_encaps(const uint8_t ec_sk[P384_SCALAR_BYTES],
                                const uint8_t mlkem_m[MLKEM_SEED_BYTES],
                                const uint8_t client_share[HYBRID_CLIENT_SHARE_BYTES],
                                uint8_t server_share[HYBRID_SERVER_SHARE_BYTES],
                                uint8_t shared_secret[HYBRID_SS_BYTES]) {
  return secp384r1_mlkem1024_server_encaps(ec_sk, mlkem_m, client_share,
                                           server_share, shared_secret);
}

/*@
  requires \valid(ctx);
  requires content_len <= TLS13_MAX_HS_RECORD_LEN;
  requires content_type != 0U;
  requires content_len > 0U ==> \valid_read(content + (0 .. content_len - 1));
  requires \valid(aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid(enc_out + (0 .. content_len + GCM_TAG_BYTES));
  requires \valid(enc_len_out);
  requires \separated(ctx,
                      aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1),
                      enc_out + (0 .. content_len + GCM_TAG_BYTES),
                      enc_len_out);
  requires content_len > 0U ==>
    \separated(content + (0 .. content_len - 1),
               ctx,
               aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1),
               enc_out + (0 .. content_len + GCM_TAG_BYTES),
               enc_len_out);
  terminates \true;
  exits \false;
  assigns ctx->seq,
          aad_out[0 .. TLS13_RECORD_AAD_BYTES - 1],
          enc_out[0 .. content_len + GCM_TAG_BYTES],
          *enc_len_out;
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==>
    (ctx->seq == \old(ctx->seq) + 1ULL &&
     *enc_len_out == content_len + 1U + GCM_TAG_BYTES &&
     TLS13_AadValid{Here}(aad_out, *enc_len_out));
*/
static int server_protect_record(tls13_aead_ctx_t *ctx,
                                 const uint8_t *content,
                                 uint32_t content_len,
                                 uint8_t content_type,
                                 uint8_t aad_out[TLS13_RECORD_AAD_BYTES],
                                 uint8_t *enc_out,
                                 uint32_t *enc_len_out) {
  return tls13_record_protect(ctx, content, content_len, content_type, 0U,
                              aad_out, enc_out, enc_len_out);
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->hs_keys_active == 1U;
  requires content_len <= TLS13_MAX_HS_RECORD_LEN;
  requires content_type != 0U;
  requires content_len > 0U ==> \valid_read(content + (0 .. content_len - 1));
  requires \valid(aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid(enc_out + (0 .. content_len + GCM_TAG_BYTES));
  requires \valid(enc_len_out);
  requires \separated(c,
                      aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1),
                      enc_out + (0 .. content_len + GCM_TAG_BYTES),
                      enc_len_out);
  requires content_len > 0U ==>
    \separated(content + (0 .. content_len - 1),
               c,
               aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1),
               enc_out + (0 .. content_len + GCM_TAG_BYTES),
               enc_len_out);
  terminates \true;
  exits \false;
  assigns c->hs_tx_aead.seq,
          aad_out[0 .. TLS13_RECORD_AAD_BYTES - 1],
          enc_out[0 .. content_len + GCM_TAG_BYTES],
          *enc_len_out;
  ensures \result == 0 || \result == -1;
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->hs_keys_active == 1U &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->require_client_auth == \old(c->require_client_auth) &&
          c->cert_requested == \old(c->cert_requested) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned);
  ensures \result == 0 ==>
    (*enc_len_out == content_len + 1U + GCM_TAG_BYTES &&
     TLS13_AadValid{Here}(aad_out, *enc_len_out));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_protect_hs_tx_preserving(
    tls13_conn_t *c,
    const uint8_t *content,
    uint32_t content_len,
    uint8_t content_type,
    uint8_t aad_out[TLS13_RECORD_AAD_BYTES],
    uint8_t *enc_out,
    uint32_t *enc_len_out) {
  int rc = server_protect_record(&c->hs_tx_aead, content, content_len,
                                 content_type, aad_out, enc_out, enc_len_out);
  //@ ghost server_lemma_conn_valid(c);
  return rc;
}

/*@
  requires \valid(ctx);
  requires \valid_read(aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires enc_len >= GCM_TAG_BYTES + 1U && enc_len <= max_buf_len;
  requires max_buf_len <= TLS13_MAX_HS_RECORD_LEN;
  requires \valid_read(enc_in + (0 .. enc_len - 1));
  requires \valid(content_out + (0 .. max_buf_len - 1));
  requires \valid(content_len_out);
  requires \valid(content_type_out);
  requires \separated(ctx,
                      aad + (0 .. TLS13_RECORD_AAD_BYTES - 1),
                      content_out + (0 .. max_buf_len - 1),
                      content_len_out,
                      content_type_out);
  requires \separated(enc_in + (0 .. enc_len - 1),
                      ctx,
                      content_out + (0 .. max_buf_len - 1),
                      content_len_out,
                      content_type_out);
  terminates \true;
  exits \false;
  assigns ctx->seq,
          content_out[0 .. max_buf_len - 1],
          *content_len_out,
          *content_type_out;
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==>
    (TLS13_AadValid{Pre}(aad, enc_len) &&
     ctx->seq == \old(ctx->seq) + 1ULL &&
     *content_type_out != 0U &&
     *content_len_out < enc_len - GCM_TAG_BYTES &&
     *content_len_out < max_buf_len);
*/
static int server_unprotect_record(tls13_aead_ctx_t *ctx,
                                   const uint8_t aad[TLS13_RECORD_AAD_BYTES],
                                   const uint8_t *enc_in,
                                   uint32_t enc_len,
                                   uint8_t *content_out,
                                   uint32_t max_buf_len,
                                   uint32_t *content_len_out,
                                   uint8_t *content_type_out) {
  (void)max_buf_len;
  return tls13_record_unprotect(ctx, aad, enc_in, enc_len,
                                content_out, content_len_out, content_type_out);
}

/*@
  requires \valid(sig + (0 .. MLDSA_SIG_BYTES - 1));
  requires \valid_read(sk + (0 .. MLDSA_SK_BYTES - 1));
  requires \valid_read(cv_in + (0 .. TLS13_CV_INPUT_LEN - 1));
  requires \valid_read(rnd + (0 .. MLDSA_RNDBYTES - 1));
  requires \separated(sig + (0 .. MLDSA_SIG_BYTES - 1),
                      sk + (0 .. MLDSA_SK_BYTES - 1));
  requires \separated(sig + (0 .. MLDSA_SIG_BYTES - 1),
                      cv_in + (0 .. TLS13_CV_INPUT_LEN - 1));
  requires \separated(sig + (0 .. MLDSA_SIG_BYTES - 1),
                      rnd + (0 .. MLDSA_RNDBYTES - 1));
  terminates \true;
  exits \false;
  assigns sig[0 .. MLDSA_SIG_BYTES - 1];
  ensures \result == 0 || \result == -1;
*/
static int server_mldsa_sign_cv(uint8_t sig[MLDSA_SIG_BYTES],
                                const uint8_t sk[MLDSA_SK_BYTES],
                                const uint8_t cv_in[TLS13_CV_INPUT_LEN],
                                const uint8_t rnd[MLDSA_RNDBYTES]) {
  return mldsa87_sign(sig, sk, cv_in, (size_t)TLS13_CV_INPUT_LEN,
                      NULL, (size_t)0U, rnd);
}

/*@
  requires \valid_read(pk + (0 .. MLDSA_PK_BYTES - 1));
  requires \valid_read(cv_in + (0 .. TLS13_CV_INPUT_LEN - 1));
  requires \valid_read(sig + (0 .. MLDSA_SIG_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == -1;
*/
static int server_mldsa_verify_cv(const uint8_t pk[MLDSA_PK_BYTES],
                                  const uint8_t cv_in[TLS13_CV_INPUT_LEN],
                                  const uint8_t sig[MLDSA_SIG_BYTES]) {
  return mldsa87_verify(pk, cv_in, (size_t)TLS13_CV_INPUT_LEN,
                        NULL, (size_t)0U, sig);
}

/* ============================================================================
 * Verified Security Guards
 * ============================================================================ */

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == 1;
  ensures st == TLS13_ST_S_WAIT_CLIENT_CERT ==>
    (\result == 1 <==> msg_type == TLS13_HS_CERTIFICATE);
  ensures st == TLS13_ST_S_WAIT_CLIENT_CV ==>
    (\result == 1 <==> msg_type == TLS13_HS_CERTIFICATE_VERIFY);
  ensures st == TLS13_ST_S_WAIT_CLIENT_FIN ==>
    (\result == 1 <==> msg_type == TLS13_HS_FINISHED);
*/
static int tls13_server_hs_msg_allowed(tls13_state_t st, uint8_t msg_type) {
  if (st == TLS13_ST_S_WAIT_CLIENT_CERT) {
    return (msg_type == TLS13_HS_CERTIFICATE) ? 1 : 0;
  }
  if (st == TLS13_ST_S_WAIT_CLIENT_CV) {
    return (msg_type == TLS13_HS_CERTIFICATE_VERIFY) ? 1 : 0;
  }
  if (st == TLS13_ST_S_WAIT_CLIENT_FIN) {
    return (msg_type == TLS13_HS_FINISHED) ? 1 : 0;
  }
  return 0;
}

/*@
  requires \valid_read(received + (0 .. TLS13_FINISHED_LEN - 1));
  requires \valid_read(expected + (0 .. TLS13_FINISHED_LEN - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == TLS13_OK || \result == TLS13_ERR_BAD_FINISHED;
  ensures \result == TLS13_OK <==>
    (\forall integer i; 0 <= i < TLS13_FINISHED_LEN ==> received[i] == expected[i]);
*/
static int tls13_server_verify_finished_mac(
    const uint8_t received[TLS13_FINISHED_LEN],
    const uint8_t expected[TLS13_FINISHED_LEN]) {
  if (aes256_ct_memeq(received, expected, TLS13_FINISHED_LEN) != 1) {
    return TLS13_ERR_BAD_FINISHED;
  }
  return TLS13_OK;
}

/* ============================================================================
 * Modular Server Flight 2 Stage Helpers
 * ============================================================================ */

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CH &&
           c->ephem_active == 0U;
  requires \valid_read(cli_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \valid_read(srv_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \separated(c, cli_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \separated(c, srv_random + (0 .. TLS13_RANDOM_LEN - 1));
  terminates \true;
  exits \false;
  assigns *c;
  ensures c->role == TLS13_ROLE_SERVER &&
          c->state == TLS13_ST_S_WAIT_CH &&
          c->ephem_active == 0U &&
          c->require_client_auth == \old(c->require_client_auth) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned);
  ensures Tls13ConnValid{Here}(c);
*/
static void server_set_randoms(tls13_conn_t *c,
                               const uint8_t cli_random[TLS13_RANDOM_LEN],
                               const uint8_t srv_random[TLS13_RANDOM_LEN]) {
  server_copy_bytes(c->client_random, cli_random, TLS13_RANDOM_LEN);
  server_copy_bytes(c->server_random, srv_random, TLS13_RANDOM_LEN);
  //@ ghost server_lemma_conn_valid(c);
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CH &&
           c->ephem_active == 0U;
  requires \valid_read(hybrid_ss + (0 .. HYBRID_SS_BYTES - 1));
  requires \valid_read(ch_sh_hash + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \separated(c, hybrid_ss + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(c, ch_sh_hash + (0 .. TLS13_SHA384_HASH_LEN - 1));
  terminates \true;
  exits \false;
  assigns *c;
  ensures c->role == TLS13_ROLE_SERVER &&
          c->state == TLS13_ST_S_WAIT_CH &&
          c->ephem_active == 0U &&
          c->require_client_auth == \old(c->require_client_auth) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
          c->hs_keys_active == 1U;
  ensures Tls13ConnValid{Here}(c);
*/
static void server_install_hs_keys(tls13_conn_t *c,
                                   const uint8_t hybrid_ss[HYBRID_SS_BYTES],
                                   const uint8_t ch_sh_hash[TLS13_SHA384_HASH_LEN]) {
  tls13_handshake_keys_t hs_keys;
  (void)tls13_derive_handshake_keys(NULL, 0U, hybrid_ss, ch_sh_hash, &hs_keys);
  server_copy_opaque(c->handshake_secret, hs_keys.handshake_secret,
                     TLS13_SHA384_HASH_LEN);
  server_copy_opaque(c->client_hs_traffic_secret,
                     hs_keys.client_hs_traffic_secret, TLS13_SHA384_HASH_LEN);
  server_copy_opaque(c->server_hs_traffic_secret,
                     hs_keys.server_hs_traffic_secret, TLS13_SHA384_HASH_LEN);
  server_copy_opaque(c->hs_tx_aead.key, hs_keys.server_hs_keys.key,
                     AES256_KEY_BYTES);
  server_copy_opaque(c->hs_tx_aead.iv, hs_keys.server_hs_keys.iv,
                     GCM_IV96_BYTES);
  c->hs_tx_aead.seq = 0ULL;
  server_copy_opaque(c->hs_rx_aead.key, hs_keys.client_hs_keys.key,
                     AES256_KEY_BYTES);
  server_copy_opaque(c->hs_rx_aead.iv, hs_keys.client_hs_keys.iv,
                     GCM_IV96_BYTES);
  c->hs_rx_aead.seq = 0ULL;
  c->hs_keys_active = 1U;
  //@ ghost server_lemma_conn_valid(c);
  server_zeroize_hs_keys_tmp_preserving(c, &hs_keys);
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CH &&
           c->ephem_active == 0U &&
           c->hs_keys_active == 1U;
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  terminates \true;
  exits \false;
  assigns *c, *flight_out;
  ensures \result == TLS13_OK || \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_SERVER &&
     c->state == TLS13_ST_S_WAIT_CH &&
     c->ephem_active == 0U &&
     c->hs_keys_active == 1U &&
     c->require_client_auth == \old(c->require_client_auth) &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned));
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_emit_ee_record(tls13_conn_t *c,
                                 tls13_server_flight_t *flight_out) {
  uint8_t ee_msg[TLS13_EE_MSG_LEN];
  uint8_t ee_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t ee_enc[TLS13_EE_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t ee_enc_len = 0U;

  tls13_encode_encrypted_extensions(ee_msg);
  if (tls13_transcript_update(c, ee_msg, TLS13_EE_MSG_LEN) != TLS13_OK) {
    server_zero_preserving(c, ee_msg, TLS13_EE_MSG_LEN);
    server_zeroize_flight_preserving(c, flight_out);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  if (server_protect_hs_tx_preserving(c, ee_msg, TLS13_EE_MSG_LEN,
                                      TLS13_CT_HANDSHAKE,
                                      ee_aad, ee_enc, &ee_enc_len) != 0) {
    server_zero_preserving(c, ee_msg, TLS13_EE_MSG_LEN);
    server_zeroize_flight_preserving(c, flight_out);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  server_zero_preserving(c, ee_msg, TLS13_EE_MSG_LEN);
  server_copy_preserving(c, flight_out->ee_aad, ee_aad, TLS13_RECORD_AAD_BYTES);
  server_copy_preserving(c, flight_out->ee_enc, ee_enc, TLS13_EE_MSG_LEN + 1U + GCM_TAG_BYTES);
  flight_out->ee_enc_len = ee_enc_len;
  //@ ghost server_lemma_conn_valid(c);
  return TLS13_OK;
}

/*@
  requires \valid_read(cr_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid_read(cr_enc + (0 .. TLS13_CR_MSG_LEN + GCM_TAG_BYTES));
  requires \valid(flight_out);
  requires \separated(flight_out, cr_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \separated(flight_out, cr_enc + (0 .. TLS13_CR_MSG_LEN + GCM_TAG_BYTES));
  terminates \true;
  exits \false;
  assigns *flight_out;
  ensures flight_out->has_cert_req == 1U;
*/
static void server_store_cr_flight_raw(
    const uint8_t cr_aad[TLS13_RECORD_AAD_BYTES],
    const uint8_t cr_enc[TLS13_CR_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t cr_enc_len,
    tls13_server_flight_t *flight_out) {
  server_copy_opaque(flight_out->cr_aad, cr_aad, TLS13_RECORD_AAD_BYTES);
  server_copy_opaque(flight_out->cr_enc, cr_enc, TLS13_CR_MSG_LEN + 1U + GCM_TAG_BYTES);
  flight_out->cr_enc_len = cr_enc_len;
  flight_out->has_cert_req = 1U;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CH &&
           c->ephem_active == 0U &&
           c->hs_keys_active == 1U &&
           c->require_client_auth == 1U;
  requires \valid_read(cr_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid_read(cr_enc + (0 .. TLS13_CR_MSG_LEN + GCM_TAG_BYTES));
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  requires \separated(flight_out, cr_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \separated(flight_out, cr_enc + (0 .. TLS13_CR_MSG_LEN + GCM_TAG_BYTES));
  terminates \true;
  exits \false;
  assigns *c, *flight_out;
  ensures c->role == TLS13_ROLE_SERVER &&
          c->state == TLS13_ST_S_WAIT_CH &&
          c->ephem_active == 0U &&
          c->hs_keys_active == 1U &&
          c->require_client_auth == 1U &&
          c->cert_requested == 1U &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
          flight_out->has_cert_req == 1U;
  ensures Tls13ConnValid{Here}(c);
*/
static void server_store_cr_flight_preserving(
    tls13_conn_t *c,
    const uint8_t cr_aad[TLS13_RECORD_AAD_BYTES],
    const uint8_t cr_enc[TLS13_CR_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t cr_enc_len,
    tls13_server_flight_t *flight_out) {
  server_store_cr_flight_raw(cr_aad, cr_enc, cr_enc_len, flight_out);
  c->cert_requested = 1U;
  //@ ghost server_lemma_conn_valid(c);
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CH &&
           c->ephem_active == 0U &&
           c->hs_keys_active == 1U &&
           c->require_client_auth == 1U;
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  terminates \true;
  exits \false;
  assigns *c, *flight_out;
  ensures \result == TLS13_OK || \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_SERVER &&
     c->state == TLS13_ST_S_WAIT_CH &&
     c->ephem_active == 0U &&
     c->hs_keys_active == 1U &&
     c->require_client_auth == 1U &&
     c->cert_requested == 1U &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
     flight_out->has_cert_req == 1U);
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_emit_cr_record(tls13_conn_t *c,
                                 tls13_server_flight_t *flight_out) {
  uint8_t cr_msg[TLS13_CR_MSG_LEN];
  uint8_t cr_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t cr_enc[TLS13_CR_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t cr_enc_len = 0U;

  tls13_encode_certificate_request(cr_msg);
  if (tls13_transcript_update(c, cr_msg, TLS13_CR_MSG_LEN) != TLS13_OK) {
    server_zero_preserving(c, cr_msg, TLS13_CR_MSG_LEN);
    server_zeroize_flight_preserving(c, flight_out);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  if (server_protect_hs_tx_preserving(c, cr_msg, TLS13_CR_MSG_LEN,
                                      TLS13_CT_HANDSHAKE,
                                      cr_aad, cr_enc, &cr_enc_len) != 0) {
    server_zero_preserving(c, cr_msg, TLS13_CR_MSG_LEN);
    server_zeroize_flight_preserving(c, flight_out);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  server_zero_preserving(c, cr_msg, TLS13_CR_MSG_LEN);
  server_store_cr_flight_preserving(c, cr_aad, cr_enc, cr_enc_len, flight_out);
  return TLS13_OK;
}

/*@
  requires \valid_read(cert_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid_read(cert_enc + (0 .. TLS13_CERT_MSG_LEN + GCM_TAG_BYTES));
  requires \valid(flight_out);
  requires \separated(flight_out, cert_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \separated(flight_out, cert_enc + (0 .. TLS13_CERT_MSG_LEN + GCM_TAG_BYTES));
  terminates \true;
  exits \false;
  assigns *flight_out;
  ensures flight_out->has_cert_req == has_cr;
*/
static void server_store_cert_flight_raw(
    const uint8_t cert_aad[TLS13_RECORD_AAD_BYTES],
    const uint8_t cert_enc[TLS13_CERT_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t cert_enc_len,
    uint8_t has_cr,
    tls13_server_flight_t *flight_out) {
  server_copy_opaque(flight_out->cert_aad, cert_aad, TLS13_RECORD_AAD_BYTES);
  server_copy_opaque(flight_out->cert_enc, cert_enc, TLS13_CERT_MSG_LEN + 1U + GCM_TAG_BYTES);
  flight_out->cert_enc_len = cert_enc_len;
  flight_out->has_cert_req = has_cr;
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid_read(cert_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid_read(cert_enc + (0 .. TLS13_CERT_MSG_LEN + GCM_TAG_BYTES));
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  requires \separated(flight_out, cert_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \separated(flight_out, cert_enc + (0 .. TLS13_CERT_MSG_LEN + GCM_TAG_BYTES));
  terminates \true;
  exits \false;
  assigns *flight_out;
  ensures flight_out->has_cert_req == \old(c->require_client_auth);
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->hs_keys_active == \old(c->hs_keys_active) &&
          c->require_client_auth == \old(c->require_client_auth) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned);
  ensures Tls13ConnValid{Here}(c);
*/
static void server_store_cert_flight_preserving(
    const tls13_conn_t *c,
    const uint8_t cert_aad[TLS13_RECORD_AAD_BYTES],
    const uint8_t cert_enc[TLS13_CERT_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t cert_enc_len,
    tls13_server_flight_t *flight_out) {
  server_store_cert_flight_raw(cert_aad, cert_enc, cert_enc_len,
                               c->require_client_auth, flight_out);
  //@ ghost server_lemma_conn_valid(c);
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CH &&
           c->ephem_active == 0U &&
           c->hs_keys_active == 1U;
  requires \valid_read(server_pk + (0 .. MLDSA_PK_BYTES - 1));
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  requires \separated(c, flight_out, server_pk + (0 .. MLDSA_PK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns *c, *flight_out;
  ensures \result == TLS13_OK || \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_SERVER &&
     c->state == TLS13_ST_S_WAIT_CH &&
     c->ephem_active == 0U &&
     c->hs_keys_active == 1U &&
     c->require_client_auth == \old(c->require_client_auth) &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
     flight_out->has_cert_req == \old(c->require_client_auth));
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_emit_cert_record(tls13_conn_t *c,
                                   const uint8_t server_pk[MLDSA_PK_BYTES],
                                   tls13_server_flight_t *flight_out) {
  uint8_t cert_msg[TLS13_CERT_MSG_LEN];
  uint8_t cert_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t cert_enc[TLS13_CERT_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t cert_enc_len = 0U;

  tls13_encode_certificate(server_pk, cert_msg);
  if (tls13_transcript_update(c, cert_msg, TLS13_CERT_MSG_LEN) != TLS13_OK) {
    server_zero_preserving(c, cert_msg, TLS13_CERT_MSG_LEN);
    server_zeroize_flight_preserving(c, flight_out);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  if (server_protect_hs_tx_preserving(c, cert_msg, TLS13_CERT_MSG_LEN,
                                      TLS13_CT_HANDSHAKE,
                                      cert_aad, cert_enc, &cert_enc_len) != 0) {
    server_zero_preserving(c, cert_msg, TLS13_CERT_MSG_LEN);
    server_zeroize_flight_preserving(c, flight_out);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  server_zero_preserving(c, cert_msg, TLS13_CERT_MSG_LEN);
  server_store_cert_flight_preserving(c, cert_aad, cert_enc, cert_enc_len, flight_out);
  return TLS13_OK;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CH &&
           c->ephem_active == 0U &&
           c->hs_keys_active == 1U;
  requires \valid_read(server_pk + (0 .. MLDSA_PK_BYTES - 1));
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  requires \separated(c, flight_out, server_pk + (0 .. MLDSA_PK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns *c, *flight_out;
  ensures \result == TLS13_OK || \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_SERVER &&
     c->state == TLS13_ST_S_WAIT_CH &&
     c->ephem_active == 0U &&
     c->hs_keys_active == 1U &&
     c->require_client_auth == \old(c->require_client_auth) &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
     flight_out->has_cert_req == \old(c->require_client_auth));
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_emit_ee_cr_cert(tls13_conn_t *c,
                                  const uint8_t server_pk[MLDSA_PK_BYTES],
                                  tls13_server_flight_t *flight_out) {
  if (server_emit_ee_record(c, flight_out) != TLS13_OK) {
    return TLS13_ERR_CRYPTO;
  }
  if (c->require_client_auth != 0U) {
    if (server_emit_cr_record(c, flight_out) != TLS13_OK) {
      return TLS13_ERR_CRYPTO;
    }
  }
  return server_emit_cert_record(c, server_pk, flight_out);
}

/*@
  requires \valid_read(cv_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid_read(cv_enc + (0 .. TLS13_CV_MSG_LEN + GCM_TAG_BYTES));
  requires \valid(flight_out);
  requires \separated(flight_out, cv_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \separated(flight_out, cv_enc + (0 .. TLS13_CV_MSG_LEN + GCM_TAG_BYTES));
  terminates \true;
  exits \false;
  assigns *flight_out;
*/
static void server_store_cv_flight_raw(
    const uint8_t cv_aad[TLS13_RECORD_AAD_BYTES],
    const uint8_t cv_enc[TLS13_CV_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t cv_enc_len,
    tls13_server_flight_t *flight_out) {
  server_copy_opaque(flight_out->cv_aad, cv_aad, TLS13_RECORD_AAD_BYTES);
  server_copy_opaque(flight_out->cv_enc, cv_enc, TLS13_CV_MSG_LEN + 1U + GCM_TAG_BYTES);
  flight_out->cv_enc_len = cv_enc_len;
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid_read(cv_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid_read(cv_enc + (0 .. TLS13_CV_MSG_LEN + GCM_TAG_BYTES));
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  requires \separated(flight_out, cv_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \separated(flight_out, cv_enc + (0 .. TLS13_CV_MSG_LEN + GCM_TAG_BYTES));
  terminates \true;
  exits \false;
  assigns *flight_out;
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->hs_keys_active == \old(c->hs_keys_active) &&
          c->require_client_auth == \old(c->require_client_auth) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned);
  ensures Tls13ConnValid{Here}(c);
*/
static void server_store_cv_flight_preserving(
    const tls13_conn_t *c,
    const uint8_t cv_aad[TLS13_RECORD_AAD_BYTES],
    const uint8_t cv_enc[TLS13_CV_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t cv_enc_len,
    tls13_server_flight_t *flight_out) {
  server_store_cv_flight_raw(cv_aad, cv_enc, cv_enc_len, flight_out);
  //@ ghost server_lemma_conn_valid(c);
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CH &&
           c->ephem_active == 0U &&
           c->hs_keys_active == 1U;
  requires \valid_read(server_sk + (0 .. MLDSA_SK_BYTES - 1));
  requires \valid_read(server_sig_rnd + (0 .. MLDSA_RNDBYTES - 1));
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  requires \separated(c, flight_out, server_sk + (0 .. MLDSA_SK_BYTES - 1));
  requires \separated(c, flight_out, server_sig_rnd + (0 .. MLDSA_RNDBYTES - 1));
  terminates \true;
  exits \false;
  assigns *c, *flight_out;
  ensures \result == TLS13_OK || \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_SERVER &&
     c->state == TLS13_ST_S_WAIT_CH &&
     c->ephem_active == 0U &&
     c->hs_keys_active == 1U &&
     c->require_client_auth == \old(c->require_client_auth) &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned));
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_emit_cv_record(tls13_conn_t *c,
                                 const uint8_t server_sk[MLDSA_SK_BYTES],
                                 const uint8_t server_sig_rnd[MLDSA_RNDBYTES],
                                 tls13_server_flight_t *flight_out) {
  uint8_t th[TLS13_SHA384_HASH_LEN];
  uint8_t cv_in[TLS13_CV_INPUT_LEN];
  uint8_t sig_buf[MLDSA_SIG_BYTES];
  uint8_t cv_msg[TLS13_CV_MSG_LEN];
  uint8_t cv_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t cv_enc[TLS13_CV_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t cv_enc_len = 0U;

  server_transcript_snapshot_preserving(c, th);
  tls13_build_cv_input(1U, th, cv_in);
  server_zero_preserving(c, th, TLS13_SHA384_HASH_LEN);

  if (server_mldsa_sign_cv(sig_buf, server_sk, cv_in, server_sig_rnd) != 0) {
    server_zero_preserving(c, cv_in, TLS13_CV_INPUT_LEN);
    server_zero_preserving(c, sig_buf, MLDSA_SIG_BYTES);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  tls13_encode_certificate_verify(sig_buf, cv_msg);
  server_zero_preserving(c, cv_in, TLS13_CV_INPUT_LEN);
  server_zero_preserving(c, sig_buf, MLDSA_SIG_BYTES);

  if (tls13_transcript_update(c, cv_msg, TLS13_CV_MSG_LEN) != TLS13_OK) {
    server_zero_preserving(c, cv_msg, TLS13_CV_MSG_LEN);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  if (server_protect_hs_tx_preserving(c, cv_msg, TLS13_CV_MSG_LEN,
                                      TLS13_CT_HANDSHAKE,
                                      cv_aad, cv_enc, &cv_enc_len) != 0) {
    server_zero_preserving(c, cv_msg, TLS13_CV_MSG_LEN);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  server_zero_preserving(c, cv_msg, TLS13_CV_MSG_LEN);
  server_store_cv_flight_preserving(c, cv_aad, cv_enc, cv_enc_len, flight_out);
  return TLS13_OK;
}

/*@
  requires \valid_read(sf_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid_read(sf_enc + (0 .. TLS13_FINISHED_MSG_LEN + GCM_TAG_BYTES));
  requires \valid_read(vd_tmp + (0 .. TLS13_FINISHED_LEN - 1));
  requires \valid(flight_out);
  requires \separated(flight_out, sf_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \separated(flight_out, sf_enc + (0 .. TLS13_FINISHED_MSG_LEN + GCM_TAG_BYTES));
  requires \separated(flight_out, vd_tmp + (0 .. TLS13_FINISHED_LEN - 1));
  terminates \true;
  exits \false;
  assigns *flight_out;
  ensures flight_out->has_cert_req == has_cr;
*/
static void server_store_sf_flight_raw(
    const uint8_t sf_aad[TLS13_RECORD_AAD_BYTES],
    const uint8_t sf_enc[TLS13_FINISHED_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t sf_enc_len,
    const uint8_t vd_tmp[TLS13_FINISHED_LEN],
    uint8_t has_cr,
    tls13_server_flight_t *flight_out) {
  server_copy_opaque(flight_out->sf_aad, sf_aad, TLS13_RECORD_AAD_BYTES);
  server_copy_opaque(flight_out->sf_enc, sf_enc, TLS13_FINISHED_MSG_LEN + 1U + GCM_TAG_BYTES);
  flight_out->sf_enc_len = sf_enc_len;
  server_copy_opaque(flight_out->server_verify_data, vd_tmp, TLS13_FINISHED_LEN);
  flight_out->has_cert_req = has_cr;
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid_read(sf_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid_read(sf_enc + (0 .. TLS13_FINISHED_MSG_LEN + GCM_TAG_BYTES));
  requires \valid_read(vd_tmp + (0 .. TLS13_FINISHED_LEN - 1));
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  requires \separated(flight_out, sf_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \separated(flight_out, sf_enc + (0 .. TLS13_FINISHED_MSG_LEN + GCM_TAG_BYTES));
  requires \separated(flight_out, vd_tmp + (0 .. TLS13_FINISHED_LEN - 1));
  terminates \true;
  exits \false;
  assigns *flight_out;
  ensures flight_out->has_cert_req == \old(c->require_client_auth);
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->hs_keys_active == \old(c->hs_keys_active) &&
          c->require_client_auth == \old(c->require_client_auth) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned);
  ensures Tls13ConnValid{Here}(c);
*/
static void server_store_sf_flight_preserving(
    const tls13_conn_t *c,
    const uint8_t sf_aad[TLS13_RECORD_AAD_BYTES],
    const uint8_t sf_enc[TLS13_FINISHED_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t sf_enc_len,
    const uint8_t vd_tmp[TLS13_FINISHED_LEN],
    tls13_server_flight_t *flight_out) {
  server_store_sf_flight_raw(sf_aad, sf_enc, sf_enc_len, vd_tmp,
                             c->require_client_auth, flight_out);
  //@ ghost server_lemma_conn_valid(c);
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CH &&
           c->ephem_active == 0U &&
           c->hs_keys_active == 1U;
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  terminates \true;
  exits \false;
  assigns *c, *flight_out;
  ensures \result == TLS13_OK || \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_SERVER &&
     c->state == TLS13_ST_S_WAIT_CH &&
     c->ephem_active == 0U &&
     c->hs_keys_active == 1U &&
     c->require_client_auth == \old(c->require_client_auth) &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
     flight_out->has_cert_req == \old(c->require_client_auth));
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_emit_sf_record(tls13_conn_t *c,
                                 tls13_server_flight_t *flight_out) {
  uint8_t th[TLS13_SHA384_HASH_LEN];
  uint8_t vd_tmp[TLS13_FINISHED_LEN];
  uint8_t sf_msg[TLS13_FINISHED_MSG_LEN];
  uint8_t sf_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t sf_enc[TLS13_FINISHED_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t sf_enc_len = 0U;

  server_transcript_snapshot_preserving(c, th);
  tls13_compute_finished(c->server_hs_traffic_secret, th, vd_tmp);
  server_zero_preserving(c, th, TLS13_SHA384_HASH_LEN);

  tls13_encode_finished(vd_tmp, sf_msg);
  if (tls13_transcript_update(c, sf_msg, TLS13_FINISHED_MSG_LEN) != TLS13_OK) {
    server_zero_preserving(c, vd_tmp, TLS13_FINISHED_LEN);
    server_zero_preserving(c, sf_msg, TLS13_FINISHED_MSG_LEN);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  if (server_protect_hs_tx_preserving(c, sf_msg, TLS13_FINISHED_MSG_LEN,
                                      TLS13_CT_HANDSHAKE,
                                      sf_aad, sf_enc, &sf_enc_len) != 0) {
    server_zero_preserving(c, vd_tmp, TLS13_FINISHED_LEN);
    server_zero_preserving(c, sf_msg, TLS13_FINISHED_MSG_LEN);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  server_zero_preserving(c, sf_msg, TLS13_FINISHED_MSG_LEN);
  server_store_sf_flight_preserving(c, sf_aad, sf_enc, sf_enc_len, vd_tmp, flight_out);
  server_zero_preserving(c, vd_tmp, TLS13_FINISHED_LEN);
  return TLS13_OK;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CH &&
           c->ephem_active == 0U &&
           c->hs_keys_active == 1U;
  requires \valid_read(server_sk + (0 .. MLDSA_SK_BYTES - 1));
  requires \valid_read(server_sig_rnd + (0 .. MLDSA_RNDBYTES - 1));
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  requires \separated(c, flight_out, server_sk + (0 .. MLDSA_SK_BYTES - 1));
  requires \separated(c, flight_out, server_sig_rnd + (0 .. MLDSA_RNDBYTES - 1));
  terminates \true;
  exits \false;
  assigns *c, *flight_out;
  ensures \result == TLS13_OK || \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_SERVER &&
     c->state == TLS13_ST_S_WAIT_CH &&
     c->ephem_active == 0U &&
     c->hs_keys_active == 1U &&
     c->require_client_auth == \old(c->require_client_auth) &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
     flight_out->has_cert_req == \old(c->require_client_auth));
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_emit_cv_and_sf(tls13_conn_t *c,
                                 const uint8_t server_sk[MLDSA_SK_BYTES],
                                 const uint8_t server_sig_rnd[MLDSA_RNDBYTES],
                                 tls13_server_flight_t *flight_out) {
  if (server_emit_cv_record(c, server_sk, server_sig_rnd, flight_out) != TLS13_OK) {
    return TLS13_ERR_CRYPTO;
  }
  return server_emit_sf_record(c, flight_out);
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CH &&
           c->ephem_active == 0U;
  requires ch_len == TLS13_CH_MSG_LEN ==>
    \valid_read(ch_msg + (0 .. TLS13_CH_MSG_LEN - 1));
  requires \valid_read(server_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \valid(cli_share_out + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  requires \separated(c, cli_share_out + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  requires ch_len == TLS13_CH_MSG_LEN ==>
    \separated(c, cli_share_out + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1),
               ch_msg + (0 .. TLS13_CH_MSG_LEN - 1));
  requires \separated(c, cli_share_out + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1),
                      server_random + (0 .. TLS13_RANDOM_LEN - 1));
  terminates \true;
  exits \false;
  assigns *c, cli_share_out[0 .. HYBRID_CLIENT_SHARE_BYTES - 1];
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_UNSUPPORTED_VERSION ||
          \result == TLS13_ERR_UNSUPPORTED_CIPHER ||
          \result == TLS13_ERR_UNSUPPORTED_GROUP ||
          \result == TLS13_ERR_UNSUPPORTED_SIGALG ||
          \result == TLS13_ERR_HRR_REJECTED ||
          \result == TLS13_ERR_DOWNGRADE ||
          \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_SERVER &&
     c->state == TLS13_ST_S_WAIT_CH &&
     c->ephem_active == 0U &&
     c->require_client_auth == \old(c->require_client_auth) &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
     Tls13ClientHelloValid{Pre}(ch_msg, ch_len) &&
     Tls13ServerRandomValid{Pre}(server_random));
  ensures \result != TLS13_OK ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_decode_ch_stage(
    tls13_conn_t *c,
    const uint8_t *ch_msg,
    uint32_t ch_len,
    const uint8_t server_random[TLS13_RANDOM_LEN],
    uint8_t cli_share_out[HYBRID_CLIENT_SHARE_BYTES]) {
  uint8_t cli_random[TLS13_RANDOM_LEN];
  int rc;

  rc = tls13_check_server_random(server_random);
  if (rc != TLS13_OK) {
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return rc;
  }

  rc = tls13_decode_client_hello(ch_msg, ch_len, cli_random, cli_share_out);
  if (rc != TLS13_OK) {
    uint8_t alert = (rc == TLS13_ERR_UNSUPPORTED_VERSION)
                      ? TLS13_ALERT_PROTOCOL_VERSION
                      : TLS13_ALERT_ILLEGAL_PARAMETER;
    //@ ghost server_lemma_conn_valid(c);
    server_zero_preserving(c, cli_random, TLS13_RANDOM_LEN);
    server_zero_preserving(c, cli_share_out, HYBRID_CLIENT_SHARE_BYTES);
    server_abort(c, alert);
    return rc;
  }
  //@ ghost server_lemma_conn_valid(c);

  if (server_validate_client_share(cli_share_out) != 0) {
    server_zero_preserving(c, cli_random, TLS13_RANDOM_LEN);
    server_zero_preserving(c, cli_share_out, HYBRID_CLIENT_SHARE_BYTES);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }

  server_set_randoms(c, cli_random, server_random);
  server_zero_preserving(c, cli_random, TLS13_RANDOM_LEN);

  if (tls13_transcript_update(c, ch_msg, ch_len) != TLS13_OK) {
    server_zero_preserving(c, cli_share_out, HYBRID_CLIENT_SHARE_BYTES);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  return TLS13_OK;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CH &&
           c->ephem_active == 0U;
  requires \valid_read(server_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \valid_read(server_ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid_read(mlkem_m + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid_read(cli_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  requires \separated(c, flight_out, server_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \separated(c, flight_out, server_ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \separated(c, flight_out, mlkem_m + (0 .. MLKEM_SEED_BYTES - 1));
  requires \separated(c, flight_out, cli_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  terminates \true;
  exits \false;
  assigns *c, *flight_out;
  ensures \result == TLS13_OK || \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_SERVER &&
     c->state == TLS13_ST_S_WAIT_CH &&
     c->ephem_active == 0U &&
     c->hs_keys_active == 1U &&
     c->require_client_auth == \old(c->require_client_auth) &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned));
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_encaps_and_sh_stage(
    tls13_conn_t *c,
    const uint8_t server_random[TLS13_RANDOM_LEN],
    const uint8_t server_ec_sk[P384_SCALAR_BYTES],
    const uint8_t mlkem_m[MLKEM_SEED_BYTES],
    const uint8_t cli_share[HYBRID_CLIENT_SHARE_BYTES],
    tls13_server_flight_t *flight_out) {
  uint8_t srv_share[HYBRID_SERVER_SHARE_BYTES];
  uint8_t hybrid_ss[HYBRID_SS_BYTES];
  uint8_t sh_tmp[TLS13_SH_MSG_LEN];
  uint8_t ch_sh_tmp[TLS13_SHA384_HASH_LEN];

  if (server_hybrid_encaps(server_ec_sk, mlkem_m, cli_share,
                           srv_share, hybrid_ss) != 0) {
    //@ ghost server_lemma_conn_valid(c);
    server_zero_preserving(c, srv_share, HYBRID_SERVER_SHARE_BYTES);
    server_zero_preserving(c, hybrid_ss, HYBRID_SS_BYTES);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  //@ ghost server_lemma_conn_valid(c);

  tls13_encode_server_hello(server_random, srv_share, sh_tmp);
  //@ ghost server_lemma_conn_valid(c);
  server_zero_preserving(c, srv_share, HYBRID_SERVER_SHARE_BYTES);

  if (tls13_transcript_update(c, sh_tmp, TLS13_SH_MSG_LEN) != TLS13_OK) {
    server_zero_preserving(c, sh_tmp, TLS13_SH_MSG_LEN);
    server_zero_preserving(c, hybrid_ss, HYBRID_SS_BYTES);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }

  server_transcript_snapshot_preserving(c, ch_sh_tmp);
  server_install_hs_keys(c, hybrid_ss, ch_sh_tmp);
  server_zero_preserving(c, hybrid_ss, HYBRID_SS_BYTES);

  server_copy_preserving(c, flight_out->sh_msg, sh_tmp, TLS13_SH_MSG_LEN);
  server_copy_preserving(c, flight_out->ch_sh_hash, ch_sh_tmp, TLS13_SHA384_HASH_LEN);
  server_zero_preserving(c, sh_tmp, TLS13_SH_MSG_LEN);
  server_zero_preserving(c, ch_sh_tmp, TLS13_SHA384_HASH_LEN);
  return TLS13_OK;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CH &&
           c->ephem_active == 0U &&
           c->hs_keys_active == 1U;
  terminates \true;
  exits \false;
  assigns *c;
  ensures c->role == TLS13_ROLE_SERVER &&
          c->hs_keys_active == 1U &&
          c->app_keys_active == 1U &&
          c->require_client_auth == \old(c->require_client_auth) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
          Tls13EphemScrubbed{Here}(c) &&
          c->state == (\old(c->require_client_auth) != 0U
                         ? TLS13_ST_S_WAIT_CLIENT_CERT
                         : TLS13_ST_S_WAIT_CLIENT_FIN);
  ensures Tls13ConnValid{Here}(c);
*/
static void server_install_app_keys_and_advance(tls13_conn_t *c) {
  uint8_t sf_th[TLS13_SHA384_HASH_LEN];
  tls13_app_keys_t app_keys;
  tls13_transcript_snapshot(c, sf_th);
  (void)tls13_derive_app_keys(c->handshake_secret, sf_th, &app_keys);
  server_copy_opaque(c->sf_transcript_hash, sf_th, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(sf_th, TLS13_SHA384_HASH_LEN);
  server_copy_opaque(c->master_secret, app_keys.master_secret,
                     TLS13_SHA384_HASH_LEN);
  server_copy_opaque(c->client_app_traffic_secret,
                     app_keys.client_app_traffic_secret_0,
                     TLS13_SHA384_HASH_LEN);
  server_copy_opaque(c->server_app_traffic_secret,
                     app_keys.server_app_traffic_secret_0,
                     TLS13_SHA384_HASH_LEN);
  server_copy_opaque(c->app_tx_aead.key, app_keys.server_app_keys.key,
                     AES256_KEY_BYTES);
  server_copy_opaque(c->app_tx_aead.iv, app_keys.server_app_keys.iv,
                     GCM_IV96_BYTES);
  c->app_tx_aead.seq = 0ULL;
  server_copy_opaque(c->app_rx_aead.key, app_keys.client_app_keys.key,
                     AES256_KEY_BYTES);
  server_copy_opaque(c->app_rx_aead.iv, app_keys.client_app_keys.iv,
                     GCM_IV96_BYTES);
  c->app_rx_aead.seq = 0ULL;
  c->app_keys_active = 1U;
  {
    uint8_t next_state = TLS13_ST_S_WAIT_CLIENT_FIN;
    if (c->require_client_auth != 0U) {
      next_state = TLS13_ST_S_WAIT_CLIENT_CERT;
    }
    c->state = next_state;
  }
  //@ ghost server_lemma_conn_valid(c);
  server_zeroize_app_keys_tmp_preserving(c, &app_keys);
}

/* ============================================================================
 * Per-Message Server Client-Flight-3 Record Handlers
 * ============================================================================ */

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CLIENT_CERT &&
           c->hs_keys_active == 1U &&
           c->app_keys_active == 1U &&
           c->ephem_active == 0U;
  requires msg_len < TLS13_MAX_HS_RECORD_LEN;
  requires \valid_read(msg_buf + (0 .. TLS13_MAX_HS_RECORD_LEN - 1));
  requires \separated(c, msg_buf + (0 .. TLS13_MAX_HS_RECORD_LEN - 1));
  terminates \true;
  exits \false;
  assigns *c;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_PEER_PK_MISMATCH ||
          \result == TLS13_ERR_CRYPTO;
  ensures c->role == TLS13_ROLE_SERVER;
  ensures \result == TLS13_OK ==>
    (c->state == TLS13_ST_S_WAIT_CLIENT_CV &&
     c->peer_cert_received == 1U &&
     c->peer_pk_pinned == 1U &&
     c->require_client_auth == \old(c->require_client_auth) &&
     (\forall integer i; 0 <= i < MLDSA_PK_BYTES ==>
       c->peer_pk[i] == \old(c->expected_peer_pk[i])));
  ensures \old(c->peer_pk_pinned) == 0U ==>
    (\result == TLS13_ERR_DECODE || \result == TLS13_ERR_PEER_PK_MISMATCH);
  ensures \result != TLS13_OK ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_handle_client_cert(tls13_conn_t *c,
                                     const uint8_t msg_buf[TLS13_MAX_HS_RECORD_LEN],
                                     uint32_t msg_len) {
  uint8_t pk_buf[MLDSA_PK_BYTES];
  int rc_cert = tls13_decode_certificate(msg_buf, msg_len, pk_buf);
  if (rc_cert != TLS13_OK) {
    server_zero_preserving(c, pk_buf, MLDSA_PK_BYTES);
    server_abort(c, TLS13_ALERT_DECODE_ERROR);
    return rc_cert;
  }
  if (c->peer_pk_pinned == 0U ||
      aes256_ct_memeq(pk_buf, c->expected_peer_pk, MLDSA_PK_BYTES) != 1) {
    server_zero_preserving(c, pk_buf, MLDSA_PK_BYTES);
    server_abort(c, TLS13_ALERT_DECRYPT_ERROR);
    return TLS13_ERR_PEER_PK_MISMATCH;
  }
  /*@ assert c->peer_pk_pinned == 1U &&
             (\forall integer i; 0 <= i < MLDSA_PK_BYTES ==>
               pk_buf[i] == \at(c->expected_peer_pk[i], Pre)); */
  if (tls13_transcript_update(c, msg_buf, msg_len) != TLS13_OK) {
    server_zero_preserving(c, pk_buf, MLDSA_PK_BYTES);
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  server_copy_bytes(c->peer_pk, pk_buf, MLDSA_PK_BYTES);
  c->peer_cert_received = 1U;
  c->state = TLS13_ST_S_WAIT_CLIENT_CV;
  //@ ghost server_lemma_conn_valid(c);
  server_zero_preserving(c, pk_buf, MLDSA_PK_BYTES);
  return TLS13_OK;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CLIENT_CV &&
           c->hs_keys_active == 1U &&
           c->app_keys_active == 1U &&
           c->ephem_active == 0U;
  requires msg_len < TLS13_MAX_HS_RECORD_LEN;
  requires \valid_read(msg_buf + (0 .. TLS13_MAX_HS_RECORD_LEN - 1));
  requires \separated(c, msg_buf + (0 .. TLS13_MAX_HS_RECORD_LEN - 1));
  terminates \true;
  exits \false;
  assigns *c;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_UNSUPPORTED_SIGALG ||
          \result == TLS13_ERR_BAD_SIGNATURE ||
          \result == TLS13_ERR_CRYPTO;
  ensures c->role == TLS13_ROLE_SERVER;
  ensures \result == TLS13_OK ==>
    (c->state == TLS13_ST_S_WAIT_CLIENT_FIN &&
     c->peer_cv_verified == 1U &&
     c->peer_cert_received == \old(c->peer_cert_received) &&
     c->require_client_auth == \old(c->require_client_auth));
  ensures \result != TLS13_OK ==>
    (c->state == TLS13_ST_ERROR &&
     c->peer_cv_verified == \old(c->peer_cv_verified) &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_handle_client_cv(tls13_conn_t *c,
                                   const uint8_t msg_buf[TLS13_MAX_HS_RECORD_LEN],
                                   uint32_t msg_len) {
  uint8_t sig_buf[MLDSA_SIG_BYTES];
  uint8_t th[TLS13_SHA384_HASH_LEN];
  uint8_t cv_in[TLS13_CV_INPUT_LEN];
  int rc_cv = tls13_decode_certificate_verify(msg_buf, msg_len, sig_buf);
  if (rc_cv != TLS13_OK) {
    server_zero_preserving(c, sig_buf, MLDSA_SIG_BYTES);
    server_abort(c, TLS13_ALERT_DECODE_ERROR);
    return rc_cv;
  }
  tls13_transcript_snapshot(c, th);
  tls13_build_cv_input(0U, th, cv_in);
  if (server_mldsa_verify_cv(c->peer_pk, cv_in, sig_buf) != 0) {
    server_zero_preserving(c, cv_in, TLS13_CV_INPUT_LEN);
    server_zero_preserving(c, th, TLS13_SHA384_HASH_LEN);
    server_zero_preserving(c, sig_buf, MLDSA_SIG_BYTES);
    server_abort(c, TLS13_ALERT_DECRYPT_ERROR);
    return TLS13_ERR_BAD_SIGNATURE;
  }
  server_zero_preserving(c, cv_in, TLS13_CV_INPUT_LEN);
  server_zero_preserving(c, th, TLS13_SHA384_HASH_LEN);
  server_zero_preserving(c, sig_buf, MLDSA_SIG_BYTES);
  if (tls13_transcript_update(c, msg_buf, msg_len) != TLS13_OK) {
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  c->peer_cv_verified = 1U;
  c->state = TLS13_ST_S_WAIT_CLIENT_FIN;
  //@ ghost server_lemma_conn_valid(c);
  return TLS13_OK;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CLIENT_FIN &&
           c->hs_keys_active == 1U &&
           c->app_keys_active == 1U &&
           c->ephem_active == 0U &&
           (c->require_client_auth == 0U ||
            (c->peer_cert_received == 1U && c->peer_cv_verified == 1U));
  requires msg_len < TLS13_MAX_HS_RECORD_LEN;
  requires \valid_read(msg_buf + (0 .. TLS13_MAX_HS_RECORD_LEN - 1));
  requires \separated(c, msg_buf + (0 .. TLS13_MAX_HS_RECORD_LEN - 1));
  terminates \true;
  exits \false;
  assigns *c;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_BAD_FINISHED ||
          \result == TLS13_ERR_CRYPTO;
  ensures c->role == TLS13_ROLE_SERVER;
  ensures \result == TLS13_OK ==>
    (c->state == TLS13_ST_S_WAIT_CLIENT_FIN &&
     c->hs_keys_active == 1U &&
     c->app_keys_active == 1U &&
     c->ephem_active == 0U &&
     c->peer_fin_verified == 1U &&
     (c->require_client_auth == 0U ||
      (c->peer_cert_received == 1U && c->peer_cv_verified == 1U)) &&
     Tls13EphemScrubbed{Here}(c));
  ensures \result != TLS13_OK ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_verify_client_fin_msg(
    tls13_conn_t *c,
    const uint8_t msg_buf[TLS13_MAX_HS_RECORD_LEN],
    uint32_t msg_len) {
  uint8_t verify_data[TLS13_FINISHED_LEN];
  uint8_t th[TLS13_SHA384_HASH_LEN];
  uint8_t expected_vd[TLS13_FINISHED_LEN];
  int rc_fin = tls13_decode_finished(msg_buf, msg_len, verify_data);
  if (rc_fin != TLS13_OK) {
    server_zero_preserving(c, verify_data, TLS13_FINISHED_LEN);
    server_abort(c, TLS13_ALERT_DECODE_ERROR);
    return rc_fin;
  }
  tls13_transcript_snapshot(c, th);
  tls13_compute_finished(c->client_hs_traffic_secret, th, expected_vd);
  if (tls13_server_verify_finished_mac(verify_data, expected_vd) != TLS13_OK) {
    server_zero_preserving(c, expected_vd, TLS13_FINISHED_LEN);
    server_zero_preserving(c, verify_data, TLS13_FINISHED_LEN);
    server_zero_preserving(c, th, TLS13_SHA384_HASH_LEN);
    server_abort(c, TLS13_ALERT_DECRYPT_ERROR);
    return TLS13_ERR_BAD_FINISHED;
  }
  server_zero_preserving(c, expected_vd, TLS13_FINISHED_LEN);
  server_zero_preserving(c, verify_data, TLS13_FINISHED_LEN);
  server_zero_preserving(c, th, TLS13_SHA384_HASH_LEN);
  if (tls13_transcript_update(c, msg_buf, msg_len) != TLS13_OK) {
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  c->peer_fin_verified = 1U;
  //@ ghost server_lemma_conn_valid(c);
  return TLS13_OK;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_SERVER &&
           c->state == TLS13_ST_S_WAIT_CLIENT_FIN &&
           c->hs_keys_active == 1U &&
           c->app_keys_active == 1U &&
           c->ephem_active == 0U &&
           (c->require_client_auth == 0U ||
            (c->peer_cert_received == 1U && c->peer_cv_verified == 1U));
  requires msg_len < TLS13_MAX_HS_RECORD_LEN;
  requires \valid_read(msg_buf + (0 .. TLS13_MAX_HS_RECORD_LEN - 1));
  requires \separated(c, msg_buf + (0 .. TLS13_MAX_HS_RECORD_LEN - 1));
  terminates \true;
  exits \false;
  assigns *c;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_BAD_FINISHED ||
          \result == TLS13_ERR_CRYPTO;
  ensures c->role == TLS13_ROLE_SERVER;
  ensures \result == TLS13_OK ==>
    (c->state == TLS13_ST_CONNECTED &&
     c->peer_fin_verified == 1U &&
     c->pending_key_update_tx == 0U &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13BytesZero{Here}(&c->master_secret[0], TLS13_SHA384_HASH_LEN) &&
     Tls13BytesZero{Here}(&c->sf_transcript_hash[0], TLS13_SHA384_HASH_LEN) &&
     c->app_keys_active == 1U);
  ensures \result != TLS13_OK ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_handle_client_fin(tls13_conn_t *c,
                                    const uint8_t msg_buf[TLS13_MAX_HS_RECORD_LEN],
                                    uint32_t msg_len) {
  int rc = server_verify_client_fin_msg(c, msg_buf, msg_len);
  if (rc != TLS13_OK) {
    return rc;
  }
  tls13_conn_zeroize_hs_keys(c);
  aes256_secure_zero(c->master_secret, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(c->sf_transcript_hash, TLS13_SHA384_HASH_LEN);
  /*@ assert Tls13BytesZero{Here}(&c->ephem_ec_sk[0], P384_SCALAR_BYTES); */
  /*@ assert Tls13BytesZero{Here}(&c->ephem_mlkem_dk[0], MLKEM_DK_BYTES); */
  /*@ assert Tls13HsKeysScrubbed{Here}(c); */
  /*@ assert Tls13BytesZero{Here}(&c->master_secret[0], TLS13_SHA384_HASH_LEN); */
  /*@ assert Tls13BytesZero{Here}(&c->sf_transcript_hash[0], TLS13_SHA384_HASH_LEN); */
  c->pending_key_update_tx = 0U;
  c->state = TLS13_ST_CONNECTED;
  //@ ghost server_lemma_connected(c);
  return TLS13_OK;
}

/* ============================================================================
 * Public Layer 4 Server Handshake FSM API
 * ============================================================================ */

int tls13_server_recv_client_hello(
    tls13_conn_t *c,
    const uint8_t *ch_msg,
    uint32_t ch_len,
    const uint8_t server_random[TLS13_RANDOM_LEN],
    const uint8_t server_ec_sk[P384_SCALAR_BYTES],
    const uint8_t mlkem_m[MLKEM_SEED_BYTES],
    const uint8_t server_pk[MLDSA_PK_BYTES],
    const uint8_t server_sk[MLDSA_SK_BYTES],
    const uint8_t server_sig_rnd[MLDSA_RNDBYTES],
    tls13_server_flight_t *flight_out) {
  uint8_t cli_share[HYBRID_CLIENT_SHARE_BYTES];
  int rc;

  if (c->role != TLS13_ROLE_SERVER ||
      c->state != TLS13_ST_S_WAIT_CH ||
      c->ephem_active != 0U) {
    server_zeroize_flight_preserving(c, flight_out);
    return TLS13_ERR_STATE;
  }

  rc = server_decode_ch_stage(c, ch_msg, ch_len, server_random, cli_share);
  if (rc != TLS13_OK) {
    server_zeroize_flight_preserving(c, flight_out);
    return rc;
  }

  server_zeroize_flight_preserving(c, flight_out);

  rc = server_encaps_and_sh_stage(c, server_random, server_ec_sk, mlkem_m,
                                  cli_share, flight_out);
  server_zero_preserving(c, cli_share, HYBRID_CLIENT_SHARE_BYTES);
  if (rc != TLS13_OK) {
    return rc;
  }

  if (server_emit_ee_cr_cert(c, server_pk, flight_out) != TLS13_OK) {
    return TLS13_ERR_CRYPTO;
  }
  if (server_emit_cv_and_sf(c, server_sk, server_sig_rnd, flight_out) != TLS13_OK) {
    server_zeroize_flight_preserving(c, flight_out);
    return TLS13_ERR_CRYPTO;
  }

  server_install_app_keys_and_advance(c);
  return TLS13_OK;
}

int tls13_server_recv_client_record(tls13_conn_t *c,
                                    const uint8_t aad[TLS13_RECORD_AAD_BYTES],
                                    const uint8_t *enc,
                                    uint32_t enc_len) {
  uint8_t msg_buf[TLS13_MAX_HS_RECORD_LEN];
  uint32_t msg_len = 0U;
  uint8_t ctype = 0U;
  uint8_t msg_type;
  int rc;

  if (c->role != TLS13_ROLE_SERVER ||
      c->hs_keys_active == 0U ||
      c->app_keys_active == 0U ||
      c->ephem_active != 0U) {
    return TLS13_ERR_STATE;
  }
  if (c->state != TLS13_ST_S_WAIT_CLIENT_CERT &&
      c->state != TLS13_ST_S_WAIT_CLIENT_CV &&
      c->state != TLS13_ST_S_WAIT_CLIENT_FIN) {
    return TLS13_ERR_STATE;
  }
  if (c->state == TLS13_ST_S_WAIT_CLIENT_FIN && c->require_client_auth != 0U) {
    if (c->peer_cert_received == 0U || c->peer_cv_verified == 0U) {
      return TLS13_ERR_STATE;
    }
  }

  if (enc_len < GCM_TAG_BYTES + 1U) {
    server_abort(c, TLS13_ALERT_BAD_RECORD_MAC);
    return TLS13_ERR_BAD_RECORD_MAC;
  }
  if (enc_len > TLS13_MAX_HS_RECORD_LEN) {
    server_abort(c, TLS13_ALERT_RECORD_OVERFLOW);
    return TLS13_ERR_DECODE;
  }

  if (server_unprotect_record(&c->hs_rx_aead, aad, enc, enc_len,
                              msg_buf, TLS13_MAX_HS_RECORD_LEN,
                              &msg_len, &ctype) != 0) {
    //@ ghost server_lemma_conn_valid(c);
    server_zero_preserving(c, msg_buf, TLS13_MAX_HS_RECORD_LEN);
    server_abort(c, TLS13_ALERT_BAD_RECORD_MAC);
    return TLS13_ERR_BAD_RECORD_MAC;
  }
  //@ ghost server_lemma_conn_valid(c);

  if (ctype == TLS13_CT_ALERT) {
    uint8_t al_lvl = 0U;
    uint8_t al_desc = 0U;
    int rc_al = tls13_decode_alert(msg_buf, msg_len, &al_lvl, &al_desc);
    server_zero_preserving(c, msg_buf, TLS13_MAX_HS_RECORD_LEN);
    if (rc_al != TLS13_OK) {
      server_abort(c, TLS13_ALERT_DECODE_ERROR);
      return TLS13_ERR_DECODE;
    }
    server_abort(c, al_desc);
    return TLS13_ERR_ALERT_RECEIVED;
  }

  if (ctype != TLS13_CT_HANDSHAKE || msg_len < TLS13_HS_HDR_LEN) {
    server_zero_preserving(c, msg_buf, TLS13_MAX_HS_RECORD_LEN);
    server_abort(c, TLS13_ALERT_UNEXPECTED_MESSAGE);
    return TLS13_ERR_UNEXPECTED_MSG;
  }

  msg_type = msg_buf[0];
  if (tls13_server_hs_msg_allowed(c->state, msg_type) != 1) {
    server_zero_preserving(c, msg_buf, TLS13_MAX_HS_RECORD_LEN);
    server_abort(c, TLS13_ALERT_UNEXPECTED_MESSAGE);
    return TLS13_ERR_UNEXPECTED_MSG;
  }

  if (c->state == TLS13_ST_S_WAIT_CLIENT_CERT) {
    rc = server_handle_client_cert(c, msg_buf, msg_len);
  } else if (c->state == TLS13_ST_S_WAIT_CLIENT_CV) {
    rc = server_handle_client_cv(c, msg_buf, msg_len);
  } else {
    rc = server_handle_client_fin(c, msg_buf, msg_len);
  }

  server_zero_preserving(c, msg_buf, TLS13_MAX_HS_RECORD_LEN);
  return rc;
}

/* ============================================================================
 * Shared Post-Handshake Application Data, KeyUpdate, and CloseNotify APIs
 * ============================================================================ */

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->state == TLS13_ST_CONNECTED && c->app_keys_active == 1U;
  requires content_len <= TLS13_MAX_APP_PAYLOAD_LEN;
  requires content_type != 0U;
  requires content_len > 0U ==> \valid_read(content + (0 .. content_len - 1));
  requires \valid(aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid(enc_out + (0 .. content_len + GCM_TAG_BYTES));
  requires \valid(enc_len_out);
  requires \separated(c,
                      aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1),
                      enc_out + (0 .. content_len + GCM_TAG_BYTES),
                      enc_len_out);
  requires content_len > 0U ==>
    \separated(content + (0 .. content_len - 1),
               c,
               aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1),
               enc_out + (0 .. content_len + GCM_TAG_BYTES),
               enc_len_out);
  terminates \true;
  exits \false;
  assigns c->app_tx_aead.seq,
          aad_out[0 .. TLS13_RECORD_AAD_BYTES - 1],
          enc_out[0 .. content_len + GCM_TAG_BYTES],
          *enc_len_out;
  ensures \result == 0 || \result == -1;
  ensures c->role == \old(c->role) &&
          c->state == TLS13_ST_CONNECTED &&
          c->app_keys_active == 1U &&
          c->key_updates_tx == \old(c->key_updates_tx) &&
          c->pending_key_update_tx == \old(c->pending_key_update_tx);
  ensures \result == 0 ==>
    (c->app_tx_aead.seq == \old(c->app_tx_aead.seq) + 1ULL &&
     *enc_len_out == content_len + 1U + GCM_TAG_BYTES &&
     TLS13_AadValid{Here}(aad_out, *enc_len_out));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_protect_app_tx_preserving(
    tls13_conn_t *c,
    const uint8_t *content,
    uint32_t content_len,
    uint8_t content_type,
    uint8_t aad_out[TLS13_RECORD_AAD_BYTES],
    uint8_t *enc_out,
    uint32_t *enc_len_out) {
  int rc = server_protect_record(&c->app_tx_aead, content, content_len,
                                 content_type, aad_out, enc_out, enc_len_out);
  //@ ghost server_lemma_conn_valid(c);
  return rc;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->state == TLS13_ST_CONNECTED && c->app_keys_active == 1U;
  requires \valid_read(aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires enc_len >= GCM_TAG_BYTES + 1U &&
           enc_len <= TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES;
  requires \valid_read(enc_in + (0 .. enc_len - 1));
  requires \valid(content_out + (0 .. TLS13_MAX_APP_PAYLOAD_LEN + GCM_TAG_BYTES));
  requires \valid(content_len_out);
  requires \valid(content_type_out);
  requires \separated(c,
                      aad + (0 .. TLS13_RECORD_AAD_BYTES - 1),
                      content_out + (0 .. TLS13_MAX_APP_PAYLOAD_LEN + GCM_TAG_BYTES),
                      content_len_out,
                      content_type_out);
  requires \separated(enc_in + (0 .. enc_len - 1),
                      c,
                      content_out + (0 .. TLS13_MAX_APP_PAYLOAD_LEN + GCM_TAG_BYTES),
                      content_len_out,
                      content_type_out);
  terminates \true;
  exits \false;
  assigns c->app_rx_aead.seq,
          content_out[0 .. TLS13_MAX_APP_PAYLOAD_LEN + GCM_TAG_BYTES],
          *content_len_out,
          *content_type_out;
  ensures \result == 0 || \result == -1;
  ensures c->role == \old(c->role) &&
          c->state == TLS13_ST_CONNECTED &&
          c->app_keys_active == 1U &&
          c->key_updates_rx == \old(c->key_updates_rx) &&
          c->pending_key_update_tx == \old(c->pending_key_update_tx);
  ensures \result == 0 ==>
    (TLS13_AadValid{Pre}(aad, enc_len) &&
     c->app_rx_aead.seq == \old(c->app_rx_aead.seq) + 1ULL &&
     *content_type_out != 0U &&
     *content_len_out < enc_len - GCM_TAG_BYTES &&
     *content_len_out < TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES);
  ensures Tls13ConnValid{Here}(c);
*/
static int server_unprotect_app_rx_preserving(
    tls13_conn_t *c,
    const uint8_t aad[TLS13_RECORD_AAD_BYTES],
    const uint8_t *enc_in,
    uint32_t enc_len,
    uint8_t content_out[TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES],
    uint32_t *content_len_out,
    uint8_t *content_type_out) {
  int rc = server_unprotect_record(&c->app_rx_aead, aad, enc_in, enc_len,
                                   content_out,
                                   TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES,
                                   content_len_out, content_type_out);
  //@ ghost server_lemma_conn_valid(c);
  return rc;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->state == TLS13_ST_CONNECTED &&
           c->app_keys_active == 1U &&
           c->key_updates_tx < TLS13_MAX_KEY_UPDATES;
  terminates \true;
  exits \false;
  assigns *c;
  ensures \result == TLS13_OK;
  ensures c->state == TLS13_ST_CONNECTED &&
          c->app_tx_aead.seq == 0ULL &&
          c->key_updates_tx == \old(c->key_updates_tx) + 1U &&
          c->pending_key_update_tx == 0U &&
          Tls13ConnValid{Here}(c);
*/
static int server_ku_tx_and_clear_pending(tls13_conn_t *c) {
  (void)tls13_key_update_tx(c);
  c->pending_key_update_tx = 0U;
  //@ ghost server_lemma_conn_valid(c);
  return TLS13_OK;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  terminates \true;
  exits \false;
  assigns *c;
  ensures c->state == TLS13_ST_CLOSED &&
          c->pending_key_update_tx == 0U &&
          Tls13EphemScrubbed{Here}(c) &&
          Tls13HsKeysScrubbed{Here}(c) &&
          Tls13AppKeysScrubbed{Here}(c) &&
          Tls13ConnValid{Here}(c);
*/
static void server_close_conn(tls13_conn_t *c) {
  tls13_conn_close(c);
}

int tls13_app_send(tls13_conn_t *c,
                   const uint8_t *pt,
                   uint32_t pt_len,
                   uint8_t aad_out[TLS13_RECORD_AAD_BYTES],
                   uint8_t *enc_out,
                   uint32_t *enc_len_out) {
  *enc_len_out = 0U;

  if (c->state != TLS13_ST_CONNECTED ||
      c->app_keys_active == 0U ||
      c->pending_key_update_tx != 0U) {
    return TLS13_ERR_STATE;
  }
  if (pt_len > TLS13_MAX_APP_PAYLOAD_LEN) {
    return TLS13_ERR_INVALID_ARG;
  }
  if (c->app_tx_aead.seq >= TLS13_MAX_APP_SEQ) {
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  if (server_protect_app_tx_preserving(c, pt, pt_len,
                                       TLS13_CT_APPLICATION_DATA,
                                       aad_out, enc_out, enc_len_out) != 0) {
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  return TLS13_OK;
}

int tls13_send_key_update(
    tls13_conn_t *c,
    uint8_t request_update,
    uint8_t aad_out[TLS13_RECORD_AAD_BYTES],
    uint8_t enc_out[TLS13_KEY_UPDATE_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t *enc_len_out) {
  uint8_t ku_msg[TLS13_KEY_UPDATE_MSG_LEN];
  int rc;

  *enc_len_out = 0U;

  if (c->state != TLS13_ST_CONNECTED || c->app_keys_active == 0U) {
    return TLS13_ERR_STATE;
  }
  if (c->pending_key_update_tx != 0U &&
      request_update != TLS13_KEY_UPDATE_NOT_REQUESTED) {
    return TLS13_ERR_INVALID_ARG;
  }
  rc = tls13_encode_key_update(request_update, ku_msg);
  if (rc != TLS13_OK) {
    return rc;
  }
  if (c->key_updates_tx >= TLS13_MAX_KEY_UPDATES) {
    return TLS13_ERR_KEY_UPDATE_LIMIT;
  }
  if (c->app_tx_aead.seq >= TLS13_MAX_APP_SEQ) {
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  if (server_protect_app_tx_preserving(c, ku_msg, TLS13_KEY_UPDATE_MSG_LEN,
                                       TLS13_CT_HANDSHAKE,
                                       aad_out, enc_out, enc_len_out) != 0) {
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  (void)server_ku_tx_and_clear_pending(c);
  return TLS13_OK;
}

int tls13_send_close_notify(
    tls13_conn_t *c,
    uint8_t aad_out[TLS13_RECORD_AAD_BYTES],
    uint8_t enc_out[TLS13_ALERT_LEN + 1U + GCM_TAG_BYTES],
    uint32_t *enc_len_out) {
  uint8_t alert_msg[TLS13_ALERT_LEN];

  *enc_len_out = 0U;

  if (c->state != TLS13_ST_CONNECTED || c->app_keys_active == 0U) {
    return TLS13_ERR_STATE;
  }
  if (c->app_tx_aead.seq >= TLS13_MAX_APP_SEQ) {
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  tls13_encode_alert(TLS13_ALERT_WARNING, TLS13_ALERT_CLOSE_NOTIFY, alert_msg);
  if (server_protect_app_tx_preserving(c, alert_msg, TLS13_ALERT_LEN,
                                       TLS13_CT_ALERT,
                                       aad_out, enc_out, enc_len_out) != 0) {
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  server_close_conn(c);
  return TLS13_OK;
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid(out);
  requires \separated(c, out);
  terminates \true;
  exits \false;
  assigns *out;
  ensures *out == val;
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->app_rx_aead.seq == \old(c->app_rx_aead.seq) &&
          c->key_updates_rx == \old(c->key_updates_rx) &&
          c->pending_key_update_tx == \old(c->pending_key_update_tx);
  ensures Tls13ConnValid{Here}(c);
*/
static void server_store_u8_preserving(const tls13_conn_t *c,
                                       uint8_t *out,
                                       uint8_t val) {
  *out = val;
  //@ ghost server_lemma_conn_valid(c);
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->state == TLS13_ST_CONNECTED && c->app_keys_active == 1U;
  requires content_len < TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES;
  requires \valid(content_buf + (0 .. TLS13_MAX_APP_PAYLOAD_LEN + GCM_TAG_BYTES));
  requires \valid(peer_ku_req_out);
  requires \separated(c,
                      content_buf + (0 .. TLS13_MAX_APP_PAYLOAD_LEN + GCM_TAG_BYTES),
                      peer_ku_req_out);
  terminates \true;
  exits \false;
  assigns *c,
          content_buf[0 .. TLS13_MAX_APP_PAYLOAD_LEN + GCM_TAG_BYTES],
          *peer_ku_req_out;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_KEY_UPDATE_LIMIT;
  ensures \result == TLS13_OK ==>
    (c->state == TLS13_ST_CONNECTED &&
     c->app_rx_aead.seq == 0ULL &&
     c->key_updates_rx == \old(c->key_updates_rx) + 1U &&
     *peer_ku_req_out <= 1U &&
     (*peer_ku_req_out == TLS13_KEY_UPDATE_REQUESTED ==>
       c->pending_key_update_tx == 1U));
  ensures \result != TLS13_OK ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_app_recv_key_update(
    tls13_conn_t *c,
    uint8_t content_buf[TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES],
    uint32_t content_len,
    uint8_t *peer_ku_req_out) {
  uint8_t ku_req = 0U;
  int rc = tls13_decode_key_update(content_buf, content_len, &ku_req);
  server_zero_preserving(c, content_buf, TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES);
  if (rc != TLS13_OK) {
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_DECODE;
  }
  rc = tls13_key_update_rx(c);
  if (rc != TLS13_OK) {
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_KEY_UPDATE_LIMIT;
  }
  if (ku_req == TLS13_KEY_UPDATE_REQUESTED) {
    c->pending_key_update_tx = 1U;
    //@ ghost server_lemma_conn_valid(c);
  }
  server_store_u8_preserving(c, peer_ku_req_out, ku_req);
  return TLS13_OK;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->state == TLS13_ST_CONNECTED && c->app_keys_active == 1U;
  requires content_len < TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES;
  requires \valid(content_buf + (0 .. TLS13_MAX_APP_PAYLOAD_LEN + GCM_TAG_BYTES));
  requires \valid(pt_out + (0 .. TLS13_MAX_APP_PAYLOAD_LEN - 1));
  requires \valid(pt_len_out);
  requires \separated(c,
                      content_buf + (0 .. TLS13_MAX_APP_PAYLOAD_LEN + GCM_TAG_BYTES),
                      pt_out + (0 .. TLS13_MAX_APP_PAYLOAD_LEN - 1),
                      pt_len_out);
  terminates \true;
  exits \false;
  assigns *c,
          content_buf[0 .. TLS13_MAX_APP_PAYLOAD_LEN + GCM_TAG_BYTES],
          pt_out[0 .. TLS13_ALERT_LEN - 1],
          *pt_len_out;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_ALERT_RECEIVED;
  ensures \result == TLS13_OK ==>
    (c->state == TLS13_ST_CLOSED &&
     c->last_alert == TLS13_ALERT_CLOSE_NOTIFY &&
     pt_out[0] == TLS13_ALERT_WARNING &&
     pt_out[1] == TLS13_ALERT_CLOSE_NOTIFY &&
     *pt_len_out == TLS13_ALERT_LEN &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures \result != TLS13_OK ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int server_app_recv_alert(
    tls13_conn_t *c,
    uint8_t content_buf[TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES],
    uint32_t content_len,
    uint8_t *pt_out,
    uint32_t *pt_len_out) {
  uint8_t lvl = 0U;
  uint8_t desc = 0U;
  int rc = tls13_decode_alert(content_buf, content_len, &lvl, &desc);
  server_zero_preserving(c, content_buf, TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES);
  if (rc != TLS13_OK) {
    server_abort(c, TLS13_ALERT_DECODE_ERROR);
    return TLS13_ERR_DECODE;
  }
  if (lvl == TLS13_ALERT_WARNING && desc == TLS13_ALERT_CLOSE_NOTIFY) {
    server_close_with_alert(c, desc);
    server_store_alert_preserving(c, lvl, desc, pt_out, pt_len_out);
    return TLS13_OK;
  }
  server_abort(c, desc);
  server_store_alert_preserving(c, lvl, desc, pt_out, pt_len_out);
  return TLS13_ERR_ALERT_RECEIVED;
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid(content_type_out);
  requires \valid(pt_len_out);
  requires \valid(peer_ku_req_out);
  requires \separated(c, content_type_out, pt_len_out, peer_ku_req_out);
  terminates \true;
  exits \false;
  assigns *content_type_out, *pt_len_out, *peer_ku_req_out;
  ensures *content_type_out == 0U && *pt_len_out == 0U && *peer_ku_req_out == 0U;
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->key_updates_rx == \old(c->key_updates_rx) &&
          c->pending_key_update_tx == \old(c->pending_key_update_tx) &&
          c->app_rx_aead.seq == \old(c->app_rx_aead.seq);
  ensures Tls13ConnValid{Here}(c);
*/
static void server_init_app_recv_outs(const tls13_conn_t *c,
                                      uint8_t *content_type_out,
                                      uint32_t *pt_len_out,
                                      uint8_t *peer_ku_req_out) {
  *content_type_out = 0U;
  *pt_len_out = 0U;
  *peer_ku_req_out = 0U;
  //@ ghost server_lemma_conn_valid(c);
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires content_len <= TLS13_MAX_APP_PAYLOAD_LEN;
  requires \valid(content_buf + (0 .. TLS13_MAX_APP_PAYLOAD_LEN + GCM_TAG_BYTES));
  requires \valid(pt_out + (0 .. TLS13_MAX_APP_PAYLOAD_LEN - 1));
  requires \valid(pt_len_out);
  requires \separated(c,
                      content_buf + (0 .. TLS13_MAX_APP_PAYLOAD_LEN + GCM_TAG_BYTES),
                      pt_out + (0 .. TLS13_MAX_APP_PAYLOAD_LEN - 1),
                      pt_len_out);
  terminates \true;
  exits \false;
  assigns content_buf[0 .. TLS13_MAX_APP_PAYLOAD_LEN + GCM_TAG_BYTES],
          pt_out[0 .. TLS13_MAX_APP_PAYLOAD_LEN - 1],
          *pt_len_out;
  ensures *pt_len_out == content_len;
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->pending_key_update_tx == \old(c->pending_key_update_tx) &&
          c->app_rx_aead.seq == \old(c->app_rx_aead.seq);
  ensures Tls13ConnValid{Here}(c);
*/
static void server_app_recv_data(
    const tls13_conn_t *c,
    uint8_t content_buf[TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES],
    uint32_t content_len,
    uint8_t *pt_out,
    uint32_t *pt_len_out) {
  server_copy_bytes(pt_out, content_buf, content_len);
  *pt_len_out = content_len;
  aes256_secure_zero(content_buf, TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES);
  //@ ghost server_lemma_conn_valid(c);
}

int tls13_app_recv(tls13_conn_t *c,
                   const uint8_t aad[TLS13_RECORD_AAD_BYTES],
                   const uint8_t *enc,
                   uint32_t enc_len,
                   uint8_t *content_type_out,
                   uint8_t *pt_out,
                   uint32_t *pt_len_out,
                   uint8_t *peer_ku_req_out) {
  uint8_t content_buf[TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES];
  uint32_t content_len = 0U;
  uint8_t ctype = 0U;

  server_init_app_recv_outs(c, content_type_out, pt_len_out, peer_ku_req_out);

  if (c->state != TLS13_ST_CONNECTED || c->app_keys_active == 0U) {
    return TLS13_ERR_STATE;
  }
  if (enc_len < GCM_TAG_BYTES + 1U) {
    server_abort(c, TLS13_ALERT_BAD_RECORD_MAC);
    return TLS13_ERR_BAD_RECORD_MAC;
  }
  if (enc_len > TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES) {
    server_abort(c, TLS13_ALERT_RECORD_OVERFLOW);
    return TLS13_ERR_DECODE;
  }
  if (c->app_rx_aead.seq >= TLS13_MAX_APP_SEQ) {
    server_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }

  if (server_unprotect_app_rx_preserving(c, aad, enc, enc_len,
                                         content_buf,
                                         &content_len, &ctype) != 0) {
    server_zero_preserving(c, content_buf, TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES);
    server_abort(c, TLS13_ALERT_BAD_RECORD_MAC);
    return TLS13_ERR_BAD_RECORD_MAC;
  }
  server_store_u8_preserving(c, content_type_out, ctype);

  if (ctype == TLS13_CT_APPLICATION_DATA) {
    /*@ assert content_len <= TLS13_MAX_APP_PAYLOAD_LEN; */
    server_app_recv_data(c, content_buf, content_len, pt_out, pt_len_out);
    return TLS13_OK;
  }

  if (ctype == TLS13_CT_HANDSHAKE) {
    return server_app_recv_key_update(c, content_buf, content_len, peer_ku_req_out);
  }

  if (ctype == TLS13_CT_ALERT) {
    return server_app_recv_alert(c, content_buf, content_len, pt_out, pt_len_out);
  }

  server_zero_preserving(c, content_buf, TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES);
  server_abort(c, TLS13_ALERT_UNEXPECTED_MESSAGE);
  return TLS13_ERR_UNEXPECTED_MSG;
}
