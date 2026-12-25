/*
 * tls13_client.c -- Verified ISO C99 implementation of Layer 3:
 * TLS 1.3 CNSA 2.0 1-RTT Client Handshake FSM.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero bitfields, zero signed-shift UB.
 */
#include "tls13_client_spec.h"

/*@
  requires len > 0 ==> \valid(dst + (0 .. len - 1));
  requires len > 0 ==> \valid_read(src + (0 .. len - 1));
  requires len > 0 ==> \separated(dst + (0 .. len - 1), src + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns dst[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> dst[i] == \at(src[i], Pre);
*/
static void client_copy_bytes(uint8_t *dst, const uint8_t *src, uint32_t len) {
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
static void client_copy_opaque(uint8_t *dst, const uint8_t *src, uint32_t len) {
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
     Tls13BytesZero{Pre}(&c->master_secret[0], TLS13_SHA384_HASH_LEN) &&
     Tls13BytesZero{Pre}(&c->sf_transcript_hash[0], TLS13_SHA384_HASH_LEN) &&
     (c->role == TLS13_ROLE_CLIENT ==>
       (c->peer_cert_received == 1U && c->peer_cv_verified == 1U)) &&
     ((c->role == TLS13_ROLE_SERVER && c->require_client_auth != 0U) ==>
       (c->peer_cert_received == 1U && c->peer_cv_verified == 1U)));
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
static void client_lemma_conn_valid(const tls13_conn_t *c) {
  (void)c;
}

/@
  requires \valid_read(c);
  requires c->role == TLS13_ROLE_CLIENT;
  requires c->state == TLS13_ST_CONNECTED;
  requires c->require_client_auth == 0U;
  requires c->cert_requested <= 1U;
  requires c->peer_cert_received == 1U;
  requires c->peer_cv_verified == 1U;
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
static void client_lemma_connected(const tls13_conn_t *c) {
  (void)c;
}
*/

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_CLIENT &&
           c->state == TLS13_ST_C_READY_FINISH &&
           c->app_keys_active == 1U &&
           c->peer_cert_received == 1U &&
           c->peer_cv_verified == 1U &&
           c->peer_fin_verified == 1U &&
           Tls13EphemScrubbed{Pre}(c);
  terminates \true;
  exits \false;
  assigns *c;
  ensures c->role == TLS13_ROLE_CLIENT &&
          c->state == TLS13_ST_CONNECTED &&
          c->app_keys_active == 1U &&
          c->pending_key_update_tx == 0U &&
          Tls13EphemScrubbed{Here}(c) &&
          Tls13HsKeysScrubbed{Here}(c) &&
          Tls13BytesZero{Here}(&c->master_secret[0], TLS13_SHA384_HASH_LEN) &&
          Tls13BytesZero{Here}(&c->sf_transcript_hash[0], TLS13_SHA384_HASH_LEN) &&
          Tls13ConnValid{Here}(c);
*/
static void client_finalize_connected(tls13_conn_t *c) {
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
  //@ ghost client_lemma_connected(c);
}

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
static void client_abort(tls13_conn_t *c, uint8_t alert_desc) {
  tls13_conn_abort(c, alert_desc);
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
static void client_zero_preserving(const tls13_conn_t *c,
                                   uint8_t *buf,
                                   uint32_t len) {
  aes256_secure_zero(buf, len);
  //@ ghost client_lemma_conn_valid(c);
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
          c->ephem_active == \old(c->ephem_active);
  ensures Tls13ConnValid{Here}(c);
  ensures Tls13EphemScrubbed{Pre}(c) ==> Tls13EphemScrubbed{Here}(c);
  ensures Tls13HsKeysScrubbed{Pre}(c) ==> Tls13HsKeysScrubbed{Here}(c);
  ensures Tls13AppKeysScrubbed{Pre}(c) ==> Tls13AppKeysScrubbed{Here}(c);
*/
static void client_copy_preserving(const tls13_conn_t *c,
                                   uint8_t *dst,
                                   const uint8_t *src,
                                   uint32_t len) {
  client_copy_bytes(dst, src, len);
  //@ ghost client_lemma_conn_valid(c);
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
          c->ephem_active == \old(c->ephem_active);
  ensures Tls13ConnValid{Here}(c);
  ensures Tls13EphemScrubbed{Pre}(c) ==> Tls13EphemScrubbed{Here}(c);
  ensures Tls13HsKeysScrubbed{Pre}(c) ==> Tls13HsKeysScrubbed{Here}(c);
  ensures Tls13AppKeysScrubbed{Pre}(c) ==> Tls13AppKeysScrubbed{Here}(c);
*/
static void client_transcript_snapshot_preserving(
    const tls13_conn_t *c,
    uint8_t hash_out[TLS13_SHA384_HASH_LEN]) {
  tls13_transcript_snapshot(c, hash_out);
  //@ ghost client_lemma_conn_valid(c);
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
static void client_zeroize_hs_keys_tmp(tls13_handshake_keys_t *k) {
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
static void client_zeroize_app_keys_tmp(tls13_app_keys_t *k) {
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
          c->hs_keys_active == \old(c->hs_keys_active) &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned);
  ensures Tls13EphemScrubbed{Pre}(c) ==> Tls13EphemScrubbed{Here}(c);
  ensures Tls13ConnValid{Here}(c);
*/
static void client_zeroize_hs_keys_tmp_preserving(const tls13_conn_t *c,
                                                  tls13_handshake_keys_t *k) {
  client_zeroize_hs_keys_tmp(k);
  //@ ghost client_lemma_conn_valid(c);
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
          c->hs_keys_active == \old(c->hs_keys_active) &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->cert_requested == \old(c->cert_requested) &&
          c->peer_cert_received == \old(c->peer_cert_received) &&
          c->peer_cv_verified == \old(c->peer_cv_verified) &&
          c->peer_fin_verified == \old(c->peer_fin_verified) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned);
  ensures Tls13EphemScrubbed{Pre}(c) ==> Tls13EphemScrubbed{Here}(c);
  ensures Tls13ConnValid{Here}(c);
*/
static void client_zeroize_app_keys_tmp_preserving(const tls13_conn_t *c,
                                                   tls13_app_keys_t *k) {
  client_zeroize_app_keys_tmp(k);
  //@ ghost client_lemma_conn_valid(c);
}

/*@
  requires \valid(f);
  terminates \true;
  exits \false;
  assigns *f;
  ensures f->has_client_auth == 0U &&
          f->cert_enc_len == 0U &&
          f->cv_enc_len == 0U &&
          f->fin_enc_len == 0U;
*/
static void client_zeroize_flight_raw(tls13_client_flight_t *f) {
  f->has_client_auth = 0U;
  aes256_secure_zero(f->cert_aad, TLS13_RECORD_AAD_BYTES);
  aes256_secure_zero(f->cert_enc, TLS13_CERT_MSG_LEN + 1U + GCM_TAG_BYTES);
  f->cert_enc_len = 0U;
  aes256_secure_zero(f->cv_aad, TLS13_RECORD_AAD_BYTES);
  aes256_secure_zero(f->cv_enc, TLS13_CV_MSG_LEN + 1U + GCM_TAG_BYTES);
  f->cv_enc_len = 0U;
  aes256_secure_zero(f->fin_aad, TLS13_RECORD_AAD_BYTES);
  aes256_secure_zero(f->fin_enc, TLS13_FINISHED_MSG_LEN + 1U + GCM_TAG_BYTES);
  f->fin_enc_len = 0U;
  aes256_secure_zero(f->client_verify_data, TLS13_FINISHED_LEN);
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid(f);
  requires \separated(c, f);
  terminates \true;
  exits \false;
  assigns *f;
  ensures f->has_client_auth == 0U &&
          f->cert_enc_len == 0U &&
          f->cv_enc_len == 0U &&
          f->fin_enc_len == 0U;
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->cert_requested == \old(c->cert_requested) &&
          c->peer_cert_received == \old(c->peer_cert_received) &&
          c->peer_cv_verified == \old(c->peer_cv_verified) &&
          c->peer_fin_verified == \old(c->peer_fin_verified) &&
          c->hs_keys_active == \old(c->hs_keys_active) &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->ephem_active == \old(c->ephem_active);
  ensures Tls13ConnValid{Here}(c);
  ensures Tls13EphemScrubbed{Pre}(c) ==> Tls13EphemScrubbed{Here}(c);
  ensures Tls13HsKeysScrubbed{Pre}(c) ==> Tls13HsKeysScrubbed{Here}(c);
  ensures Tls13AppKeysScrubbed{Pre}(c) ==> Tls13AppKeysScrubbed{Here}(c);
*/
static void client_zeroize_flight_preserving(const tls13_conn_t *c,
                                             tls13_client_flight_t *f) {
  client_zeroize_flight_raw(f);
  //@ ghost client_lemma_conn_valid(c);
}

/* ============================================================================
 * Thin Abstract Wrappers Isolating Heavy Primitive Logic from FSM VCs
 * ============================================================================ */

/*@
  requires \valid_read(ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid_read(mlkem_d + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid_read(mlkem_z + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  requires \valid(mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  requires \separated(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1),
                      mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  requires \separated(ec_sk + (0 .. P384_SCALAR_BYTES - 1),
                      client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1),
                      mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  requires \separated(mlkem_d + (0 .. MLKEM_SEED_BYTES - 1),
                      client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1),
                      mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  requires \separated(mlkem_z + (0 .. MLKEM_SEED_BYTES - 1),
                      client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1),
                      mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns client_share[0 .. HYBRID_CLIENT_SHARE_BYTES - 1],
          mlkem_dk[0 .. MLKEM_DK_BYTES - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==> Bytes48ValidScalar{Pre}(ec_sk);
*/
static int client_hybrid_keygen(const uint8_t ec_sk[P384_SCALAR_BYTES],
                                const uint8_t mlkem_d[MLKEM_SEED_BYTES],
                                const uint8_t mlkem_z[MLKEM_SEED_BYTES],
                                uint8_t client_share[HYBRID_CLIENT_SHARE_BYTES],
                                uint8_t mlkem_dk[MLKEM_DK_BYTES]) {
  return secp384r1_mlkem1024_client_keygen(ec_sk, mlkem_d, mlkem_z,
                                           client_share, mlkem_dk);
}

/*@
  requires \valid_read(ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid_read(mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  requires \valid_read(server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1));
  requires \valid(shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(ec_sk + (0 .. P384_SCALAR_BYTES - 1),
                      shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(mlkem_dk + (0 .. MLKEM_DK_BYTES - 1),
                      shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  terminates \true;
  exits \false;
  assigns shared_secret[0 .. HYBRID_SS_BYTES - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==>
    (Bytes48ValidScalar{Pre}(ec_sk) && UncompressedPointValid{Pre}(server_share));
*/
static int client_hybrid_decaps(const uint8_t ec_sk[P384_SCALAR_BYTES],
                                const uint8_t mlkem_dk[MLKEM_DK_BYTES],
                                const uint8_t server_share[HYBRID_SERVER_SHARE_BYTES],
                                uint8_t shared_secret[HYBRID_SS_BYTES]) {
  return secp384r1_mlkem1024_client_decaps(ec_sk, mlkem_dk,
                                           server_share, shared_secret);
}

/*@
  requires \valid(ctx);
  requires content_len > 0U && content_len <= TLS13_MAX_HS_RECORD_LEN;
  requires content_type != 0U;
  requires \valid_read(content + (0 .. content_len - 1));
  requires \valid(aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid(enc_out + (0 .. content_len + GCM_TAG_BYTES));
  requires \valid(enc_len_out);
  requires \separated(ctx,
                      content + (0 .. content_len - 1),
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
static int client_protect_hs_record(tls13_aead_ctx_t *ctx,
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
  requires content_len > 0U && content_len <= TLS13_MAX_HS_RECORD_LEN;
  requires content_type != 0U;
  requires \valid_read(content + (0 .. content_len - 1));
  requires \valid(aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid(enc_out + (0 .. content_len + GCM_TAG_BYTES));
  requires \valid(enc_len_out);
  requires \separated(c,
                      content + (0 .. content_len - 1),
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
          c->hs_keys_active == 1U &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->cert_requested == \old(c->cert_requested) &&
          c->peer_cert_received == \old(c->peer_cert_received) &&
          c->peer_cv_verified == \old(c->peer_cv_verified) &&
          c->peer_fin_verified == \old(c->peer_fin_verified) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned);
  ensures Tls13EphemScrubbed{Pre}(c) ==> Tls13EphemScrubbed{Here}(c);
  ensures \result == 0 ==>
    (*enc_len_out == content_len + 1U + GCM_TAG_BYTES &&
     TLS13_AadValid{Here}(aad_out, *enc_len_out));
  ensures Tls13ConnValid{Here}(c);
*/
static int client_protect_hs_tx_preserving(
    tls13_conn_t *c,
    const uint8_t *content,
    uint32_t content_len,
    uint8_t content_type,
    uint8_t aad_out[TLS13_RECORD_AAD_BYTES],
    uint8_t *enc_out,
    uint32_t *enc_len_out) {
  int rc = client_protect_hs_record(&c->hs_tx_aead, content, content_len,
                                    content_type, aad_out, enc_out, enc_len_out);
  //@ ghost client_lemma_conn_valid(c);
  return rc;
}

/*@
  requires \valid(ctx);
  requires \valid_read(aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires enc_len >= GCM_TAG_BYTES + 1U && enc_len <= TLS13_MAX_HS_RECORD_LEN;
  requires \valid_read(enc_in + (0 .. enc_len - 1));
  requires \valid(content_out + (0 .. TLS13_MAX_HS_RECORD_LEN - 1));
  requires \valid(content_len_out);
  requires \valid(content_type_out);
  requires \separated(ctx,
                      aad + (0 .. TLS13_RECORD_AAD_BYTES - 1),
                      content_out + (0 .. TLS13_MAX_HS_RECORD_LEN - 1),
                      content_len_out,
                      content_type_out);
  requires \separated(enc_in + (0 .. enc_len - 1),
                      ctx,
                      content_out + (0 .. TLS13_MAX_HS_RECORD_LEN - 1),
                      content_len_out,
                      content_type_out);
  terminates \true;
  exits \false;
  assigns ctx->seq,
          content_out[0 .. TLS13_MAX_HS_RECORD_LEN - 1],
          *content_len_out,
          *content_type_out;
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==>
    (TLS13_AadValid{Pre}(aad, enc_len) &&
     ctx->seq == \old(ctx->seq) + 1ULL &&
     *content_type_out != 0U &&
     *content_len_out < enc_len - GCM_TAG_BYTES &&
     *content_len_out < TLS13_MAX_HS_RECORD_LEN);
*/
static int client_unprotect_hs_record(tls13_aead_ctx_t *ctx,
                                      const uint8_t aad[TLS13_RECORD_AAD_BYTES],
                                      const uint8_t *enc_in,
                                      uint32_t enc_len,
                                      uint8_t content_out[TLS13_MAX_HS_RECORD_LEN],
                                      uint32_t *content_len_out,
                                      uint8_t *content_type_out) {
  return tls13_record_unprotect(ctx, aad, enc_in, enc_len,
                                content_out, content_len_out, content_type_out);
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
static int client_mldsa_verify_cv(const uint8_t pk[MLDSA_PK_BYTES],
                                  const uint8_t cv_in[TLS13_CV_INPUT_LEN],
                                  const uint8_t sig[MLDSA_SIG_BYTES]) {
  return mldsa87_verify(pk, cv_in, (size_t)TLS13_CV_INPUT_LEN,
                        NULL, (size_t)0U, sig);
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
static int client_mldsa_sign_cv(uint8_t sig[MLDSA_SIG_BYTES],
                                const uint8_t sk[MLDSA_SK_BYTES],
                                const uint8_t cv_in[TLS13_CV_INPUT_LEN],
                                const uint8_t rnd[MLDSA_RNDBYTES]) {
  return mldsa87_sign(sig, sk, cv_in, (size_t)TLS13_CV_INPUT_LEN,
                      NULL, (size_t)0U, rnd);
}

/* ============================================================================
 * Verified Security Guards (Anti-Skip & Constant-Time Finished MAC)
 * ============================================================================ */

/*@
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == 0 || \result == 1;
  ensures st == TLS13_ST_C_WAIT_EE ==>
    (\result == 1 <==> msg_type == TLS13_HS_ENCRYPTED_EXTENSIONS);
  ensures st == TLS13_ST_C_WAIT_CR_OR_CERT ==>
    (\result == 1 <==>
      (msg_type == TLS13_HS_CERTIFICATE_REQUEST ||
       msg_type == TLS13_HS_CERTIFICATE));
  ensures st == TLS13_ST_C_WAIT_CERT ==>
    (\result == 1 <==> msg_type == TLS13_HS_CERTIFICATE);
  ensures st == TLS13_ST_C_WAIT_CV ==>
    (\result == 1 <==> msg_type == TLS13_HS_CERTIFICATE_VERIFY);
  ensures st == TLS13_ST_C_WAIT_FIN ==>
    (\result == 1 <==> msg_type == TLS13_HS_FINISHED);
*/
static int tls13_client_hs_msg_allowed(tls13_state_t st, uint8_t msg_type) {
  if (st == TLS13_ST_C_WAIT_EE) {
    return (msg_type == TLS13_HS_ENCRYPTED_EXTENSIONS) ? 1 : 0;
  }
  if (st == TLS13_ST_C_WAIT_CR_OR_CERT) {
    return (msg_type == TLS13_HS_CERTIFICATE_REQUEST ||
            msg_type == TLS13_HS_CERTIFICATE) ? 1 : 0;
  }
  if (st == TLS13_ST_C_WAIT_CERT) {
    return (msg_type == TLS13_HS_CERTIFICATE) ? 1 : 0;
  }
  if (st == TLS13_ST_C_WAIT_CV) {
    return (msg_type == TLS13_HS_CERTIFICATE_VERIFY) ? 1 : 0;
  }
  if (st == TLS13_ST_C_WAIT_FIN) {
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
static int tls13_client_verify_finished_mac(
    const uint8_t received[TLS13_FINISHED_LEN],
    const uint8_t expected[TLS13_FINISHED_LEN]) {
  if (aes256_ct_memeq(received, expected, TLS13_FINISHED_LEN) != 1) {
    return TLS13_ERR_BAD_FINISHED;
  }
  return TLS13_OK;
}

/* ============================================================================
 * State-Commit Helpers (Keep ConnValid Frame Proofs Small & Fast)
 * ============================================================================ */

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_CLIENT && c->state == TLS13_ST_INIT;
  requires \valid_read(client_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \valid_read(ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid_read(mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  requires \separated(c, client_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \separated(c, ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \separated(c, mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns *c;
  ensures c->role == TLS13_ROLE_CLIENT &&
          c->state == TLS13_ST_C_WAIT_SH &&
          c->ephem_active == 1U &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned);
  ensures Tls13ConnValid{Here}(c);
*/
static void client_commit_start(tls13_conn_t *c,
                                const uint8_t client_random[TLS13_RANDOM_LEN],
                                const uint8_t ec_sk[P384_SCALAR_BYTES],
                                const uint8_t mlkem_dk[MLKEM_DK_BYTES]) {
  client_copy_bytes(c->client_random, client_random, TLS13_RANDOM_LEN);
  client_copy_bytes(c->ephem_ec_sk, ec_sk, P384_SCALAR_BYTES);
  client_copy_bytes(c->ephem_mlkem_dk, mlkem_dk, MLKEM_DK_BYTES);
  c->ephem_active = 1U;
  c->state = TLS13_ST_C_WAIT_SH;
  //@ ghost client_lemma_conn_valid(c);
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_CLIENT &&
           c->state == TLS13_ST_C_WAIT_SH &&
           c->ephem_active == 0U;
  requires \valid_read(srv_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \valid_read(hybrid_ss + (0 .. HYBRID_SS_BYTES - 1));
  requires \valid_read(ch_sh_hash + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \separated(c, srv_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \separated(c, hybrid_ss + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(c, ch_sh_hash + (0 .. TLS13_SHA384_HASH_LEN - 1));
  terminates \true;
  exits \false;
  assigns *c;
  ensures c->role == TLS13_ROLE_CLIENT &&
          c->state == TLS13_ST_C_WAIT_EE &&
          c->hs_keys_active == 1U &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
          Tls13EphemScrubbed{Here}(c);
  ensures Tls13ConnValid{Here}(c);
*/
static void client_commit_hs_keys(tls13_conn_t *c,
                                  const uint8_t srv_random[TLS13_RANDOM_LEN],
                                  const uint8_t hybrid_ss[HYBRID_SS_BYTES],
                                  const uint8_t ch_sh_hash[TLS13_SHA384_HASH_LEN]) {
  tls13_handshake_keys_t hs_keys;
  (void)tls13_derive_handshake_keys(NULL, 0U, hybrid_ss, ch_sh_hash, &hs_keys);
  client_copy_opaque(c->server_random, srv_random, TLS13_RANDOM_LEN);
  client_copy_opaque(c->handshake_secret, hs_keys.handshake_secret,
                     TLS13_SHA384_HASH_LEN);
  client_copy_opaque(c->client_hs_traffic_secret,
                     hs_keys.client_hs_traffic_secret, TLS13_SHA384_HASH_LEN);
  client_copy_opaque(c->server_hs_traffic_secret,
                     hs_keys.server_hs_traffic_secret, TLS13_SHA384_HASH_LEN);
  client_copy_opaque(c->hs_tx_aead.key, hs_keys.client_hs_keys.key,
                     AES256_KEY_BYTES);
  client_copy_opaque(c->hs_tx_aead.iv, hs_keys.client_hs_keys.iv,
                     GCM_IV96_BYTES);
  c->hs_tx_aead.seq = 0ULL;
  client_copy_opaque(c->hs_rx_aead.key, hs_keys.server_hs_keys.key,
                     AES256_KEY_BYTES);
  client_copy_opaque(c->hs_rx_aead.iv, hs_keys.server_hs_keys.iv,
                     GCM_IV96_BYTES);
  c->hs_rx_aead.seq = 0ULL;
  c->hs_keys_active = 1U;
  c->state = TLS13_ST_C_WAIT_EE;
  //@ ghost client_lemma_conn_valid(c);
  client_zeroize_hs_keys_tmp_preserving(c, &hs_keys);
}

/* ============================================================================
 * Per-Message Client Handshake Record Handlers
 * ============================================================================ */

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_CLIENT &&
           c->state == TLS13_ST_C_WAIT_EE &&
           c->hs_keys_active == 1U;
  requires msg_len < TLS13_MAX_HS_RECORD_LEN;
  requires \valid_read(msg_buf + (0 .. TLS13_MAX_HS_RECORD_LEN - 1));
  requires \separated(c, msg_buf + (0 .. TLS13_MAX_HS_RECORD_LEN - 1));
  terminates \true;
  exits \false;
  assigns *c;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_CRYPTO;
  ensures c->role == TLS13_ROLE_CLIENT;
  ensures \result == TLS13_OK ==>
    (c->state == TLS13_ST_C_WAIT_CR_OR_CERT &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned));
  ensures \result != TLS13_OK ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int client_handle_ee(tls13_conn_t *c,
                            const uint8_t msg_buf[TLS13_MAX_HS_RECORD_LEN],
                            uint32_t msg_len) {
  if (tls13_decode_encrypted_extensions(msg_buf, msg_len) != TLS13_OK) {
    client_abort(c, TLS13_ALERT_DECODE_ERROR);
    return TLS13_ERR_DECODE;
  }
  if (tls13_transcript_update(c, msg_buf, msg_len) != TLS13_OK) {
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  c->state = TLS13_ST_C_WAIT_CR_OR_CERT;
  //@ ghost client_lemma_conn_valid(c);
  return TLS13_OK;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_CLIENT &&
           c->state == TLS13_ST_C_WAIT_CR_OR_CERT &&
           c->hs_keys_active == 1U;
  requires msg_len < TLS13_MAX_HS_RECORD_LEN;
  requires \valid_read(msg_buf + (0 .. TLS13_MAX_HS_RECORD_LEN - 1));
  requires \separated(c, msg_buf + (0 .. TLS13_MAX_HS_RECORD_LEN - 1));
  terminates \true;
  exits \false;
  assigns *c;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_UNSUPPORTED_SIGALG ||
          \result == TLS13_ERR_CRYPTO;
  ensures c->role == TLS13_ROLE_CLIENT;
  ensures \result == TLS13_OK ==>
    (c->state == TLS13_ST_C_WAIT_CERT &&
     c->cert_requested == 1U &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned));
  ensures \result != TLS13_OK ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int client_handle_cr(tls13_conn_t *c,
                            const uint8_t msg_buf[TLS13_MAX_HS_RECORD_LEN],
                            uint32_t msg_len) {
  int rc_cr = tls13_decode_certificate_request(msg_buf, msg_len);
  if (rc_cr != TLS13_OK) {
    client_abort(c, TLS13_ALERT_DECODE_ERROR);
    return rc_cr;
  }
  if (tls13_transcript_update(c, msg_buf, msg_len) != TLS13_OK) {
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  c->cert_requested = 1U;
  c->state = TLS13_ST_C_WAIT_CERT;
  //@ ghost client_lemma_conn_valid(c);
  return TLS13_OK;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_CLIENT &&
           (c->state == TLS13_ST_C_WAIT_CR_OR_CERT ||
            c->state == TLS13_ST_C_WAIT_CERT) &&
           c->hs_keys_active == 1U;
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
  ensures c->role == TLS13_ROLE_CLIENT;
  ensures \result == TLS13_OK ==>
    (c->state == TLS13_ST_C_WAIT_CV &&
     c->peer_cert_received == 1U &&
     c->peer_pk_pinned == 1U &&
     c->cert_requested == \old(c->cert_requested) &&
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
static int client_handle_cert(tls13_conn_t *c,
                              const uint8_t msg_buf[TLS13_MAX_HS_RECORD_LEN],
                              uint32_t msg_len) {
  uint8_t pk_buf[MLDSA_PK_BYTES];
  int rc_cert = tls13_decode_certificate(msg_buf, msg_len, pk_buf);
  if (rc_cert != TLS13_OK) {
    client_zero_preserving(c, pk_buf, MLDSA_PK_BYTES);
    client_abort(c, TLS13_ALERT_DECODE_ERROR);
    return rc_cert;
  }
  if (c->peer_pk_pinned == 0U ||
      aes256_ct_memeq(pk_buf, c->expected_peer_pk, MLDSA_PK_BYTES) != 1) {
    client_zero_preserving(c, pk_buf, MLDSA_PK_BYTES);
    client_abort(c, TLS13_ALERT_DECRYPT_ERROR);
    return TLS13_ERR_PEER_PK_MISMATCH;
  }
  /*@ assert c->peer_pk_pinned == 1U &&
             (\forall integer i; 0 <= i < MLDSA_PK_BYTES ==>
               pk_buf[i] == \at(c->expected_peer_pk[i], Pre)); */
  if (tls13_transcript_update(c, msg_buf, msg_len) != TLS13_OK) {
    client_zero_preserving(c, pk_buf, MLDSA_PK_BYTES);
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  client_copy_bytes(c->peer_pk, pk_buf, MLDSA_PK_BYTES);
  c->peer_cert_received = 1U;
  c->state = TLS13_ST_C_WAIT_CV;
  //@ ghost client_lemma_conn_valid(c);
  client_zero_preserving(c, pk_buf, MLDSA_PK_BYTES);
  return TLS13_OK;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_CLIENT &&
           c->state == TLS13_ST_C_WAIT_CV &&
           c->hs_keys_active == 1U;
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
  ensures c->role == TLS13_ROLE_CLIENT;
  ensures \result == TLS13_OK ==>
    (c->state == TLS13_ST_C_WAIT_FIN &&
     c->peer_cv_verified == 1U &&
     c->peer_cert_received == \old(c->peer_cert_received) &&
     c->cert_requested == \old(c->cert_requested));
  ensures \result != TLS13_OK ==>
    (c->state == TLS13_ST_ERROR &&
     c->peer_cv_verified == \old(c->peer_cv_verified) &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int client_handle_cv(tls13_conn_t *c,
                            const uint8_t msg_buf[TLS13_MAX_HS_RECORD_LEN],
                            uint32_t msg_len) {
  uint8_t sig_buf[MLDSA_SIG_BYTES];
  uint8_t th[TLS13_SHA384_HASH_LEN];
  uint8_t cv_in[TLS13_CV_INPUT_LEN];
  int rc_cv = tls13_decode_certificate_verify(msg_buf, msg_len, sig_buf);
  if (rc_cv != TLS13_OK) {
    client_zero_preserving(c, sig_buf, MLDSA_SIG_BYTES);
    client_abort(c, TLS13_ALERT_DECODE_ERROR);
    return rc_cv;
  }
  tls13_transcript_snapshot(c, th);
  tls13_build_cv_input(1U, th, cv_in);
  if (client_mldsa_verify_cv(c->peer_pk, cv_in, sig_buf) != 0) {
    client_zero_preserving(c, cv_in, TLS13_CV_INPUT_LEN);
    client_zero_preserving(c, th, TLS13_SHA384_HASH_LEN);
    client_zero_preserving(c, sig_buf, MLDSA_SIG_BYTES);
    client_abort(c, TLS13_ALERT_DECRYPT_ERROR);
    return TLS13_ERR_BAD_SIGNATURE;
  }
  client_zero_preserving(c, cv_in, TLS13_CV_INPUT_LEN);
  client_zero_preserving(c, th, TLS13_SHA384_HASH_LEN);
  client_zero_preserving(c, sig_buf, MLDSA_SIG_BYTES);
  if (tls13_transcript_update(c, msg_buf, msg_len) != TLS13_OK) {
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  c->peer_cv_verified = 1U;
  c->state = TLS13_ST_C_WAIT_FIN;
  //@ ghost client_lemma_conn_valid(c);
  return TLS13_OK;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_CLIENT &&
           c->state == TLS13_ST_C_WAIT_FIN &&
           c->hs_keys_active == 1U;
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
  ensures c->role == TLS13_ROLE_CLIENT;
  ensures \result == TLS13_OK ==>
    (c->state == TLS13_ST_C_READY_FINISH &&
     c->peer_fin_verified == 1U &&
     c->app_keys_active == 1U &&
     c->peer_cert_received == \old(c->peer_cert_received) &&
     c->peer_cv_verified == \old(c->peer_cv_verified) &&
     c->cert_requested == \old(c->cert_requested));
  ensures \result != TLS13_OK ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int client_handle_fin(tls13_conn_t *c,
                             const uint8_t msg_buf[TLS13_MAX_HS_RECORD_LEN],
                             uint32_t msg_len) {
  uint8_t verify_data[TLS13_FINISHED_LEN];
  uint8_t th[TLS13_SHA384_HASH_LEN];
  uint8_t expected_vd[TLS13_FINISHED_LEN];
  tls13_app_keys_t app_keys;
  int rc_fin = tls13_decode_finished(msg_buf, msg_len, verify_data);
  if (rc_fin != TLS13_OK) {
    client_zero_preserving(c, verify_data, TLS13_FINISHED_LEN);
    client_abort(c, TLS13_ALERT_DECODE_ERROR);
    return rc_fin;
  }
  tls13_transcript_snapshot(c, th);
  tls13_compute_finished(c->server_hs_traffic_secret, th, expected_vd);
  if (tls13_client_verify_finished_mac(verify_data, expected_vd) != TLS13_OK) {
    client_zero_preserving(c, expected_vd, TLS13_FINISHED_LEN);
    client_zero_preserving(c, verify_data, TLS13_FINISHED_LEN);
    client_zero_preserving(c, th, TLS13_SHA384_HASH_LEN);
    client_abort(c, TLS13_ALERT_DECRYPT_ERROR);
    return TLS13_ERR_BAD_FINISHED;
  }
  client_zero_preserving(c, expected_vd, TLS13_FINISHED_LEN);
  client_zero_preserving(c, verify_data, TLS13_FINISHED_LEN);
  client_zero_preserving(c, th, TLS13_SHA384_HASH_LEN);
  if (tls13_transcript_update(c, msg_buf, msg_len) != TLS13_OK) {
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }

  tls13_transcript_snapshot(c, th);
  (void)tls13_derive_app_keys(c->handshake_secret, th, &app_keys);
  client_copy_opaque(c->sf_transcript_hash, th, TLS13_SHA384_HASH_LEN);
  aes256_secure_zero(th, TLS13_SHA384_HASH_LEN);

  client_copy_opaque(c->master_secret, app_keys.master_secret,
                     TLS13_SHA384_HASH_LEN);
  client_copy_opaque(c->client_app_traffic_secret,
                     app_keys.client_app_traffic_secret_0,
                     TLS13_SHA384_HASH_LEN);
  client_copy_opaque(c->server_app_traffic_secret,
                     app_keys.server_app_traffic_secret_0,
                     TLS13_SHA384_HASH_LEN);
  client_copy_opaque(c->app_tx_aead.key, app_keys.client_app_keys.key,
                     AES256_KEY_BYTES);
  client_copy_opaque(c->app_tx_aead.iv, app_keys.client_app_keys.iv,
                     GCM_IV96_BYTES);
  c->app_tx_aead.seq = 0ULL;
  client_copy_opaque(c->app_rx_aead.key, app_keys.server_app_keys.key,
                     AES256_KEY_BYTES);
  client_copy_opaque(c->app_rx_aead.iv, app_keys.server_app_keys.iv,
                     GCM_IV96_BYTES);
  c->app_rx_aead.seq = 0ULL;
  c->app_keys_active = 1U;
  c->peer_fin_verified = 1U;
  c->state = TLS13_ST_C_READY_FINISH;

  //@ ghost client_lemma_conn_valid(c);
  client_zeroize_app_keys_tmp_preserving(c, &app_keys);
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
*/
static void client_store_cert_flight_raw(
    const uint8_t cert_aad[TLS13_RECORD_AAD_BYTES],
    const uint8_t cert_enc[TLS13_CERT_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t cert_enc_len,
    tls13_client_flight_t *flight_out) {
  client_copy_opaque(flight_out->cert_aad, cert_aad, TLS13_RECORD_AAD_BYTES);
  client_copy_opaque(flight_out->cert_enc, cert_enc, TLS13_CERT_MSG_LEN + 1U + GCM_TAG_BYTES);
  flight_out->cert_enc_len = cert_enc_len;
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
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->hs_keys_active == \old(c->hs_keys_active) &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->cert_requested == \old(c->cert_requested) &&
          c->peer_cert_received == \old(c->peer_cert_received) &&
          c->peer_cv_verified == \old(c->peer_cv_verified) &&
          c->peer_fin_verified == \old(c->peer_fin_verified);
  ensures Tls13ConnValid{Here}(c);
*/
static void client_store_cert_flight_preserving(
    const tls13_conn_t *c,
    const uint8_t cert_aad[TLS13_RECORD_AAD_BYTES],
    const uint8_t cert_enc[TLS13_CERT_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t cert_enc_len,
    tls13_client_flight_t *flight_out) {
  client_store_cert_flight_raw(cert_aad, cert_enc, cert_enc_len, flight_out);
  //@ ghost client_lemma_conn_valid(c);
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_CLIENT &&
           c->state == TLS13_ST_C_READY_FINISH &&
           c->hs_keys_active == 1U &&
           c->app_keys_active == 1U &&
           c->ephem_active == 0U &&
           c->peer_cert_received == 1U &&
           c->peer_cv_verified == 1U &&
           c->peer_fin_verified == 1U &&
           c->cert_requested == 1U;
  requires \valid_read(client_pk + (0 .. MLDSA_PK_BYTES - 1));
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  requires \separated(c, flight_out, client_pk + (0 .. MLDSA_PK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns *c, *flight_out;
  ensures \result == TLS13_OK || \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_CLIENT &&
     c->state == TLS13_ST_C_READY_FINISH &&
     c->hs_keys_active == 1U &&
     c->app_keys_active == 1U &&
     c->ephem_active == 0U &&
     c->peer_cert_received == 1U &&
     c->peer_cv_verified == 1U &&
     c->peer_fin_verified == 1U &&
     c->cert_requested == 1U);
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int client_emit_cert_record(tls13_conn_t *c,
                                   const uint8_t client_pk[MLDSA_PK_BYTES],
                                   tls13_client_flight_t *flight_out) {
  uint8_t cert_msg[TLS13_CERT_MSG_LEN];
  uint8_t cert_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t cert_enc[TLS13_CERT_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t cert_enc_len = 0U;

  tls13_encode_certificate(client_pk, cert_msg);
  if (tls13_transcript_update(c, cert_msg, TLS13_CERT_MSG_LEN) != TLS13_OK) {
    client_zero_preserving(c, cert_msg, TLS13_CERT_MSG_LEN);
    client_zeroize_flight_preserving(c, flight_out);
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  if (client_protect_hs_tx_preserving(c, cert_msg, TLS13_CERT_MSG_LEN,
                                      TLS13_CT_HANDSHAKE,
                                      cert_aad, cert_enc, &cert_enc_len) != 0) {
    client_zero_preserving(c, cert_msg, TLS13_CERT_MSG_LEN);
    client_zeroize_flight_preserving(c, flight_out);
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  client_zero_preserving(c, cert_msg, TLS13_CERT_MSG_LEN);
  client_store_cert_flight_preserving(c, cert_aad, cert_enc, cert_enc_len, flight_out);
  return TLS13_OK;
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
  ensures flight_out->has_client_auth == 1U;
*/
static void client_store_cv_flight_raw(
    const uint8_t cv_aad[TLS13_RECORD_AAD_BYTES],
    const uint8_t cv_enc[TLS13_CV_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t cv_enc_len,
    tls13_client_flight_t *flight_out) {
  client_copy_opaque(flight_out->cv_aad, cv_aad, TLS13_RECORD_AAD_BYTES);
  client_copy_opaque(flight_out->cv_enc, cv_enc, TLS13_CV_MSG_LEN + 1U + GCM_TAG_BYTES);
  flight_out->cv_enc_len = cv_enc_len;
  flight_out->has_client_auth = 1U;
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
  ensures flight_out->has_client_auth == 1U;
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->hs_keys_active == \old(c->hs_keys_active) &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->peer_cert_received == \old(c->peer_cert_received) &&
          c->peer_cv_verified == \old(c->peer_cv_verified) &&
          c->peer_fin_verified == \old(c->peer_fin_verified);
  ensures Tls13ConnValid{Here}(c);
*/
static void client_store_cv_flight_preserving(
    const tls13_conn_t *c,
    const uint8_t cv_aad[TLS13_RECORD_AAD_BYTES],
    const uint8_t cv_enc[TLS13_CV_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t cv_enc_len,
    tls13_client_flight_t *flight_out) {
  client_store_cv_flight_raw(cv_aad, cv_enc, cv_enc_len, flight_out);
  //@ ghost client_lemma_conn_valid(c);
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_CLIENT &&
           c->state == TLS13_ST_C_READY_FINISH &&
           c->hs_keys_active == 1U &&
           c->app_keys_active == 1U &&
           c->ephem_active == 0U &&
           c->peer_cert_received == 1U &&
           c->peer_cv_verified == 1U &&
           c->peer_fin_verified == 1U &&
           c->cert_requested == 1U;
  requires \valid_read(client_sk + (0 .. MLDSA_SK_BYTES - 1));
  requires \valid_read(client_sig_rnd + (0 .. MLDSA_RNDBYTES - 1));
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  requires \separated(c, flight_out, client_sk + (0 .. MLDSA_SK_BYTES - 1));
  requires \separated(c, flight_out, client_sig_rnd + (0 .. MLDSA_RNDBYTES - 1));
  terminates \true;
  exits \false;
  assigns *c, *flight_out;
  ensures \result == TLS13_OK || \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_CLIENT &&
     c->state == TLS13_ST_C_READY_FINISH &&
     c->hs_keys_active == 1U &&
     c->app_keys_active == 1U &&
     c->ephem_active == 0U &&
     c->peer_cert_received == 1U &&
     c->peer_cv_verified == 1U &&
     c->peer_fin_verified == 1U &&
     flight_out->has_client_auth == 1U);
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int client_emit_cv_record(tls13_conn_t *c,
                                 const uint8_t client_sk[MLDSA_SK_BYTES],
                                 const uint8_t client_sig_rnd[MLDSA_RNDBYTES],
                                 tls13_client_flight_t *flight_out) {
  uint8_t th[TLS13_SHA384_HASH_LEN];
  uint8_t cv_in[TLS13_CV_INPUT_LEN];
  uint8_t sig_buf[MLDSA_SIG_BYTES];
  uint8_t cv_msg[TLS13_CV_MSG_LEN];
  uint8_t cv_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t cv_enc[TLS13_CV_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t cv_enc_len = 0U;

  client_transcript_snapshot_preserving(c, th);
  tls13_build_cv_input(0U, th, cv_in);
  client_zero_preserving(c, th, TLS13_SHA384_HASH_LEN);
  if (client_mldsa_sign_cv(sig_buf, client_sk, cv_in, client_sig_rnd) != 0) {
    client_zero_preserving(c, cv_in, TLS13_CV_INPUT_LEN);
    client_zero_preserving(c, sig_buf, MLDSA_SIG_BYTES);
    client_zeroize_flight_preserving(c, flight_out);
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  tls13_encode_certificate_verify(sig_buf, cv_msg);
  client_zero_preserving(c, cv_in, TLS13_CV_INPUT_LEN);
  client_zero_preserving(c, sig_buf, MLDSA_SIG_BYTES);

  if (tls13_transcript_update(c, cv_msg, TLS13_CV_MSG_LEN) != TLS13_OK) {
    client_zero_preserving(c, cv_msg, TLS13_CV_MSG_LEN);
    client_zeroize_flight_preserving(c, flight_out);
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  if (client_protect_hs_tx_preserving(c, cv_msg, TLS13_CV_MSG_LEN,
                                      TLS13_CT_HANDSHAKE,
                                      cv_aad, cv_enc, &cv_enc_len) != 0) {
    client_zero_preserving(c, cv_msg, TLS13_CV_MSG_LEN);
    client_zeroize_flight_preserving(c, flight_out);
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  client_zero_preserving(c, cv_msg, TLS13_CV_MSG_LEN);

  client_store_cv_flight_preserving(c, cv_aad, cv_enc, cv_enc_len, flight_out);
  return TLS13_OK;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_CLIENT &&
           c->state == TLS13_ST_C_READY_FINISH &&
           c->hs_keys_active == 1U &&
           c->app_keys_active == 1U &&
           c->ephem_active == 0U &&
           c->peer_cert_received == 1U &&
           c->peer_cv_verified == 1U &&
           c->peer_fin_verified == 1U &&
           c->cert_requested == 1U;
  requires \valid_read(client_pk + (0 .. MLDSA_PK_BYTES - 1));
  requires \valid_read(client_sk + (0 .. MLDSA_SK_BYTES - 1));
  requires \valid_read(client_sig_rnd + (0 .. MLDSA_RNDBYTES - 1));
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  requires \separated(c, flight_out, client_pk + (0 .. MLDSA_PK_BYTES - 1));
  requires \separated(c, flight_out, client_sk + (0 .. MLDSA_SK_BYTES - 1));
  requires \separated(c, flight_out, client_sig_rnd + (0 .. MLDSA_RNDBYTES - 1));
  terminates \true;
  exits \false;
  assigns *c, *flight_out;
  ensures \result == TLS13_OK || \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_CLIENT &&
     c->state == TLS13_ST_C_READY_FINISH &&
     c->hs_keys_active == 1U &&
     c->app_keys_active == 1U &&
     c->ephem_active == 0U &&
     c->peer_cert_received == 1U &&
     c->peer_cv_verified == 1U &&
     c->peer_fin_verified == 1U &&
     flight_out->has_client_auth == 1U);
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int client_emit_mtls_auth(tls13_conn_t *c,
                                 const uint8_t client_pk[MLDSA_PK_BYTES],
                                 const uint8_t client_sk[MLDSA_SK_BYTES],
                                 const uint8_t client_sig_rnd[MLDSA_RNDBYTES],
                                 tls13_client_flight_t *flight_out) {
  if (client_emit_cert_record(c, client_pk, flight_out) != TLS13_OK) {
    return TLS13_ERR_CRYPTO;
  }
  return client_emit_cv_record(c, client_sk, client_sig_rnd, flight_out);
}

/*@
  requires \valid_read(vd_tmp + (0 .. TLS13_FINISHED_LEN - 1));
  requires \valid_read(fin_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid_read(fin_enc + (0 .. TLS13_FINISHED_MSG_LEN + GCM_TAG_BYTES));
  requires \valid(flight_out);
  requires \separated(flight_out, vd_tmp + (0 .. TLS13_FINISHED_LEN - 1));
  requires \separated(flight_out, fin_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \separated(flight_out, fin_enc + (0 .. TLS13_FINISHED_MSG_LEN + GCM_TAG_BYTES));
  terminates \true;
  exits \false;
  assigns *flight_out;
  ensures flight_out->has_client_auth == has_auth &&
          flight_out->fin_enc_len == fin_enc_len;
*/
static void client_store_fin_flight_raw(
    const uint8_t vd_tmp[TLS13_FINISHED_LEN],
    const uint8_t fin_aad[TLS13_RECORD_AAD_BYTES],
    const uint8_t fin_enc[TLS13_FINISHED_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t fin_enc_len,
    uint8_t has_auth,
    tls13_client_flight_t *flight_out) {
  client_copy_opaque(flight_out->client_verify_data, vd_tmp, TLS13_FINISHED_LEN);
  client_copy_opaque(flight_out->fin_aad, fin_aad, TLS13_RECORD_AAD_BYTES);
  client_copy_opaque(flight_out->fin_enc, fin_enc, TLS13_FINISHED_MSG_LEN + 1U + GCM_TAG_BYTES);
  flight_out->has_client_auth = has_auth;
  flight_out->fin_enc_len = fin_enc_len;
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid_read(vd_tmp + (0 .. TLS13_FINISHED_LEN - 1));
  requires \valid_read(fin_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid_read(fin_enc + (0 .. TLS13_FINISHED_MSG_LEN + GCM_TAG_BYTES));
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  requires \separated(flight_out, vd_tmp + (0 .. TLS13_FINISHED_LEN - 1));
  requires \separated(flight_out, fin_aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \separated(flight_out, fin_enc + (0 .. TLS13_FINISHED_MSG_LEN + GCM_TAG_BYTES));
  terminates \true;
  exits \false;
  assigns *flight_out;
  ensures flight_out->has_client_auth == has_auth &&
          flight_out->fin_enc_len == fin_enc_len;
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->hs_keys_active == \old(c->hs_keys_active) &&
          c->app_keys_active == \old(c->app_keys_active) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->peer_cert_received == \old(c->peer_cert_received) &&
          c->peer_cv_verified == \old(c->peer_cv_verified) &&
          c->peer_fin_verified == \old(c->peer_fin_verified);
  ensures Tls13EphemScrubbed{Pre}(c) ==> Tls13EphemScrubbed{Here}(c);
  ensures Tls13ConnValid{Here}(c);
*/
static void client_store_fin_flight_preserving(
    const tls13_conn_t *c,
    const uint8_t vd_tmp[TLS13_FINISHED_LEN],
    const uint8_t fin_aad[TLS13_RECORD_AAD_BYTES],
    const uint8_t fin_enc[TLS13_FINISHED_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t fin_enc_len,
    uint8_t has_auth,
    tls13_client_flight_t *flight_out) {
  client_store_fin_flight_raw(vd_tmp, fin_aad, fin_enc, fin_enc_len, has_auth, flight_out);
  //@ ghost client_lemma_conn_valid(c);
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_CLIENT &&
           c->state == TLS13_ST_C_READY_FINISH &&
           c->hs_keys_active == 1U &&
           c->app_keys_active == 1U &&
           c->ephem_active == 0U &&
           c->peer_cert_received == 1U &&
           c->peer_cv_verified == 1U &&
           c->peer_fin_verified == 1U;
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  terminates \true;
  exits \false;
  assigns *c, *flight_out;
  ensures \result == TLS13_OK || \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_CLIENT &&
     c->state == TLS13_ST_C_READY_FINISH &&
     c->hs_keys_active == 1U &&
     c->app_keys_active == 1U &&
     c->ephem_active == 0U &&
     c->peer_cert_received == 1U &&
     c->peer_cv_verified == 1U &&
     c->peer_fin_verified == 1U &&
     Tls13EphemScrubbed{Here}(c) &&
     flight_out->has_client_auth == has_auth &&
     flight_out->fin_enc_len == TLS13_FINISHED_MSG_LEN + 1U + GCM_TAG_BYTES);
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int client_emit_finished_record(tls13_conn_t *c,
                                       uint8_t has_auth,
                                       tls13_client_flight_t *flight_out) {
  uint8_t th[TLS13_SHA384_HASH_LEN];
  uint8_t vd_tmp[TLS13_FINISHED_LEN];
  uint8_t fin_msg[TLS13_FINISHED_MSG_LEN];
  uint8_t fin_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t fin_enc[TLS13_FINISHED_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t fin_enc_len = 0U;

  tls13_transcript_snapshot(c, th);
  tls13_compute_finished(c->client_hs_traffic_secret, th, vd_tmp);
  client_zero_preserving(c, th, TLS13_SHA384_HASH_LEN);

  tls13_encode_finished(vd_tmp, fin_msg);
  if (tls13_transcript_update(c, fin_msg, TLS13_FINISHED_MSG_LEN) != TLS13_OK) {
    client_zero_preserving(c, vd_tmp, TLS13_FINISHED_LEN);
    client_zero_preserving(c, fin_msg, TLS13_FINISHED_MSG_LEN);
    client_zeroize_flight_preserving(c, flight_out);
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  if (client_protect_hs_tx_preserving(c, fin_msg, TLS13_FINISHED_MSG_LEN,
                                      TLS13_CT_HANDSHAKE,
                                      fin_aad, fin_enc, &fin_enc_len) != 0) {
    client_zero_preserving(c, vd_tmp, TLS13_FINISHED_LEN);
    client_zero_preserving(c, fin_msg, TLS13_FINISHED_MSG_LEN);
    client_zeroize_flight_preserving(c, flight_out);
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  client_zero_preserving(c, fin_msg, TLS13_FINISHED_MSG_LEN);

  client_store_fin_flight_preserving(c, vd_tmp, fin_aad, fin_enc, fin_enc_len,
                                     has_auth, flight_out);
  client_zero_preserving(c, vd_tmp, TLS13_FINISHED_LEN);
  return TLS13_OK;
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_CLIENT && c->state == TLS13_ST_C_WAIT_SH;
  requires \valid_read(srv_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1));
  requires \valid(hybrid_ss + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(c, srv_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      hybrid_ss + (0 .. HYBRID_SS_BYTES - 1));
  terminates \true;
  exits \false;
  assigns *c, hybrid_ss[0 .. HYBRID_SS_BYTES - 1];
  ensures \result == 0 || \result == -1;
  ensures c->role == TLS13_ROLE_CLIENT &&
          c->state == TLS13_ST_C_WAIT_SH &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
          Tls13EphemScrubbed{Here}(c) &&
          Tls13ConnValid{Here}(c);
*/
static int client_decaps_and_zeroize_ephem(
    tls13_conn_t *c,
    const uint8_t srv_share[HYBRID_SERVER_SHARE_BYTES],
    uint8_t hybrid_ss[HYBRID_SS_BYTES]) {
  int dec_rc = client_hybrid_decaps(c->ephem_ec_sk, c->ephem_mlkem_dk,
                                    srv_share, hybrid_ss);
  tls13_conn_zeroize_ephem(c);
  //@ ghost client_lemma_conn_valid(c);
  return dec_rc;
}

/*@
  requires \valid_read(client_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \valid_read(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  requires \valid(ch_out + (0 .. TLS13_CH_MSG_LEN - 1));
  requires \separated(ch_out + (0 .. TLS13_CH_MSG_LEN - 1),
                      client_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \separated(ch_out + (0 .. TLS13_CH_MSG_LEN - 1),
                      client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  terminates \true;
  exits \false;
  assigns ch_out[0 .. TLS13_CH_MSG_LEN - 1];
  ensures ch_out[0] == TLS13_HS_CLIENT_HELLO;
  ensures Tls13ClientHelloValid{Here}(ch_out, TLS13_CH_MSG_LEN);
*/
static void client_encode_ch_raw(
    const uint8_t client_random[TLS13_RANDOM_LEN],
    const uint8_t client_share[HYBRID_CLIENT_SHARE_BYTES],
    uint8_t ch_out[TLS13_CH_MSG_LEN]) {
  tls13_encode_client_hello(client_random, client_share, ch_out);
}

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid_read(client_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \valid_read(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  requires \valid(ch_out + (0 .. TLS13_CH_MSG_LEN - 1));
  requires \separated(c, ch_out + (0 .. TLS13_CH_MSG_LEN - 1));
  requires \separated(ch_out + (0 .. TLS13_CH_MSG_LEN - 1),
                      client_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \separated(ch_out + (0 .. TLS13_CH_MSG_LEN - 1),
                      client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  terminates \true;
  exits \false;
  assigns ch_out[0 .. TLS13_CH_MSG_LEN - 1];
  ensures ch_out[0] == TLS13_HS_CLIENT_HELLO;
  ensures Tls13ClientHelloValid{Here}(ch_out, TLS13_CH_MSG_LEN);
  ensures c->role == \old(c->role) &&
          c->state == \old(c->state) &&
          c->ephem_active == \old(c->ephem_active) &&
          c->peer_pk_pinned == \old(c->peer_pk_pinned);
  ensures Tls13ConnValid{Here}(c);
*/
static void client_encode_ch_preserving(
    const tls13_conn_t *c,
    const uint8_t client_random[TLS13_RANDOM_LEN],
    const uint8_t client_share[HYBRID_CLIENT_SHARE_BYTES],
    uint8_t ch_out[TLS13_CH_MSG_LEN]) {
  client_encode_ch_raw(client_random, client_share, ch_out);
  //@ ghost client_lemma_conn_valid(c);
}

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires c->role == TLS13_ROLE_CLIENT && c->state == TLS13_ST_INIT;
  requires \valid_read(ch_msg + (0 .. TLS13_CH_MSG_LEN - 1));
  requires \valid_read(client_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \valid_read(ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid_read(mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  requires \separated(c, ch_msg + (0 .. TLS13_CH_MSG_LEN - 1));
  requires \separated(c, client_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \separated(c, ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \separated(c, mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns *c;
  ensures \result == TLS13_OK || \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_CLIENT &&
     c->state == TLS13_ST_C_WAIT_SH &&
     c->ephem_active == 1U &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned));
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
static int client_record_ch_and_commit_start(
    tls13_conn_t *c,
    const uint8_t ch_msg[TLS13_CH_MSG_LEN],
    const uint8_t client_random[TLS13_RANDOM_LEN],
    const uint8_t ec_sk[P384_SCALAR_BYTES],
    const uint8_t mlkem_dk[MLKEM_DK_BYTES]) {
  if (tls13_transcript_update(c, ch_msg, TLS13_CH_MSG_LEN) != TLS13_OK) {
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }
  client_commit_start(c, client_random, ec_sk, mlkem_dk);
  return TLS13_OK;
}

/* ============================================================================
 * Public Layer 3 Client Handshake FSM API
 * ============================================================================ */

int tls13_client_start(tls13_conn_t *c,
                       const uint8_t client_random[TLS13_RANDOM_LEN],
                       const uint8_t ec_sk[P384_SCALAR_BYTES],
                       const uint8_t mlkem_d[MLKEM_SEED_BYTES],
                       const uint8_t mlkem_z[MLKEM_SEED_BYTES],
                       uint8_t ch_out[TLS13_CH_MSG_LEN]) {
  uint8_t client_share[HYBRID_CLIENT_SHARE_BYTES];
  uint8_t mlkem_dk_tmp[MLKEM_DK_BYTES];
  uint8_t ch_tmp[TLS13_CH_MSG_LEN];

  if (c->role != TLS13_ROLE_CLIENT || c->state != TLS13_ST_INIT) {
    return TLS13_ERR_STATE;
  }

  if (client_hybrid_keygen(ec_sk, mlkem_d, mlkem_z,
                           client_share, mlkem_dk_tmp) != 0) {
    client_zero_preserving(c, client_share, HYBRID_CLIENT_SHARE_BYTES);
    client_zero_preserving(c, mlkem_dk_tmp, MLKEM_DK_BYTES);
    client_zero_preserving(c, ch_out, TLS13_CH_MSG_LEN);
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }

  tls13_encode_client_hello(client_random, client_share, ch_tmp);
  //@ ghost client_lemma_conn_valid(c);

  if (client_record_ch_and_commit_start(c, ch_tmp, client_random,
                                        ec_sk, mlkem_dk_tmp) != TLS13_OK) {
    client_zero_preserving(c, client_share, HYBRID_CLIENT_SHARE_BYTES);
    client_zero_preserving(c, mlkem_dk_tmp, MLKEM_DK_BYTES);
    client_zero_preserving(c, ch_tmp, TLS13_CH_MSG_LEN);
    client_zero_preserving(c, ch_out, TLS13_CH_MSG_LEN);
    return TLS13_ERR_CRYPTO;
  }
  client_zero_preserving(c, ch_tmp, TLS13_CH_MSG_LEN);
  client_zero_preserving(c, mlkem_dk_tmp, MLKEM_DK_BYTES);
  client_encode_ch_preserving(c, client_random, client_share, ch_out);
  client_zero_preserving(c, client_share, HYBRID_CLIENT_SHARE_BYTES);
  return TLS13_OK;
}

int tls13_client_recv_server_hello(tls13_conn_t *c,
                                   const uint8_t *sh_msg,
                                   uint32_t sh_len) {
  uint8_t srv_random[TLS13_RANDOM_LEN];
  uint8_t srv_share[HYBRID_SERVER_SHARE_BYTES];
  uint8_t hybrid_ss[HYBRID_SS_BYTES];
  uint8_t ch_sh_hash[TLS13_SHA384_HASH_LEN];
  int rc;
  int dec_rc;

  if (c->role != TLS13_ROLE_CLIENT || c->state != TLS13_ST_C_WAIT_SH) {
    return TLS13_ERR_STATE;
  }

  rc = tls13_decode_server_hello(sh_msg, sh_len, srv_random, srv_share);
  if (rc != TLS13_OK) {
    uint8_t alert = (rc == TLS13_ERR_UNSUPPORTED_VERSION)
                      ? TLS13_ALERT_PROTOCOL_VERSION
                      : TLS13_ALERT_ILLEGAL_PARAMETER;
    //@ ghost client_lemma_conn_valid(c);
    client_zero_preserving(c, srv_random, TLS13_RANDOM_LEN);
    client_zero_preserving(c, srv_share, HYBRID_SERVER_SHARE_BYTES);
    client_abort(c, alert);
    return rc;
  }
  //@ ghost client_lemma_conn_valid(c);

  dec_rc = client_decaps_and_zeroize_ephem(c, srv_share, hybrid_ss);

  if (dec_rc != 0) {
    client_zero_preserving(c, hybrid_ss, HYBRID_SS_BYTES);
    client_zero_preserving(c, srv_random, TLS13_RANDOM_LEN);
    client_zero_preserving(c, srv_share, HYBRID_SERVER_SHARE_BYTES);
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }

  if (tls13_transcript_update(c, sh_msg, sh_len) != TLS13_OK) {
    client_zero_preserving(c, hybrid_ss, HYBRID_SS_BYTES);
    client_zero_preserving(c, srv_random, TLS13_RANDOM_LEN);
    client_zero_preserving(c, srv_share, HYBRID_SERVER_SHARE_BYTES);
    client_abort(c, TLS13_ALERT_ILLEGAL_PARAMETER);
    return TLS13_ERR_CRYPTO;
  }

  client_transcript_snapshot_preserving(c, ch_sh_hash);
  client_commit_hs_keys(c, srv_random, hybrid_ss, ch_sh_hash);

  client_zero_preserving(c, hybrid_ss, HYBRID_SS_BYTES);
  client_zero_preserving(c, ch_sh_hash, TLS13_SHA384_HASH_LEN);
  client_zero_preserving(c, srv_random, TLS13_RANDOM_LEN);
  client_zero_preserving(c, srv_share, HYBRID_SERVER_SHARE_BYTES);
  return TLS13_OK;
}

int tls13_client_recv_handshake_record(tls13_conn_t *c,
                                       const uint8_t aad[TLS13_RECORD_AAD_BYTES],
                                       const uint8_t *enc,
                                       uint32_t enc_len) {
  uint8_t msg_buf[TLS13_MAX_HS_RECORD_LEN];
  uint32_t msg_len = 0U;
  uint8_t ctype = 0U;
  uint8_t msg_type;
  int rc;

  if (c->role != TLS13_ROLE_CLIENT || c->hs_keys_active == 0U) {
    return TLS13_ERR_STATE;
  }
  if (c->state != TLS13_ST_C_WAIT_EE &&
      c->state != TLS13_ST_C_WAIT_CR_OR_CERT &&
      c->state != TLS13_ST_C_WAIT_CERT &&
      c->state != TLS13_ST_C_WAIT_CV &&
      c->state != TLS13_ST_C_WAIT_FIN) {
    return TLS13_ERR_STATE;
  }

  if (enc_len < GCM_TAG_BYTES + 1U) {
    client_abort(c, TLS13_ALERT_BAD_RECORD_MAC);
    return TLS13_ERR_BAD_RECORD_MAC;
  }
  if (enc_len > TLS13_MAX_HS_RECORD_LEN) {
    client_abort(c, TLS13_ALERT_RECORD_OVERFLOW);
    return TLS13_ERR_DECODE;
  }

  if (client_unprotect_hs_record(&c->hs_rx_aead, aad, enc, enc_len,
                                 msg_buf, &msg_len, &ctype) != 0) {
    //@ ghost client_lemma_conn_valid(c);
    client_zero_preserving(c, msg_buf, TLS13_MAX_HS_RECORD_LEN);
    client_abort(c, TLS13_ALERT_BAD_RECORD_MAC);
    return TLS13_ERR_BAD_RECORD_MAC;
  }
  //@ ghost client_lemma_conn_valid(c);

  if (ctype == TLS13_CT_ALERT) {
    uint8_t al_lvl = 0U;
    uint8_t al_desc = 0U;
    int rc_al = tls13_decode_alert(msg_buf, msg_len, &al_lvl, &al_desc);
    client_zero_preserving(c, msg_buf, TLS13_MAX_HS_RECORD_LEN);
    if (rc_al != TLS13_OK) {
      client_abort(c, TLS13_ALERT_DECODE_ERROR);
      return TLS13_ERR_DECODE;
    }
    client_abort(c, al_desc);
    return TLS13_ERR_ALERT_RECEIVED;
  }

  if (ctype != TLS13_CT_HANDSHAKE || msg_len < TLS13_HS_HDR_LEN) {
    client_zero_preserving(c, msg_buf, TLS13_MAX_HS_RECORD_LEN);
    client_abort(c, TLS13_ALERT_UNEXPECTED_MESSAGE);
    return TLS13_ERR_UNEXPECTED_MSG;
  }

  msg_type = msg_buf[0];
  if (tls13_client_hs_msg_allowed(c->state, msg_type) != 1) {
    client_zero_preserving(c, msg_buf, TLS13_MAX_HS_RECORD_LEN);
    client_abort(c, TLS13_ALERT_UNEXPECTED_MESSAGE);
    return TLS13_ERR_UNEXPECTED_MSG;
  }

  if (c->state == TLS13_ST_C_WAIT_EE) {
    rc = client_handle_ee(c, msg_buf, msg_len);
  } else if (c->state == TLS13_ST_C_WAIT_CR_OR_CERT &&
             msg_type == TLS13_HS_CERTIFICATE_REQUEST) {
    rc = client_handle_cr(c, msg_buf, msg_len);
  } else if (c->state == TLS13_ST_C_WAIT_CR_OR_CERT ||
             c->state == TLS13_ST_C_WAIT_CERT) {
    rc = client_handle_cert(c, msg_buf, msg_len);
  } else if (c->state == TLS13_ST_C_WAIT_CV) {
    rc = client_handle_cv(c, msg_buf, msg_len);
  } else {
    rc = client_handle_fin(c, msg_buf, msg_len);
  }

  client_zero_preserving(c, msg_buf, TLS13_MAX_HS_RECORD_LEN);
  return rc;
}

int tls13_client_finish(tls13_conn_t *c,
                        const uint8_t *client_pk,
                        const uint8_t *client_sk,
                        const uint8_t *client_sig_rnd,
                        tls13_client_flight_t *flight_out) {
  uint8_t has_auth;

  client_zeroize_flight_preserving(c, flight_out);

  if (c->role != TLS13_ROLE_CLIENT ||
      c->state != TLS13_ST_C_READY_FINISH ||
      c->hs_keys_active == 0U ||
      c->app_keys_active == 0U ||
      c->ephem_active != 0U ||
      c->peer_cert_received == 0U ||
      c->peer_cv_verified == 0U ||
      c->peer_fin_verified == 0U) {
    return TLS13_ERR_STATE;
  }

  has_auth = c->cert_requested;
  if (has_auth != 0U) {
    if (client_pk == NULL || client_sk == NULL || client_sig_rnd == NULL) {
      return TLS13_ERR_INVALID_ARG;
    }
    if (client_emit_mtls_auth(c, client_pk, client_sk, client_sig_rnd,
                              flight_out) != TLS13_OK) {
      return TLS13_ERR_CRYPTO;
    }
  }

  if (client_emit_finished_record(c, has_auth, flight_out) != TLS13_OK) {
    return TLS13_ERR_CRYPTO;
  }

  client_finalize_connected(c);
  return TLS13_OK;
}
