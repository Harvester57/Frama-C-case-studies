/*
 * tls13_state_spec.h -- Closed, zero-axiom ACSL specification and verified
 * ISO C99 API for Layer 2: TLS 1.3 CNSA 2.0 connection lifecycle, secret
 * zeroization invariants, running SHA-384 transcript management, and
 * RFC 8446 Section 7.2 KeyUpdate traffic-secret ratcheting.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero bitfields, zero signed-shift UB, zero ACSL axioms, zero nested C
 * comments inside ACSL blocks.
 */
#ifndef TLS13_STATE_SPEC_H
#define TLS13_STATE_SPEC_H

#include "tls13_cnsa2_types.h"

/*@
  predicate Tls13BytesZero{L}(uint8_t *buf, integer len) =
    \forall integer i; 0 <= i < len ==> buf[i] == 0;

  predicate Tls13AeadZero{L}(tls13_aead_ctx_t *a) =
    Tls13BytesZero{L}(&a->key[0], AES256_KEY_BYTES) &&
    Tls13BytesZero{L}(&a->iv[0], GCM_IV96_BYTES) &&
    a->seq == 0;

  predicate Tls13EphemScrubbed{L}(tls13_conn_t *c) =
    c->ephem_active == 0 &&
    Tls13BytesZero{L}(&c->ephem_ec_sk[0], P384_SCALAR_BYTES) &&
    Tls13BytesZero{L}(&c->ephem_mlkem_dk[0], MLKEM_DK_BYTES);

  predicate Tls13HsKeysScrubbed{L}(tls13_conn_t *c) =
    c->hs_keys_active == 0 &&
    Tls13BytesZero{L}(&c->handshake_secret[0], TLS13_SHA384_HASH_LEN) &&
    Tls13BytesZero{L}(&c->client_hs_traffic_secret[0], TLS13_SHA384_HASH_LEN) &&
    Tls13BytesZero{L}(&c->server_hs_traffic_secret[0], TLS13_SHA384_HASH_LEN) &&
    Tls13AeadZero{L}(&c->hs_tx_aead) &&
    Tls13AeadZero{L}(&c->hs_rx_aead);

  predicate Tls13AppKeysScrubbed{L}(tls13_conn_t *c) =
    c->app_keys_active == 0 &&
    Tls13BytesZero{L}(&c->master_secret[0], TLS13_SHA384_HASH_LEN) &&
    Tls13BytesZero{L}(&c->sf_transcript_hash[0], TLS13_SHA384_HASH_LEN) &&
    Tls13BytesZero{L}(&c->client_app_traffic_secret[0], TLS13_SHA384_HASH_LEN) &&
    Tls13BytesZero{L}(&c->server_app_traffic_secret[0], TLS13_SHA384_HASH_LEN) &&
    Tls13AeadZero{L}(&c->app_tx_aead) &&
    Tls13AeadZero{L}(&c->app_rx_aead);

  predicate Tls13ClientState(tls13_state_t s) =
    s == TLS13_ST_INIT ||
    s == TLS13_ST_C_WAIT_SH ||
    s == TLS13_ST_C_WAIT_EE ||
    s == TLS13_ST_C_WAIT_CR_OR_CERT ||
    s == TLS13_ST_C_WAIT_CERT ||
    s == TLS13_ST_C_WAIT_CV ||
    s == TLS13_ST_C_WAIT_FIN ||
    s == TLS13_ST_C_READY_FINISH ||
    s == TLS13_ST_CONNECTED ||
    s == TLS13_ST_CLOSED ||
    s == TLS13_ST_ERROR;

  predicate Tls13ServerState(tls13_state_t s) =
    s == TLS13_ST_S_WAIT_CH ||
    s == TLS13_ST_S_WAIT_CLIENT_CERT ||
    s == TLS13_ST_S_WAIT_CLIENT_CV ||
    s == TLS13_ST_S_WAIT_CLIENT_FIN ||
    s == TLS13_ST_CONNECTED ||
    s == TLS13_ST_CLOSED ||
    s == TLS13_ST_ERROR;

  predicate Tls13ConnValid{L}(tls13_conn_t *c) =
    (c->role == TLS13_ROLE_CLIENT || c->role == TLS13_ROLE_SERVER) &&
    (c->role == TLS13_ROLE_CLIENT ==> Tls13ClientState(c->state)) &&
    (c->role == TLS13_ROLE_SERVER ==> Tls13ServerState(c->state)) &&
    (c->role == TLS13_ROLE_CLIENT ==> c->require_client_auth == 0) &&
    c->require_client_auth <= 1 &&
    c->cert_requested <= 1 &&
    c->peer_cert_received <= 1 &&
    c->peer_cv_verified <= 1 &&
    c->peer_fin_verified <= 1 &&
    c->hs_keys_active <= 1 &&
    c->app_keys_active <= 1 &&
    c->ephem_active <= 1 &&
    c->peer_pk_pinned <= 1 &&
    c->pending_key_update_tx <= 1 &&
    (c->state != TLS13_ST_CONNECTED ==> c->pending_key_update_tx == 0) &&
    c->transcript.buf_len < SHA384_BLOCK_LEN &&
    c->transcript.len_hi < 0xFFFFFFFFFFFFFFFFULL &&
    c->key_updates_tx <= TLS13_MAX_KEY_UPDATES &&
    c->key_updates_rx <= TLS13_MAX_KEY_UPDATES &&
    ((c->state == TLS13_ST_ERROR || c->state == TLS13_ST_CLOSED) ==>
      (Tls13EphemScrubbed{L}(c) &&
       Tls13HsKeysScrubbed{L}(c) &&
       Tls13AppKeysScrubbed{L}(c))) &&
    (c->state == TLS13_ST_CONNECTED ==>
      (Tls13EphemScrubbed{L}(c) &&
       Tls13HsKeysScrubbed{L}(c) &&
       Tls13BytesZero{L}(&c->master_secret[0], TLS13_SHA384_HASH_LEN) &&
       Tls13BytesZero{L}(&c->sf_transcript_hash[0], TLS13_SHA384_HASH_LEN) &&
       c->app_keys_active == 1 &&
       c->peer_fin_verified == 1 &&
       (c->role == TLS13_ROLE_CLIENT ==>
         (c->peer_cert_received == 1 && c->peer_cv_verified == 1)) &&
       ((c->role == TLS13_ROLE_SERVER && c->require_client_auth != 0) ==>
         (c->peer_cert_received == 1 && c->peer_cv_verified == 1)))) &&
    (c->ephem_active == 0 ==> Tls13EphemScrubbed{L}(c)) &&
    (c->hs_keys_active == 0 ==> Tls13HsKeysScrubbed{L}(c)) &&
    (c->app_keys_active == 0 ==> Tls13AppKeysScrubbed{L}(c));
*/

/*@
  requires \valid(c);
  terminates \true;
  exits \false;
  assigns *c;
  ensures \result == TLS13_OK || \result == TLS13_ERR_INVALID_ARG;
  ensures (role != TLS13_ROLE_CLIENT && role != TLS13_ROLE_SERVER) ==>
    \result == TLS13_ERR_INVALID_ARG;
  ensures (role == TLS13_ROLE_CLIENT || role == TLS13_ROLE_SERVER) ==>
    (\result == TLS13_OK &&
     c->role == role &&
     c->state == (role == TLS13_ROLE_CLIENT ? TLS13_ST_INIT : TLS13_ST_S_WAIT_CH) &&
     c->require_client_auth ==
       ((role == TLS13_ROLE_SERVER && require_client_auth != 0U) ? 1U : 0U) &&
     c->cert_requested == 0U &&
     c->peer_cert_received == 0U &&
     c->peer_cv_verified == 0U &&
     c->peer_fin_verified == 0U &&
     c->peer_pk_pinned == 0U &&
     c->pending_key_update_tx == 0U &&
     c->key_updates_tx == 0U &&
     c->key_updates_rx == 0U &&
     c->last_alert == 0U);
  ensures (role == TLS13_ROLE_CLIENT || role == TLS13_ROLE_SERVER) ==>
    Tls13EphemScrubbed{Here}(c);
  ensures (role == TLS13_ROLE_CLIENT || role == TLS13_ROLE_SERVER) ==>
    Tls13HsKeysScrubbed{Here}(c);
  ensures (role == TLS13_ROLE_CLIENT || role == TLS13_ROLE_SERVER) ==>
    Tls13AppKeysScrubbed{Here}(c);
  ensures (role == TLS13_ROLE_CLIENT || role == TLS13_ROLE_SERVER) ==>
    Tls13ConnValid{Here}(c);
*/
int tls13_conn_init(tls13_conn_t *c, uint8_t role, uint8_t require_client_auth);

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid_read(pk + (0 .. MLDSA_PK_BYTES - 1));
  requires \separated(c, pk + (0 .. MLDSA_PK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns c->expected_peer_pk[0 .. MLDSA_PK_BYTES - 1], c->peer_pk_pinned;
  ensures \result == TLS13_OK || \result == TLS13_ERR_STATE;
  ensures ((\old(c->role) == TLS13_ROLE_CLIENT && \old(c->state) == TLS13_ST_INIT) ||
           (\old(c->role) == TLS13_ROLE_SERVER && \old(c->state) == TLS13_ST_S_WAIT_CH)) ==>
    (\result == TLS13_OK &&
     c->peer_pk_pinned == 1U &&
     (\forall integer i; 0 <= i < MLDSA_PK_BYTES ==>
       c->expected_peer_pk[i] == pk[i]));
  ensures !((\old(c->role) == TLS13_ROLE_CLIENT && \old(c->state) == TLS13_ST_INIT) ||
            (\old(c->role) == TLS13_ROLE_SERVER && \old(c->state) == TLS13_ST_S_WAIT_CH)) ==>
    (\result == TLS13_ERR_STATE &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
     (\forall integer i; 0 <= i < MLDSA_PK_BYTES ==>
       c->expected_peer_pk[i] == \old(c->expected_peer_pk[i])));
  ensures Tls13ConnValid{Here}(c);
*/
int tls13_conn_pin_peer_pk(tls13_conn_t *c, const uint8_t pk[MLDSA_PK_BYTES]);

/*@
  requires \valid(c);
  terminates \true;
  exits \false;
  assigns c->ephem_ec_sk[0 .. P384_SCALAR_BYTES - 1],
          c->ephem_mlkem_dk[0 .. MLKEM_DK_BYTES - 1],
          c->ephem_active;
  ensures Tls13EphemScrubbed{Here}(c);
*/
void tls13_conn_zeroize_ephem(tls13_conn_t *c);

/*@
  requires \valid(c);
  terminates \true;
  exits \false;
  assigns c->handshake_secret[0 .. TLS13_SHA384_HASH_LEN - 1],
          c->client_hs_traffic_secret[0 .. TLS13_SHA384_HASH_LEN - 1],
          c->server_hs_traffic_secret[0 .. TLS13_SHA384_HASH_LEN - 1],
          c->hs_tx_aead.key[0 .. AES256_KEY_BYTES - 1],
          c->hs_tx_aead.iv[0 .. GCM_IV96_BYTES - 1],
          c->hs_tx_aead.seq,
          c->hs_rx_aead.key[0 .. AES256_KEY_BYTES - 1],
          c->hs_rx_aead.iv[0 .. GCM_IV96_BYTES - 1],
          c->hs_rx_aead.seq,
          c->hs_keys_active;
  ensures Tls13HsKeysScrubbed{Here}(c);
*/
void tls13_conn_zeroize_hs_keys(tls13_conn_t *c);

/*@
  requires \valid(c);
  terminates \true;
  exits \false;
  assigns c->master_secret[0 .. TLS13_SHA384_HASH_LEN - 1],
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
  ensures Tls13AppKeysScrubbed{Here}(c);
*/
void tls13_conn_zeroize_app_keys(tls13_conn_t *c);

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  terminates \true;
  exits \false;
  assigns c->state,
          c->last_alert,
          c->pending_key_update_tx,
          c->ephem_ec_sk[0 .. P384_SCALAR_BYTES - 1],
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
  ensures c->state == TLS13_ST_ERROR;
  ensures c->last_alert == alert_desc;
  ensures c->pending_key_update_tx == 0U;
  ensures Tls13EphemScrubbed{Here}(c);
  ensures Tls13HsKeysScrubbed{Here}(c);
  ensures Tls13AppKeysScrubbed{Here}(c);
  ensures Tls13ConnValid{Here}(c);
*/
void tls13_conn_abort(tls13_conn_t *c, uint8_t alert_desc);

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  terminates \true;
  exits \false;
  assigns c->state,
          c->pending_key_update_tx,
          c->ephem_ec_sk[0 .. P384_SCALAR_BYTES - 1],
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
  ensures c->state == TLS13_ST_CLOSED;
  ensures c->pending_key_update_tx == 0U;
  ensures Tls13EphemScrubbed{Here}(c);
  ensures Tls13HsKeysScrubbed{Here}(c);
  ensures Tls13AppKeysScrubbed{Here}(c);
  ensures Tls13ConnValid{Here}(c);
*/
void tls13_conn_close(tls13_conn_t *c);

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires (len > 0 && len <= SHA384_MAX_MSG_LEN) ==>
    \valid_read(msg + (0 .. len - 1));
  requires (len > 0 && len <= SHA384_MAX_MSG_LEN) ==>
    \separated(c, msg + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns c->transcript;
  ensures \result == TLS13_OK || \result == TLS13_ERR_INVALID_ARG;
  ensures (len > SHA384_MAX_MSG_LEN ||
           \old(c->transcript.len_hi) >= 0xFFFFFFFFFFFFFFFEULL) ==>
    \result == TLS13_ERR_INVALID_ARG;
  ensures (len <= SHA384_MAX_MSG_LEN &&
           \old(c->transcript.len_hi) < 0xFFFFFFFFFFFFFFFEULL) ==>
    \result == TLS13_OK;
  ensures Tls13ConnValid{Here}(c);
*/
int tls13_transcript_update(tls13_conn_t *c, const uint8_t *msg, uint32_t len);

/*@
  requires \valid_read(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid(hash_out + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \separated(c, hash_out + (0 .. TLS13_SHA384_HASH_LEN - 1));
  terminates \true;
  exits \false;
  assigns hash_out[0 .. TLS13_SHA384_HASH_LEN - 1];
*/
void tls13_transcript_snapshot(const tls13_conn_t *c,
                               uint8_t hash_out[TLS13_SHA384_HASH_LEN]);

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  terminates \true;
  exits \false;
  assigns c->client_app_traffic_secret[0 .. TLS13_SHA384_HASH_LEN - 1],
          c->server_app_traffic_secret[0 .. TLS13_SHA384_HASH_LEN - 1],
          c->app_tx_aead,
          c->key_updates_tx;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_STATE ||
          \result == TLS13_ERR_KEY_UPDATE_LIMIT;
  ensures (\old(c->state) != TLS13_ST_CONNECTED || \old(c->app_keys_active) == 0U) ==>
    (\result == TLS13_ERR_STATE &&
     c->key_updates_tx == \old(c->key_updates_tx) &&
     c->app_tx_aead.seq == \old(c->app_tx_aead.seq));
  ensures (\old(c->state) == TLS13_ST_CONNECTED &&
           \old(c->app_keys_active) != 0U &&
           \old(c->key_updates_tx) >= TLS13_MAX_KEY_UPDATES) ==>
    (\result == TLS13_ERR_KEY_UPDATE_LIMIT &&
     c->key_updates_tx == \old(c->key_updates_tx) &&
     c->app_tx_aead.seq == \old(c->app_tx_aead.seq));
  ensures (\old(c->state) == TLS13_ST_CONNECTED &&
           \old(c->app_keys_active) != 0U &&
           \old(c->key_updates_tx) < TLS13_MAX_KEY_UPDATES) ==>
    (\result == TLS13_OK &&
     c->app_tx_aead.seq == 0ULL &&
     c->key_updates_tx == \old(c->key_updates_tx) + 1U);
  ensures \old(c->role) == TLS13_ROLE_CLIENT ==>
    (\forall integer i; 0 <= i < TLS13_SHA384_HASH_LEN ==>
      c->server_app_traffic_secret[i] == \old(c->server_app_traffic_secret[i]));
  ensures \old(c->role) == TLS13_ROLE_SERVER ==>
    (\forall integer i; 0 <= i < TLS13_SHA384_HASH_LEN ==>
      c->client_app_traffic_secret[i] == \old(c->client_app_traffic_secret[i]));
  ensures Tls13ConnValid{Here}(c);
*/
int tls13_key_update_tx(tls13_conn_t *c);

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  terminates \true;
  exits \false;
  assigns c->client_app_traffic_secret[0 .. TLS13_SHA384_HASH_LEN - 1],
          c->server_app_traffic_secret[0 .. TLS13_SHA384_HASH_LEN - 1],
          c->app_rx_aead,
          c->key_updates_rx;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_STATE ||
          \result == TLS13_ERR_KEY_UPDATE_LIMIT;
  ensures (\old(c->state) != TLS13_ST_CONNECTED || \old(c->app_keys_active) == 0U) ==>
    (\result == TLS13_ERR_STATE &&
     c->key_updates_rx == \old(c->key_updates_rx) &&
     c->app_rx_aead.seq == \old(c->app_rx_aead.seq));
  ensures (\old(c->state) == TLS13_ST_CONNECTED &&
           \old(c->app_keys_active) != 0U &&
           \old(c->key_updates_rx) >= TLS13_MAX_KEY_UPDATES) ==>
    (\result == TLS13_ERR_KEY_UPDATE_LIMIT &&
     c->key_updates_rx == \old(c->key_updates_rx) &&
     c->app_rx_aead.seq == \old(c->app_rx_aead.seq));
  ensures (\old(c->state) == TLS13_ST_CONNECTED &&
           \old(c->app_keys_active) != 0U &&
           \old(c->key_updates_rx) < TLS13_MAX_KEY_UPDATES) ==>
    (\result == TLS13_OK &&
     c->app_rx_aead.seq == 0ULL &&
     c->key_updates_rx == \old(c->key_updates_rx) + 1U);
  ensures \old(c->role) == TLS13_ROLE_CLIENT ==>
    (\forall integer i; 0 <= i < TLS13_SHA384_HASH_LEN ==>
      c->client_app_traffic_secret[i] == \old(c->client_app_traffic_secret[i]));
  ensures \old(c->role) == TLS13_ROLE_SERVER ==>
    (\forall integer i; 0 <= i < TLS13_SHA384_HASH_LEN ==>
      c->server_app_traffic_secret[i] == \old(c->server_app_traffic_secret[i]));
  ensures Tls13ConnValid{Here}(c);
*/
int tls13_key_update_rx(tls13_conn_t *c);

#endif /* TLS13_STATE_SPEC_H */
