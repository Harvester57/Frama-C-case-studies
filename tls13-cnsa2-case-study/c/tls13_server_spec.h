/*
 * tls13_server_spec.h -- Closed, zero-axiom ACSL specification and verified
 * ISO C99 API for Layer 4: TLS 1.3 CNSA 2.0 1-RTT Server Handshake FSM and
 * Post-Handshake Application Data, KeyUpdate, and CloseNotify Record I/O.
 *
 * Enforces:
 *   - Strict monotonic server FSM:
 *       S_WAIT_CH -> (mTLS: S_WAIT_CLIENT_CERT -> S_WAIT_CLIENT_CV ->)
 *       S_WAIT_CLIENT_FIN -> CONNECTED
 *   - Strict CNSA 2.0 ClientHello & ServerHello random validation
 *   - Immediate ephemeral shared-secret scrub during ServerHello flight
 *   - Immediate handshake secret/key zeroization upon entering CONNECTED
 *   - Strict state == TLS13_ST_CONNECTED && app_keys_active == 1 guard on all
 *     post-handshake application data, KeyUpdate, and CloseNotify operations
 *   - Bounded KeyUpdate ratchet (TLS13_MAX_KEY_UPDATES = 16) with seq = 0 reset
 *   - Clean shutdown and zeroization on CloseNotify; fail-closed abort on errors
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero bitfields, zero signed-shift UB, zero ACSL axioms, zero nested C
 * comments inside ACSL blocks.
 */
#ifndef TLS13_SERVER_SPEC_H
#define TLS13_SERVER_SPEC_H

#include "tls13_cnsa2_types.h"
#include "tls13_wire_spec.h"
#include "tls13_state_spec.h"

/* Pointer-free output container for Server Flight 2 handshake messages */
typedef struct {
  uint8_t  sh_msg[TLS13_SH_MSG_LEN];
  uint8_t  ee_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t  ee_enc[TLS13_EE_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t ee_enc_len;
  uint8_t  has_cert_req;
  uint8_t  cr_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t  cr_enc[TLS13_CR_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t cr_enc_len;
  uint8_t  cert_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t  cert_enc[TLS13_CERT_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t cert_enc_len;
  uint8_t  cv_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t  cv_enc[TLS13_CV_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t cv_enc_len;
  uint8_t  sf_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t  sf_enc[TLS13_FINISHED_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t sf_enc_len;
  uint8_t  ch_sh_hash[TLS13_SHA384_HASH_LEN];
  /* KAT-inspection field only (never transmitted outside sf_enc). */
  uint8_t  server_verify_data[TLS13_FINISHED_LEN];
} tls13_server_flight_t;

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires ch_len == TLS13_CH_MSG_LEN ==>
    \valid_read(ch_msg + (0 .. TLS13_CH_MSG_LEN - 1));
  requires \valid_read(server_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \valid_read(server_ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid_read(mlkem_m + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid_read(server_pk + (0 .. MLDSA_PK_BYTES - 1));
  requires \valid_read(server_sk + (0 .. MLDSA_SK_BYTES - 1));
  requires \valid_read(server_sig_rnd + (0 .. MLDSA_RNDBYTES - 1));
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  requires ch_len == TLS13_CH_MSG_LEN ==>
    \separated(c, flight_out, ch_msg + (0 .. TLS13_CH_MSG_LEN - 1));
  requires \separated(c, flight_out, server_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \separated(c, flight_out, server_ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \separated(c, flight_out, mlkem_m + (0 .. MLKEM_SEED_BYTES - 1));
  requires \separated(c, flight_out, server_pk + (0 .. MLDSA_PK_BYTES - 1));
  requires \separated(c, flight_out, server_sk + (0 .. MLDSA_SK_BYTES - 1));
  requires \separated(c, flight_out, server_sig_rnd + (0 .. MLDSA_RNDBYTES - 1));
  terminates \true;
  exits \false;
  assigns *c, *flight_out;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_STATE ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_UNSUPPORTED_VERSION ||
          \result == TLS13_ERR_UNSUPPORTED_CIPHER ||
          \result == TLS13_ERR_UNSUPPORTED_GROUP ||
          \result == TLS13_ERR_UNSUPPORTED_SIGALG ||
          \result == TLS13_ERR_HRR_REJECTED ||
          \result == TLS13_ERR_DOWNGRADE ||
          \result == TLS13_ERR_CRYPTO;
  ensures (\old(c->role) != TLS13_ROLE_SERVER ||
           \old(c->state) != TLS13_ST_S_WAIT_CH ||
           \old(c->ephem_active) != 0U) ==>
    (\result == TLS13_ERR_STATE && c->state == \old(c->state));
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_SERVER &&
     c->hs_keys_active == 1U &&
     c->app_keys_active == 1U &&
     c->require_client_auth == \old(c->require_client_auth) &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
     Tls13ClientHelloValid{Pre}(ch_msg, ch_len) &&
     Tls13ServerRandomValid{Pre}(server_random) &&
     Tls13EphemScrubbed{Here}(c) &&
     flight_out->has_cert_req == \old(c->require_client_auth) &&
     c->state == (\old(c->require_client_auth) != 0U
                    ? TLS13_ST_S_WAIT_CLIENT_CERT
                    : TLS13_ST_S_WAIT_CLIENT_FIN));
  ensures (\result != TLS13_OK && \result != TLS13_ERR_STATE) ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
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
    tls13_server_flight_t *flight_out);

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid_read(aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires (enc_len >= GCM_TAG_BYTES + 1U && enc_len <= TLS13_MAX_HS_RECORD_LEN) ==>
    \valid_read(enc + (0 .. enc_len - 1));
  requires \separated(c, aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires (enc_len >= GCM_TAG_BYTES + 1U && enc_len <= TLS13_MAX_HS_RECORD_LEN) ==>
    \separated(c, enc + (0 .. enc_len - 1));
  terminates \true;
  exits \false;
  assigns *c;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_STATE ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_UNSUPPORTED_SIGALG ||
          \result == TLS13_ERR_CRYPTO ||
          \result == TLS13_ERR_BAD_SIGNATURE ||
          \result == TLS13_ERR_BAD_FINISHED ||
          \result == TLS13_ERR_BAD_RECORD_MAC ||
          \result == TLS13_ERR_PEER_PK_MISMATCH ||
          \result == TLS13_ERR_ALERT_RECEIVED ||
          \result == TLS13_ERR_UNEXPECTED_MSG;
  ensures (\old(c->role) != TLS13_ROLE_SERVER ||
           \old(c->hs_keys_active) == 0U ||
           \old(c->app_keys_active) == 0U ||
           \old(c->ephem_active) != 0U ||
           (\old(c->state) != TLS13_ST_S_WAIT_CLIENT_CERT &&
            \old(c->state) != TLS13_ST_S_WAIT_CLIENT_CV &&
            \old(c->state) != TLS13_ST_S_WAIT_CLIENT_FIN)) ==>
    (\result == TLS13_ERR_STATE && c->state == \old(c->state));
  ensures (\old(c->role) == TLS13_ROLE_SERVER &&
           \old(c->hs_keys_active) != 0U &&
           \old(c->app_keys_active) != 0U &&
           \old(c->ephem_active) == 0U &&
           (\old(c->state) == TLS13_ST_S_WAIT_CLIENT_CERT ||
            \old(c->state) == TLS13_ST_S_WAIT_CLIENT_CV ||
            (\old(c->state) == TLS13_ST_S_WAIT_CLIENT_FIN &&
             (\old(c->require_client_auth) == 0U ||
              (\old(c->peer_cert_received) == 1U && \old(c->peer_cv_verified) == 1U)))) &&
           enc_len < GCM_TAG_BYTES + 1U) ==>
    (\result == TLS13_ERR_BAD_RECORD_MAC &&
     c->last_alert == TLS13_ALERT_BAD_RECORD_MAC);
  ensures (\old(c->role) == TLS13_ROLE_SERVER &&
           \old(c->hs_keys_active) != 0U &&
           \old(c->app_keys_active) != 0U &&
           \old(c->ephem_active) == 0U &&
           (\old(c->state) == TLS13_ST_S_WAIT_CLIENT_CERT ||
            \old(c->state) == TLS13_ST_S_WAIT_CLIENT_CV ||
            (\old(c->state) == TLS13_ST_S_WAIT_CLIENT_FIN &&
             (\old(c->require_client_auth) == 0U ||
              (\old(c->peer_cert_received) == 1U && \old(c->peer_cv_verified) == 1U)))) &&
           enc_len > TLS13_MAX_HS_RECORD_LEN) ==>
    (\result == TLS13_ERR_DECODE &&
     c->last_alert == TLS13_ALERT_RECORD_OVERFLOW);
  ensures (\old(c->role) == TLS13_ROLE_SERVER &&
           \old(c->hs_keys_active) != 0U &&
           \old(c->app_keys_active) != 0U &&
           \old(c->ephem_active) == 0U &&
           \old(c->state) == TLS13_ST_S_WAIT_CLIENT_CERT) ==>
    ((\result == TLS13_OK &&
      c->state == TLS13_ST_S_WAIT_CLIENT_CV &&
      c->peer_cert_received == 1U &&
      c->peer_pk_pinned == 1U &&
      c->require_client_auth == \old(c->require_client_auth) &&
      (\forall integer i; 0 <= i < MLDSA_PK_BYTES ==>
        c->peer_pk[i] == \old(c->expected_peer_pk[i]))) ||
     (\result != TLS13_OK && c->state == TLS13_ST_ERROR));
  ensures (\old(c->role) == TLS13_ROLE_SERVER &&
           \old(c->hs_keys_active) != 0U &&
           \old(c->app_keys_active) != 0U &&
           \old(c->ephem_active) == 0U &&
           \old(c->state) == TLS13_ST_S_WAIT_CLIENT_CV) ==>
    ((\result == TLS13_OK &&
      c->state == TLS13_ST_S_WAIT_CLIENT_FIN &&
      c->peer_cv_verified == 1U &&
      c->peer_cert_received == \old(c->peer_cert_received) &&
      c->require_client_auth == \old(c->require_client_auth)) ||
     (\result != TLS13_OK &&
      c->state == TLS13_ST_ERROR &&
      c->peer_cv_verified == \old(c->peer_cv_verified)));
  ensures (\old(c->role) == TLS13_ROLE_SERVER &&
           \old(c->hs_keys_active) != 0U &&
           \old(c->app_keys_active) != 0U &&
           \old(c->ephem_active) == 0U &&
           \old(c->state) == TLS13_ST_S_WAIT_CLIENT_FIN &&
           (\old(c->require_client_auth) == 0U ||
            (\old(c->peer_cert_received) == 1U && \old(c->peer_cv_verified) == 1U))) ==>
    ((\result == TLS13_OK &&
      c->state == TLS13_ST_CONNECTED &&
      c->peer_fin_verified == 1U &&
      c->pending_key_update_tx == 0U &&
      Tls13EphemScrubbed{Here}(c) &&
      Tls13HsKeysScrubbed{Here}(c) &&
      Tls13BytesZero{Here}(&c->master_secret[0], TLS13_SHA384_HASH_LEN) &&
      Tls13BytesZero{Here}(&c->sf_transcript_hash[0], TLS13_SHA384_HASH_LEN) &&
      c->app_keys_active == 1U) ||
     (\result != TLS13_OK && c->state == TLS13_ST_ERROR));
  ensures (\result != TLS13_OK && \result != TLS13_ERR_STATE) ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
int tls13_server_recv_client_record(tls13_conn_t *c,
                                    const uint8_t aad[TLS13_RECORD_AAD_BYTES],
                                    const uint8_t *enc,
                                    uint32_t enc_len);

/* ============================================================================
 * Shared Post-Handshake Application Data, KeyUpdate, and CloseNotify APIs
 * ============================================================================ */

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires (pt_len > 0U && pt_len <= TLS13_MAX_APP_PAYLOAD_LEN) ==>
    \valid_read(pt + (0 .. pt_len - 1));
  requires \valid(aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires pt_len <= TLS13_MAX_APP_PAYLOAD_LEN ==>
    \valid(enc_out + (0 .. pt_len + GCM_TAG_BYTES));
  requires \valid(enc_len_out);
  requires \separated(c,
                      aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1),
                      enc_len_out);
  requires (pt_len > 0U && pt_len <= TLS13_MAX_APP_PAYLOAD_LEN) ==>
    \separated(pt + (0 .. pt_len - 1),
               c,
               aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1),
               enc_len_out);
  requires pt_len <= TLS13_MAX_APP_PAYLOAD_LEN ==>
    \separated(enc_out + (0 .. pt_len + GCM_TAG_BYTES),
               c,
               aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1),
               enc_len_out);
  requires (pt_len > 0U && pt_len <= TLS13_MAX_APP_PAYLOAD_LEN) ==>
    \separated(pt + (0 .. pt_len - 1),
               enc_out + (0 .. pt_len + GCM_TAG_BYTES));
  terminates \true;
  exits \false;
  assigns *c,
          aad_out[0 .. TLS13_RECORD_AAD_BYTES - 1],
          enc_out[0 .. (pt_len <= TLS13_MAX_APP_PAYLOAD_LEN
                        ? (integer)(pt_len + GCM_TAG_BYTES) : -1)],
          *enc_len_out;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_STATE ||
          \result == TLS13_ERR_INVALID_ARG ||
          \result == TLS13_ERR_CRYPTO;
  ensures (\old(c->state) != TLS13_ST_CONNECTED ||
           \old(c->app_keys_active) == 0U ||
           \old(c->pending_key_update_tx) != 0U) ==>
    (\result == TLS13_ERR_STATE &&
     c->state == \old(c->state) &&
     *enc_len_out == 0U);
  ensures (\old(c->state) == TLS13_ST_CONNECTED &&
           \old(c->app_keys_active) != 0U &&
           \old(c->pending_key_update_tx) == 0U &&
           pt_len > TLS13_MAX_APP_PAYLOAD_LEN) ==>
    (\result == TLS13_ERR_INVALID_ARG &&
     c->state == TLS13_ST_CONNECTED &&
     *enc_len_out == 0U);
  ensures (\old(c->state) == TLS13_ST_CONNECTED &&
           \old(c->app_keys_active) != 0U &&
           \old(c->pending_key_update_tx) == 0U &&
           pt_len <= TLS13_MAX_APP_PAYLOAD_LEN &&
           \old(c->app_tx_aead.seq) >= TLS13_MAX_APP_SEQ) ==>
    \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->state == TLS13_ST_CONNECTED &&
     *enc_len_out == pt_len + 1U + GCM_TAG_BYTES &&
     TLS13_AadValid{Here}(aad_out, *enc_len_out) &&
     c->app_tx_aead.seq == \old(c->app_tx_aead.seq) + 1ULL &&
     c->app_tx_aead.seq <= TLS13_MAX_APP_SEQ);
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
int tls13_app_send(tls13_conn_t *c,
                   const uint8_t *pt,
                   uint32_t pt_len,
                   uint8_t aad_out[TLS13_RECORD_AAD_BYTES],
                   uint8_t *enc_out,
                   uint32_t *enc_len_out);

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid(aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid(enc_out + (0 .. TLS13_KEY_UPDATE_MSG_LEN + GCM_TAG_BYTES));
  requires \valid(enc_len_out);
  requires \separated(c,
                      aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1),
                      enc_out + (0 .. TLS13_KEY_UPDATE_MSG_LEN + GCM_TAG_BYTES),
                      enc_len_out);
  terminates \true;
  exits \false;
  assigns *c,
          aad_out[0 .. TLS13_RECORD_AAD_BYTES - 1],
          enc_out[0 .. TLS13_KEY_UPDATE_MSG_LEN + GCM_TAG_BYTES],
          *enc_len_out;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_STATE ||
          \result == TLS13_ERR_INVALID_ARG ||
          \result == TLS13_ERR_KEY_UPDATE_LIMIT ||
          \result == TLS13_ERR_CRYPTO;
  ensures (\old(c->state) != TLS13_ST_CONNECTED || \old(c->app_keys_active) == 0U) ==>
    (\result == TLS13_ERR_STATE && *enc_len_out == 0U);
  ensures (\old(c->state) == TLS13_ST_CONNECTED &&
           \old(c->app_keys_active) != 0U &&
           (request_update >= 2U ||
            (\old(c->pending_key_update_tx) != 0U &&
             request_update != TLS13_KEY_UPDATE_NOT_REQUESTED))) ==>
    (\result == TLS13_ERR_INVALID_ARG && *enc_len_out == 0U);
  ensures (\old(c->state) == TLS13_ST_CONNECTED &&
           \old(c->app_keys_active) != 0U &&
           request_update < 2U &&
           (\old(c->pending_key_update_tx) == 0U ||
            request_update == TLS13_KEY_UPDATE_NOT_REQUESTED) &&
           \old(c->key_updates_tx) >= TLS13_MAX_KEY_UPDATES) ==>
    (\result == TLS13_ERR_KEY_UPDATE_LIMIT &&
     c->key_updates_tx == \old(c->key_updates_tx) &&
     *enc_len_out == 0U);
  ensures (\old(c->state) == TLS13_ST_CONNECTED &&
           \old(c->app_keys_active) != 0U &&
           request_update < 2U &&
           (\old(c->pending_key_update_tx) == 0U ||
            request_update == TLS13_KEY_UPDATE_NOT_REQUESTED) &&
           \old(c->key_updates_tx) < TLS13_MAX_KEY_UPDATES &&
           \old(c->app_tx_aead.seq) >= TLS13_MAX_APP_SEQ) ==>
    \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->state == TLS13_ST_CONNECTED &&
     c->app_tx_aead.seq == 0ULL &&
     c->key_updates_tx == \old(c->key_updates_tx) + 1U &&
     c->pending_key_update_tx == 0U &&
     *enc_len_out == TLS13_KEY_UPDATE_MSG_LEN + 1U + GCM_TAG_BYTES &&
     TLS13_AadValid{Here}(aad_out, *enc_len_out));
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
int tls13_send_key_update(
    tls13_conn_t *c,
    uint8_t request_update,
    uint8_t aad_out[TLS13_RECORD_AAD_BYTES],
    uint8_t enc_out[TLS13_KEY_UPDATE_MSG_LEN + 1U + GCM_TAG_BYTES],
    uint32_t *enc_len_out);

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid(aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid(enc_out + (0 .. TLS13_ALERT_LEN + GCM_TAG_BYTES));
  requires \valid(enc_len_out);
  requires \separated(c,
                      aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1),
                      enc_out + (0 .. TLS13_ALERT_LEN + GCM_TAG_BYTES),
                      enc_len_out);
  terminates \true;
  exits \false;
  assigns *c,
          aad_out[0 .. TLS13_RECORD_AAD_BYTES - 1],
          enc_out[0 .. TLS13_ALERT_LEN + GCM_TAG_BYTES],
          *enc_len_out;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_STATE ||
          \result == TLS13_ERR_CRYPTO;
  ensures (\old(c->state) != TLS13_ST_CONNECTED || \old(c->app_keys_active) == 0U) ==>
    (\result == TLS13_ERR_STATE && *enc_len_out == 0U);
  ensures (\old(c->state) == TLS13_ST_CONNECTED &&
           \old(c->app_keys_active) != 0U &&
           \old(c->app_tx_aead.seq) >= TLS13_MAX_APP_SEQ) ==>
    \result == TLS13_ERR_CRYPTO;
  ensures \result == TLS13_OK ==>
    (c->state == TLS13_ST_CLOSED &&
     c->pending_key_update_tx == 0U &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c) &&
     *enc_len_out == TLS13_ALERT_LEN + 1U + GCM_TAG_BYTES &&
     TLS13_AadValid{Here}(aad_out, *enc_len_out));
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
int tls13_send_close_notify(
    tls13_conn_t *c,
    uint8_t aad_out[TLS13_RECORD_AAD_BYTES],
    uint8_t enc_out[TLS13_ALERT_LEN + 1U + GCM_TAG_BYTES],
    uint32_t *enc_len_out);

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid_read(aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires (enc_len >= GCM_TAG_BYTES + 1U &&
            enc_len <= TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES) ==>
    \valid_read(enc + (0 .. enc_len - 1));
  requires \valid(content_type_out);
  requires \valid(pt_out + (0 .. TLS13_MAX_APP_PAYLOAD_LEN - 1));
  requires \valid(pt_len_out);
  requires \valid(peer_ku_req_out);
  requires \separated(c,
                      aad + (0 .. TLS13_RECORD_AAD_BYTES - 1),
                      content_type_out,
                      pt_out + (0 .. TLS13_MAX_APP_PAYLOAD_LEN - 1),
                      pt_len_out,
                      peer_ku_req_out);
  requires (enc_len >= GCM_TAG_BYTES + 1U &&
            enc_len <= TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES) ==>
    \separated(enc + (0 .. enc_len - 1),
               c,
               content_type_out,
               pt_out + (0 .. TLS13_MAX_APP_PAYLOAD_LEN - 1),
               pt_len_out,
               peer_ku_req_out);
  terminates \true;
  exits \false;
  assigns *c,
          *content_type_out,
          pt_out[0 .. TLS13_MAX_APP_PAYLOAD_LEN - 1],
          *pt_len_out,
          *peer_ku_req_out;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_STATE ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_CRYPTO ||
          \result == TLS13_ERR_BAD_RECORD_MAC ||
          \result == TLS13_ERR_KEY_UPDATE_LIMIT ||
          \result == TLS13_ERR_ALERT_RECEIVED ||
          \result == TLS13_ERR_UNEXPECTED_MSG;
  ensures (\old(c->state) != TLS13_ST_CONNECTED || \old(c->app_keys_active) == 0U) ==>
    (\result == TLS13_ERR_STATE &&
     c->state == \old(c->state) &&
     *pt_len_out == 0U &&
     *content_type_out == 0U &&
     *peer_ku_req_out == 0U);
  ensures (\old(c->state) == TLS13_ST_CONNECTED &&
           \old(c->app_keys_active) != 0U &&
           enc_len < GCM_TAG_BYTES + 1U) ==>
    (\result == TLS13_ERR_BAD_RECORD_MAC &&
     c->last_alert == TLS13_ALERT_BAD_RECORD_MAC);
  ensures (\old(c->state) == TLS13_ST_CONNECTED &&
           \old(c->app_keys_active) != 0U &&
           enc_len > TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES) ==>
    (\result == TLS13_ERR_DECODE &&
     c->last_alert == TLS13_ALERT_RECORD_OVERFLOW);
  ensures (\old(c->state) == TLS13_ST_CONNECTED &&
           \old(c->app_keys_active) != 0U &&
           enc_len >= GCM_TAG_BYTES + 1U &&
           enc_len <= TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES &&
           \old(c->app_rx_aead.seq) >= TLS13_MAX_APP_SEQ) ==>
    \result == TLS13_ERR_CRYPTO;
  ensures (\result != TLS13_OK && \result != TLS13_ERR_STATE) ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures \result == TLS13_ERR_BAD_RECORD_MAC ==> *pt_len_out == 0U;
  ensures (\result == TLS13_OK && *content_type_out == TLS13_CT_APPLICATION_DATA) ==>
    (c->state == TLS13_ST_CONNECTED &&
     c->app_keys_active == 1U &&
     c->app_rx_aead.seq == \old(c->app_rx_aead.seq) + 1ULL &&
     c->app_rx_aead.seq <= TLS13_MAX_APP_SEQ &&
     c->pending_key_update_tx == \old(c->pending_key_update_tx) &&
     *pt_len_out <= TLS13_MAX_APP_PAYLOAD_LEN &&
     *pt_len_out < enc_len - GCM_TAG_BYTES &&
     *peer_ku_req_out == 0U);
  ensures (\result == TLS13_OK && *content_type_out == TLS13_CT_HANDSHAKE) ==>
    (c->state == TLS13_ST_CONNECTED &&
     c->app_rx_aead.seq == 0ULL &&
     c->key_updates_rx == \old(c->key_updates_rx) + 1U &&
     *peer_ku_req_out <= 1U &&
     (*peer_ku_req_out == TLS13_KEY_UPDATE_REQUESTED ==>
       c->pending_key_update_tx == 1U));
  ensures (\result == TLS13_OK && *content_type_out == TLS13_CT_ALERT) ==>
    (c->state == TLS13_ST_CLOSED &&
     c->last_alert == TLS13_ALERT_CLOSE_NOTIFY &&
     pt_out[0] == TLS13_ALERT_WARNING &&
     pt_out[1] == TLS13_ALERT_CLOSE_NOTIFY &&
     *pt_len_out == TLS13_ALERT_LEN &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures \result == TLS13_OK ==>
    (*content_type_out == TLS13_CT_APPLICATION_DATA ||
     *content_type_out == TLS13_CT_HANDSHAKE ||
     *content_type_out == TLS13_CT_ALERT);
  ensures Tls13ConnValid{Here}(c);
*/
int tls13_app_recv(tls13_conn_t *c,
                   const uint8_t aad[TLS13_RECORD_AAD_BYTES],
                   const uint8_t *enc,
                   uint32_t enc_len,
                   uint8_t *content_type_out,
                   uint8_t *pt_out,
                   uint32_t *pt_len_out,
                   uint8_t *peer_ku_req_out);

#endif /* TLS13_SERVER_SPEC_H */
