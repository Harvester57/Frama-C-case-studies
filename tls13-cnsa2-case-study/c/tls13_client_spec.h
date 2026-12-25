/*
 * tls13_client_spec.h -- Closed, zero-axiom ACSL specification and verified
 * ISO C99 API for Layer 3: TLS 1.3 CNSA 2.0 1-RTT Client Handshake FSM.
 *
 * Enforces:
 *   - Strict monotonic client FSM:
 *       INIT -> C_WAIT_SH -> C_WAIT_EE -> C_WAIT_CR_OR_CERT ->
 *       (optional C_WAIT_CERT) -> C_WAIT_CV -> C_WAIT_FIN ->
 *       C_READY_FINISH -> CONNECTED
 *   - Immediate ephemeral key zeroization (P-384 scalar + ML-KEM-1024 dk)
 *     upon processing ServerHello (on both success and error paths)
 *   - Constant-time peer RPK pinning and Finished MAC verification via
 *     aes256_ct_memeq
 *   - Pure FIPS 204 ML-DSA-87 CertificateVerify verification and signing
 *     with empty context (ctx = NULL, ctx_len = 0)
 *   - Immediate handshake secret/key zeroization upon entering CONNECTED
 *   - Fail-closed tls13_conn_abort on protocol, wire, or cryptographic errors
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero bitfields, zero signed-shift UB, zero ACSL axioms, zero nested C
 * comments inside ACSL blocks.
 */
#ifndef TLS13_CLIENT_SPEC_H
#define TLS13_CLIENT_SPEC_H

#include "tls13_cnsa2_types.h"
#include "tls13_wire_spec.h"
#include "tls13_state_spec.h"

/* Pointer-free output container for Client Flight 3 encrypted handshake records */
typedef struct {
  uint8_t  has_client_auth;
  uint8_t  cert_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t  cert_enc[TLS13_CERT_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t cert_enc_len;
  uint8_t  cv_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t  cv_enc[TLS13_CV_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t cv_enc_len;
  uint8_t  fin_aad[TLS13_RECORD_AAD_BYTES];
  uint8_t  fin_enc[TLS13_FINISHED_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t fin_enc_len;
  /* KAT-inspection field only (never transmitted outside fin_enc). */
  uint8_t  client_verify_data[TLS13_FINISHED_LEN];
} tls13_client_flight_t;

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires \valid_read(client_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \valid_read(ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid_read(mlkem_d + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid_read(mlkem_z + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid(ch_out + (0 .. TLS13_CH_MSG_LEN - 1));
  requires \separated(c, ch_out + (0 .. TLS13_CH_MSG_LEN - 1));
  requires \separated(c, client_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \separated(c, ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \separated(c, mlkem_d + (0 .. MLKEM_SEED_BYTES - 1));
  requires \separated(c, mlkem_z + (0 .. MLKEM_SEED_BYTES - 1));
  requires \separated(ch_out + (0 .. TLS13_CH_MSG_LEN - 1),
                      client_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \separated(ch_out + (0 .. TLS13_CH_MSG_LEN - 1),
                      ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \separated(ch_out + (0 .. TLS13_CH_MSG_LEN - 1),
                      mlkem_d + (0 .. MLKEM_SEED_BYTES - 1));
  requires \separated(ch_out + (0 .. TLS13_CH_MSG_LEN - 1),
                      mlkem_z + (0 .. MLKEM_SEED_BYTES - 1));
  terminates \true;
  exits \false;
  assigns *c, ch_out[0 .. TLS13_CH_MSG_LEN - 1];
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_STATE ||
          \result == TLS13_ERR_CRYPTO;
  ensures (\old(c->role) != TLS13_ROLE_CLIENT || \old(c->state) != TLS13_ST_INIT) ==>
    (\result == TLS13_ERR_STATE && c->state == \old(c->state));
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_CLIENT &&
     c->state == TLS13_ST_C_WAIT_SH &&
     c->ephem_active == 1U &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
     Bytes48ValidScalar{Pre}(ec_sk) &&
     ch_out[0] == TLS13_HS_CLIENT_HELLO);
  ensures \result == TLS13_OK ==>
    Tls13ClientHelloValid{Here}(ch_out, TLS13_CH_MSG_LEN);
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
int tls13_client_start(tls13_conn_t *c,
                       const uint8_t client_random[TLS13_RANDOM_LEN],
                       const uint8_t ec_sk[P384_SCALAR_BYTES],
                       const uint8_t mlkem_d[MLKEM_SEED_BYTES],
                       const uint8_t mlkem_z[MLKEM_SEED_BYTES],
                       uint8_t ch_out[TLS13_CH_MSG_LEN]);

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires sh_len == TLS13_SH_MSG_LEN ==>
    \valid_read(sh_msg + (0 .. TLS13_SH_MSG_LEN - 1));
  requires sh_len == TLS13_SH_MSG_LEN ==>
    \separated(c, sh_msg + (0 .. TLS13_SH_MSG_LEN - 1));
  terminates \true;
  exits \false;
  assigns *c;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_STATE ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_UNSUPPORTED_VERSION ||
          \result == TLS13_ERR_UNSUPPORTED_CIPHER ||
          \result == TLS13_ERR_UNSUPPORTED_GROUP ||
          \result == TLS13_ERR_HRR_REJECTED ||
          \result == TLS13_ERR_DOWNGRADE ||
          \result == TLS13_ERR_CRYPTO;
  ensures (\old(c->role) != TLS13_ROLE_CLIENT || \old(c->state) != TLS13_ST_C_WAIT_SH) ==>
    (\result == TLS13_ERR_STATE && c->state == \old(c->state));
  ensures (\old(c->role) == TLS13_ROLE_CLIENT && \old(c->state) == TLS13_ST_C_WAIT_SH) ==>
    Tls13EphemScrubbed{Here}(c);
  ensures \result == TLS13_OK ==>
    (c->role == TLS13_ROLE_CLIENT &&
     c->state == TLS13_ST_C_WAIT_EE &&
     c->hs_keys_active == 1U &&
     c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
     Tls13ServerHelloValid{Pre}(sh_msg, sh_len) &&
     Tls13ServerRandomValid{Pre}(sh_msg + 6) &&
     Tls13EphemScrubbed{Here}(c));
  ensures \result == TLS13_ERR_UNSUPPORTED_VERSION ==>
    c->last_alert == TLS13_ALERT_PROTOCOL_VERSION;
  ensures (\result != TLS13_OK && \result != TLS13_ERR_STATE &&
           \result != TLS13_ERR_UNSUPPORTED_VERSION) ==>
    c->last_alert == TLS13_ALERT_ILLEGAL_PARAMETER;
  ensures (\result != TLS13_OK && \result != TLS13_ERR_STATE) ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
int tls13_client_recv_server_hello(tls13_conn_t *c,
                                   const uint8_t *sh_msg,
                                   uint32_t sh_len);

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
  ensures (\old(c->role) != TLS13_ROLE_CLIENT ||
           \old(c->hs_keys_active) == 0U ||
           (\old(c->state) != TLS13_ST_C_WAIT_EE &&
            \old(c->state) != TLS13_ST_C_WAIT_CR_OR_CERT &&
            \old(c->state) != TLS13_ST_C_WAIT_CERT &&
            \old(c->state) != TLS13_ST_C_WAIT_CV &&
            \old(c->state) != TLS13_ST_C_WAIT_FIN)) ==>
    (\result == TLS13_ERR_STATE && c->state == \old(c->state));
  ensures (\old(c->role) == TLS13_ROLE_CLIENT &&
           \old(c->hs_keys_active) != 0U &&
           (\old(c->state) == TLS13_ST_C_WAIT_EE ||
            \old(c->state) == TLS13_ST_C_WAIT_CR_OR_CERT ||
            \old(c->state) == TLS13_ST_C_WAIT_CERT ||
            \old(c->state) == TLS13_ST_C_WAIT_CV ||
            \old(c->state) == TLS13_ST_C_WAIT_FIN) &&
           enc_len < GCM_TAG_BYTES + 1U) ==>
    (\result == TLS13_ERR_BAD_RECORD_MAC &&
     c->last_alert == TLS13_ALERT_BAD_RECORD_MAC);
  ensures (\old(c->role) == TLS13_ROLE_CLIENT &&
           \old(c->hs_keys_active) != 0U &&
           (\old(c->state) == TLS13_ST_C_WAIT_EE ||
            \old(c->state) == TLS13_ST_C_WAIT_CR_OR_CERT ||
            \old(c->state) == TLS13_ST_C_WAIT_CERT ||
            \old(c->state) == TLS13_ST_C_WAIT_CV ||
            \old(c->state) == TLS13_ST_C_WAIT_FIN) &&
           enc_len > TLS13_MAX_HS_RECORD_LEN) ==>
    (\result == TLS13_ERR_DECODE &&
     c->last_alert == TLS13_ALERT_RECORD_OVERFLOW);
  ensures (\old(c->role) == TLS13_ROLE_CLIENT &&
           \old(c->hs_keys_active) != 0U &&
           \old(c->state) == TLS13_ST_C_WAIT_EE) ==>
    ((\result == TLS13_OK &&
      c->state == TLS13_ST_C_WAIT_CR_OR_CERT &&
      c->peer_pk_pinned == \old(c->peer_pk_pinned)) ||
     (\result != TLS13_OK && c->state == TLS13_ST_ERROR));
  ensures (\old(c->role) == TLS13_ROLE_CLIENT &&
           \old(c->hs_keys_active) != 0U &&
           \old(c->state) == TLS13_ST_C_WAIT_CR_OR_CERT) ==>
    ((\result == TLS13_OK &&
      c->peer_pk_pinned == \old(c->peer_pk_pinned) &&
      ((c->state == TLS13_ST_C_WAIT_CERT && c->cert_requested == 1U) ||
       (c->state == TLS13_ST_C_WAIT_CV &&
        c->peer_cert_received == 1U &&
        c->peer_pk_pinned == 1U &&
        c->cert_requested == \old(c->cert_requested) &&
        (\forall integer i; 0 <= i < MLDSA_PK_BYTES ==>
          c->peer_pk[i] == \old(c->expected_peer_pk[i]))))) ||
     (\result != TLS13_OK && c->state == TLS13_ST_ERROR));
  ensures (\old(c->role) == TLS13_ROLE_CLIENT &&
           \old(c->hs_keys_active) != 0U &&
           \old(c->state) == TLS13_ST_C_WAIT_CERT) ==>
    ((\result == TLS13_OK &&
      c->state == TLS13_ST_C_WAIT_CV &&
      c->peer_cert_received == 1U &&
      c->peer_pk_pinned == 1U &&
      c->cert_requested == \old(c->cert_requested) &&
      (\forall integer i; 0 <= i < MLDSA_PK_BYTES ==>
        c->peer_pk[i] == \old(c->expected_peer_pk[i]))) ||
     (\result != TLS13_OK && c->state == TLS13_ST_ERROR));
  ensures (\old(c->role) == TLS13_ROLE_CLIENT &&
           \old(c->hs_keys_active) != 0U &&
           \old(c->state) == TLS13_ST_C_WAIT_CV) ==>
    ((\result == TLS13_OK &&
      c->state == TLS13_ST_C_WAIT_FIN &&
      c->peer_cv_verified == 1U &&
      c->peer_cert_received == \old(c->peer_cert_received) &&
      c->cert_requested == \old(c->cert_requested)) ||
     (\result != TLS13_OK &&
      c->state == TLS13_ST_ERROR &&
      c->peer_cv_verified == \old(c->peer_cv_verified)));
  ensures (\old(c->role) == TLS13_ROLE_CLIENT &&
           \old(c->hs_keys_active) != 0U &&
           \old(c->state) == TLS13_ST_C_WAIT_FIN) ==>
    ((\result == TLS13_OK &&
      c->state == TLS13_ST_C_READY_FINISH &&
      c->peer_fin_verified == 1U &&
      c->app_keys_active == 1U &&
      c->peer_cert_received == \old(c->peer_cert_received) &&
      c->peer_cv_verified == \old(c->peer_cv_verified) &&
      c->cert_requested == \old(c->cert_requested)) ||
     (\result != TLS13_OK && c->state == TLS13_ST_ERROR));
  ensures (\result != TLS13_OK && \result != TLS13_ERR_STATE) ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
int tls13_client_recv_handshake_record(tls13_conn_t *c,
                                       const uint8_t aad[TLS13_RECORD_AAD_BYTES],
                                       const uint8_t *enc,
                                       uint32_t enc_len);

/*@
  requires \valid(c);
  requires Tls13ConnValid{Pre}(c);
  requires client_pk == \null || \valid_read(client_pk + (0 .. MLDSA_PK_BYTES - 1));
  requires client_sk == \null || \valid_read(client_sk + (0 .. MLDSA_SK_BYTES - 1));
  requires client_sig_rnd == \null ||
    \valid_read(client_sig_rnd + (0 .. MLDSA_RNDBYTES - 1));
  requires \valid(flight_out);
  requires \separated(c, flight_out);
  requires client_pk != \null ==>
    \separated(c, flight_out, client_pk + (0 .. MLDSA_PK_BYTES - 1));
  requires client_sk != \null ==>
    \separated(c, flight_out, client_sk + (0 .. MLDSA_SK_BYTES - 1));
  requires client_sig_rnd != \null ==>
    \separated(c, flight_out, client_sig_rnd + (0 .. MLDSA_RNDBYTES - 1));
  terminates \true;
  exits \false;
  assigns *c, *flight_out;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_STATE ||
          \result == TLS13_ERR_INVALID_ARG ||
          \result == TLS13_ERR_CRYPTO;
  ensures (\old(c->role) != TLS13_ROLE_CLIENT ||
           \old(c->state) != TLS13_ST_C_READY_FINISH ||
           \old(c->hs_keys_active) == 0U ||
           \old(c->app_keys_active) == 0U ||
           \old(c->ephem_active) != 0U ||
           \old(c->peer_cert_received) == 0U ||
           \old(c->peer_cv_verified) == 0U ||
           \old(c->peer_fin_verified) == 0U) ==>
    (\result == TLS13_ERR_STATE && c->state == \old(c->state));
  ensures \result == TLS13_OK ==>
    (c->state == TLS13_ST_CONNECTED &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13BytesZero{Here}(&c->master_secret[0], TLS13_SHA384_HASH_LEN) &&
     Tls13BytesZero{Here}(&c->sf_transcript_hash[0], TLS13_SHA384_HASH_LEN) &&
     c->app_keys_active == 1U &&
     c->pending_key_update_tx == 0U &&
     flight_out->has_client_auth == \old(c->cert_requested) &&
     flight_out->fin_enc_len == TLS13_FINISHED_MSG_LEN + 1U + GCM_TAG_BYTES);
  ensures \result == TLS13_ERR_INVALID_ARG ==>
    (c->state == \old(c->state) &&
     \old(c->cert_requested) != 0U &&
     (client_pk == \null || client_sk == \null || client_sig_rnd == \null));
  ensures \result == TLS13_ERR_CRYPTO ==>
    (c->state == TLS13_ST_ERROR &&
     Tls13EphemScrubbed{Here}(c) &&
     Tls13HsKeysScrubbed{Here}(c) &&
     Tls13AppKeysScrubbed{Here}(c));
  ensures Tls13ConnValid{Here}(c);
*/
int tls13_client_finish(tls13_conn_t *c,
                        const uint8_t *client_pk,
                        const uint8_t *client_sk,
                        const uint8_t *client_sig_rnd,
                        tls13_client_flight_t *flight_out);

#endif /* TLS13_CLIENT_SPEC_H */
