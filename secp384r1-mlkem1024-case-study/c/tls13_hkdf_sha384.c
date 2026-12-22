/*
 * tls13_hkdf_sha384.c -- Pure ISO C99 implementation of Layer 3:
 * RFC 8446 Section 7.1 / 7.3 TLS 1.3 HKDF-SHA-384 key schedule
 * (TLS_AES_256_GCM_SHA384, 0x1302) wired directly to RFC 10024
 * SecP384r1MLKEM1024 hybrid key agreement.
 *
 * Verified against closed, zero-axiom ACSL specification in
 * tls13_hkdf_sha384_spec.h.
 */
#include "tls13_hkdf_sha384_spec.h"

/*@
  requires \valid(out);
  terminates \true;
  exits \false;
  assigns *out;
*/
static void tls13_zero_handshake_keys(tls13_handshake_keys_t *out) {
  secure_zero(out->early_secret, TLS13_SHA384_HASH_LEN);
  secure_zero(out->derived_early, TLS13_SHA384_HASH_LEN);
  secure_zero(out->handshake_secret, TLS13_SHA384_HASH_LEN);
  secure_zero(out->client_hs_traffic_secret, TLS13_SHA384_HASH_LEN);
  secure_zero(out->server_hs_traffic_secret, TLS13_SHA384_HASH_LEN);
  secure_zero(out->client_hs_keys.key, TLS13_AES256_GCM_KEY_LEN);
  secure_zero(out->client_hs_keys.iv, TLS13_AES256_GCM_IV_LEN);
  secure_zero(out->server_hs_keys.key, TLS13_AES256_GCM_KEY_LEN);
  secure_zero(out->server_hs_keys.iv, TLS13_AES256_GCM_IV_LEN);
}

uint8_t tls13_empty_sha384_const(uint32_t idx) {
  const uint8_t empty_hash[TLS13_SHA384_HASH_LEN] = TLS13_SHA384_EMPTY_HASH_INIT;
  return empty_hash[idx];
}

int tls13_build_hkdf_label(uint16_t length,
                           const uint8_t *label,
                           uint32_t label_len,
                           const uint8_t *ctx,
                           uint32_t ctx_len,
                           uint8_t out[520],
                           uint32_t *out_len) {
  uint32_t i;

  if (label_len > TLS13_MAX_LABEL_LEN || ctx_len > TLS13_MAX_CONTEXT_LEN) {
    *out_len = 0U;
    return -1;
  }

  /* uint16 length (big-endian) */
  out[0] = (uint8_t)(length >> 8U);
  out[1] = (uint8_t)(length & 0xFFU);

  /* opaque label<7..255> = "tls13 " || label */
  out[2] = (uint8_t)(TLS13_LABEL_PREFIX_LEN + label_len);
  out[3] = 0x74U; /* 't' */
  out[4] = 0x6CU; /* 'l' */
  out[5] = 0x73U; /* 's' */
  out[6] = 0x31U; /* '1' */
  out[7] = 0x33U; /* '3' */
  out[8] = 0x20U; /* ' ' */

  /*@
    loop invariant 0 <= i <= label_len;
    loop invariant out[0] == (uint8_t)(length >> 8);
    loop invariant out[1] == (uint8_t)(length & 0xFFU);
    loop invariant out[2] == (uint8_t)(6 + label_len);
    loop invariant \forall integer k; 0 <= k < 6 ==> out[3 + k] == Tls13LabelPrefixByte(k);
    loop invariant \forall integer k; 0 <= k < i ==> out[9 + k] == label[k];
    loop assigns i, out[9 .. 9 + label_len - 1];
    loop variant label_len - i;
  */
  for (i = 0U; i < label_len; i++) {
    out[9U + i] = label[i];
  }

  /* opaque context<0..255> */
  out[9U + label_len] = (uint8_t)ctx_len;

  /*@
    loop invariant 0 <= i <= ctx_len;
    loop invariant out[0] == (uint8_t)(length >> 8);
    loop invariant out[1] == (uint8_t)(length & 0xFFU);
    loop invariant out[2] == (uint8_t)(6 + label_len);
    loop invariant \forall integer k; 0 <= k < 6 ==> out[3 + k] == Tls13LabelPrefixByte(k);
    loop invariant \forall integer k; 0 <= k < label_len ==> out[9 + k] == label[k];
    loop invariant out[9 + label_len] == (uint8_t)ctx_len;
    loop invariant \forall integer k; 0 <= k < i ==> out[10 + label_len + k] == ctx[k];
    loop assigns i, out[10 + label_len .. 10 + label_len + ctx_len - 1];
    loop variant ctx_len - i;
  */
  for (i = 0U; i < ctx_len; i++) {
    out[10U + label_len + i] = ctx[i];
  }

  *out_len = 10U + label_len + ctx_len;
  return 0;
}

int tls13_hkdf_expand_label(const uint8_t secret[48],
                            const uint8_t *label,
                            uint32_t label_len,
                            const uint8_t *ctx,
                            uint32_t ctx_len,
                            uint8_t *out,
                            uint32_t out_len) {
  uint8_t hkdf_label[TLS13_HKDF_LABEL_MAX_BYTES] = { 0U };
  uint32_t hkdf_label_len = 0U;
  int rc;

  if (label_len > TLS13_MAX_LABEL_LEN ||
      ctx_len > TLS13_MAX_CONTEXT_LEN ||
      out_len > HKDF_MAX_OKM_LEN) {
    return -1;
  }

  rc = tls13_build_hkdf_label((uint16_t)out_len,
                              label,
                              label_len,
                              ctx,
                              ctx_len,
                              hkdf_label,
                              &hkdf_label_len);
  /*@ assert rc == 0; */

  rc = hkdf_sha384_expand(secret, hkdf_label, hkdf_label_len, out, out_len);
  secure_zero(hkdf_label, TLS13_HKDF_LABEL_MAX_BYTES);
  return rc;
}

int tls13_derive_secret(const uint8_t secret[48],
                        const uint8_t *label,
                        uint32_t label_len,
                        const uint8_t transcript_hash[48],
                        uint8_t out[48]) {
  return tls13_hkdf_expand_label(secret,
                                 label,
                                 label_len,
                                 transcript_hash,
                                 TLS13_SHA384_HASH_LEN,
                                 out,
                                 TLS13_SHA384_HASH_LEN);
}

int tls13_derive_traffic_keys(const uint8_t traffic_secret[48],
                              tls13_traffic_keys_t *out) {
  const uint8_t TLS13_LABEL_KEY[3] = { 0x6BU, 0x65U, 0x79U }; /* "key" */
  const uint8_t TLS13_LABEL_IV[2] = { 0x69U, 0x76U };         /* "iv" */
  uint8_t empty_ctx[1] = { 0U };
  int rc1;
  int rc2;

  rc1 = tls13_hkdf_expand_label(traffic_secret,
                                TLS13_LABEL_KEY,
                                3U,
                                empty_ctx,
                                0U,
                                out->key,
                                TLS13_AES256_GCM_KEY_LEN);
  rc2 = tls13_hkdf_expand_label(traffic_secret,
                                TLS13_LABEL_IV,
                                2U,
                                empty_ctx,
                                0U,
                                out->iv,
                                TLS13_AES256_GCM_IV_LEN);
  /*@ assert rc1 == 0 && rc2 == 0; */
  return rc1 + rc2;
}

int tls13_derive_handshake_keys(const uint8_t *psk,
                                uint32_t psk_len,
                                const uint8_t hybrid_ss[80],
                                const uint8_t ch_sh_hash[48],
                                tls13_handshake_keys_t *out) {
  const uint8_t TLS13_LABEL_DERIVED[7] = {
    0x64U, 0x65U, 0x72U, 0x69U, 0x76U, 0x65U, 0x64U /* "derived" */
  };
  const uint8_t TLS13_LABEL_C_HS_TRAFFIC[12] = {
    0x63U, 0x20U, 0x68U, 0x73U, 0x20U, 0x74U,
    0x72U, 0x61U, 0x66U, 0x66U, 0x69U, 0x63U        /* "c hs traffic" */
  };
  const uint8_t TLS13_LABEL_S_HS_TRAFFIC[12] = {
    0x73U, 0x20U, 0x68U, 0x73U, 0x20U, 0x74U,
    0x72U, 0x61U, 0x66U, 0x66U, 0x69U, 0x63U        /* "s hs traffic" */
  };
  uint8_t zeros48[TLS13_SHA384_HASH_LEN] = { 0U };
  uint8_t empty_hash[TLS13_SHA384_HASH_LEN] = { 0U };
  int rc;

  sha384_hash(zeros48, 0U, empty_hash);

  /* Early Secret = HKDF-Extract(0^48, PSK_or_0^48) */
  if (psk_len == 0U) {
    hkdf_sha384_extract(zeros48,
                        TLS13_SHA384_HASH_LEN,
                        zeros48,
                        TLS13_SHA384_HASH_LEN,
                        out->early_secret);
  } else {
    hkdf_sha384_extract(zeros48,
                        TLS13_SHA384_HASH_LEN,
                        psk,
                        psk_len,
                        out->early_secret);
  }

  /* derived_early = Derive-Secret(Early Secret, "derived", Hash("")) */
  rc = tls13_derive_secret(out->early_secret,
                           TLS13_LABEL_DERIVED,
                           7U,
                           empty_hash,
                           out->derived_early);
  /*@ assert rc == 0; */

  /* Handshake Secret = HKDF-Extract(derived_early, hybrid_ss[80]) */
  hkdf_sha384_extract(out->derived_early,
                      TLS13_SHA384_HASH_LEN,
                      hybrid_ss,
                      HYBRID_SS_BYTES,
                      out->handshake_secret);

  /* Client & Server Handshake Traffic Secrets */
  rc = tls13_derive_secret(out->handshake_secret,
                           TLS13_LABEL_C_HS_TRAFFIC,
                           12U,
                           ch_sh_hash,
                           out->client_hs_traffic_secret);
  /*@ assert rc == 0; */
  rc = tls13_derive_secret(out->handshake_secret,
                           TLS13_LABEL_S_HS_TRAFFIC,
                           12U,
                           ch_sh_hash,
                           out->server_hs_traffic_secret);
  /*@ assert rc == 0; */

  /* AES-256-GCM traffic key (32 B) & IV (12 B) */
  rc = tls13_derive_traffic_keys(out->client_hs_traffic_secret, &out->client_hs_keys);
  /*@ assert rc == 0; */
  rc = tls13_derive_traffic_keys(out->server_hs_traffic_secret, &out->server_hs_keys);
  /*@ assert rc == 0; */

  return rc;
}

int tls13_derive_app_keys(const uint8_t handshake_secret[48],
                          const uint8_t sf_hash[48],
                          tls13_app_keys_t *out) {
  const uint8_t TLS13_LABEL_DERIVED[7] = {
    0x64U, 0x65U, 0x72U, 0x69U, 0x76U, 0x65U, 0x64U /* "derived" */
  };
  const uint8_t TLS13_LABEL_C_AP_TRAFFIC[12] = {
    0x63U, 0x20U, 0x61U, 0x70U, 0x20U, 0x74U,
    0x72U, 0x61U, 0x66U, 0x66U, 0x69U, 0x63U        /* "c ap traffic" */
  };
  const uint8_t TLS13_LABEL_S_AP_TRAFFIC[12] = {
    0x73U, 0x20U, 0x61U, 0x70U, 0x20U, 0x74U,
    0x72U, 0x61U, 0x66U, 0x66U, 0x69U, 0x63U        /* "s ap traffic" */
  };
  uint8_t zeros48[TLS13_SHA384_HASH_LEN] = { 0U };
  uint8_t empty_hash[TLS13_SHA384_HASH_LEN] = { 0U };
  int rc;

  sha384_hash(zeros48, 0U, empty_hash);

  /* derived_hs = Derive-Secret(Handshake Secret, "derived", Hash("")) */
  rc = tls13_derive_secret(handshake_secret,
                           TLS13_LABEL_DERIVED,
                           7U,
                           empty_hash,
                           out->derived_hs);
  /*@ assert rc == 0; */

  /* Master Secret = HKDF-Extract(derived_hs, 0^48) */
  hkdf_sha384_extract(out->derived_hs,
                      TLS13_SHA384_HASH_LEN,
                      zeros48,
                      TLS13_SHA384_HASH_LEN,
                      out->master_secret);

  /* Client & Server Application Traffic Secrets 0 */
  rc = tls13_derive_secret(out->master_secret,
                           TLS13_LABEL_C_AP_TRAFFIC,
                           12U,
                           sf_hash,
                           out->client_app_traffic_secret_0);
  /*@ assert rc == 0; */
  rc = tls13_derive_secret(out->master_secret,
                           TLS13_LABEL_S_AP_TRAFFIC,
                           12U,
                           sf_hash,
                           out->server_app_traffic_secret_0);
  /*@ assert rc == 0; */

  /* AES-256-GCM traffic key (32 B) & IV (12 B) */
  rc = tls13_derive_traffic_keys(out->client_app_traffic_secret_0, &out->client_app_keys);
  /*@ assert rc == 0; */
  rc = tls13_derive_traffic_keys(out->server_app_traffic_secret_0, &out->server_app_keys);
  /*@ assert rc == 0; */

  return rc;
}

int secp384r1_mlkem1024_tls13_server_derive(
    const uint8_t server_ec_sk[48],
    const uint8_t mlkem_m[32],
    const uint8_t client_share[1665],
    const uint8_t *psk,
    uint32_t psk_len,
    const uint8_t ch_sh_hash[48],
    uint8_t server_share[1665],
    tls13_handshake_keys_t *hs_out) {
  uint8_t hybrid_ss[HYBRID_SS_BYTES] = { 0U };
  int rc;

  if (secp384r1_mlkem1024_server_encaps(server_ec_sk,
                                        mlkem_m,
                                        client_share,
                                        server_share,
                                        hybrid_ss) != 0) {
    secure_zero(hybrid_ss, HYBRID_SS_BYTES);
    tls13_zero_handshake_keys(hs_out);
    return -1;
  }

  rc = tls13_derive_handshake_keys(psk, psk_len, hybrid_ss, ch_sh_hash, hs_out);
  secure_zero(hybrid_ss, HYBRID_SS_BYTES);
  return rc;
}

int secp384r1_mlkem1024_tls13_client_derive(
    const uint8_t client_ec_sk[48],
    const uint8_t mlkem_dk[3168],
    const uint8_t server_share[1665],
    const uint8_t *psk,
    uint32_t psk_len,
    const uint8_t ch_sh_hash[48],
    tls13_handshake_keys_t *hs_out) {
  uint8_t hybrid_ss[HYBRID_SS_BYTES] = { 0U };
  int rc;

  if (secp384r1_mlkem1024_client_decaps(client_ec_sk,
                                        mlkem_dk,
                                        server_share,
                                        hybrid_ss) != 0) {
    secure_zero(hybrid_ss, HYBRID_SS_BYTES);
    tls13_zero_handshake_keys(hs_out);
    return -1;
  }

  rc = tls13_derive_handshake_keys(psk, psk_len, hybrid_ss, ch_sh_hash, hs_out);
  secure_zero(hybrid_ss, HYBRID_SS_BYTES);
  return rc;
}
