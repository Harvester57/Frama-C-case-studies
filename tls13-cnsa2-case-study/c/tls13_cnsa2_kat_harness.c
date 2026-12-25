/*
 * tls13_cnsa2_kat_harness.c -- Production multi-TU ISO C99 KAT &
 * cross-architecture parity harness for Case Study #11: Full TLS 1.3
 * CNSA 2.0 1-RTT Handshake + Record + KeyUpdate Protocol State Machine.
 *
 * Links all 6 verified sibling C99 libraries + all 4 Case Study #11 TUs:
 *   - p384-case-study: p384_field.c, p384_scalar.c, p384_curve.c
 *   - sha3-kdf-case-study: sha3_keccak.c, sha384_core.c, hmac_hkdf.c
 *   - mlkem1024-case-study: mlkem1024_ntt.c, mlkem1024_codec.c,
 *                           mlkem1024_pke.c, mlkem1024_kem.c
 *   - secp384r1-mlkem1024-case-study: p384_ecdh.c, secp384r1_mlkem1024.c,
 *                                     tls13_hkdf_sha384.c
 *   - aes256-gcm-case-study: aes256_block.c, ghash_gf128.c,
 *                            aes256_gcm.c, tls13_record_aead.c
 *   - mldsa87-case-study: mldsa87_ntt.c, mldsa87_codec.c,
 *                         mldsa87_keygen.c, mldsa87_sign.c
 *   - tls13-cnsa2-case-study: tls13_wire.c, tls13_state.c,
 *                             tls13_client.c, tls13_server.c
 *
 * Exercises all 31 curated vectors from reference/RFC8446_CNSA2_MANIFEST.json
 * across all 6 protocol groups plus explicit secret zeroization, mandatory
 * pinning, KeyUpdate reply obligation, and alert/overflow hardening assertions
 * (catching all 15 anti-theater mutants).
 *
 * Emits:
 *   KAT_SUMMARY_DIGEST=<64 lowercase hex chars>
 *   ALL_KATS_PASSED (31/31)
 * and exits 0 iff every check passes.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "tls13_cnsa2_types.h"
#include "tls13_wire_spec.h"
#include "tls13_state_spec.h"
#include "tls13_client_spec.h"
#include "tls13_server_spec.h"

/* --------------------------------------------------------------------------
 * Minimal self-contained FIPS 180-4 SHA-256 (pure ISO C99)
 * -------------------------------------------------------------------------- */
typedef struct {
  uint32_t h[8];
  uint8_t  buf[64];
  uint32_t buf_len;
  uint64_t total_bits;
} kat_sha256_t;

static const uint32_t SHA256_K[64] = {
  0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U,
  0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
  0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U,
  0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
  0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU,
  0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
  0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U,
  0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
  0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U,
  0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
  0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U,
  0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
  0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U,
  0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
  0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U,
  0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

static uint32_t rotr32(uint32_t x, uint32_t n) {
  return (x >> n) | (x << (32U - n));
}

static void kat_sha256_compress(kat_sha256_t *ctx, const uint8_t blk[64]) {
  uint32_t w[64];
  uint32_t a, b, c, d, e, f, g, h;
  uint32_t i;

  for (i = 0U; i < 16U; i++) {
    w[i] = ((uint32_t)blk[4U * i] << 24U) |
           ((uint32_t)blk[4U * i + 1U] << 16U) |
           ((uint32_t)blk[4U * i + 2U] << 8U) |
           ((uint32_t)blk[4U * i + 3U]);
  }
  for (i = 16U; i < 64U; i++) {
    uint32_t s0 = rotr32(w[i - 15U], 7U) ^ rotr32(w[i - 15U], 18U) ^ (w[i - 15U] >> 3U);
    uint32_t s1 = rotr32(w[i - 2U], 17U) ^ rotr32(w[i - 2U], 19U) ^ (w[i - 2U] >> 10U);
    w[i] = w[i - 16U] + s0 + w[i - 7U] + s1;
  }

  a = ctx->h[0]; b = ctx->h[1]; c = ctx->h[2]; d = ctx->h[3];
  e = ctx->h[4]; f = ctx->h[5]; g = ctx->h[6]; h = ctx->h[7];

  for (i = 0U; i < 64U; i++) {
    uint32_t S1 = rotr32(e, 6U) ^ rotr32(e, 11U) ^ rotr32(e, 25U);
    uint32_t ch = (e & f) ^ ((~e) & g);
    uint32_t t1 = h + S1 + ch + SHA256_K[i] + w[i];
    uint32_t S0 = rotr32(a, 2U) ^ rotr32(a, 13U) ^ rotr32(a, 22U);
    uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
    uint32_t t2 = S0 + maj;
    h = g; g = f; f = e; e = d + t1;
    d = c; c = b; b = a; a = t1 + t2;
  }

  ctx->h[0] += a; ctx->h[1] += b; ctx->h[2] += c; ctx->h[3] += d;
  ctx->h[4] += e; ctx->h[5] += f; ctx->h[6] += g; ctx->h[7] += h;
}

static void kat_sha256_init(kat_sha256_t *ctx) {
  uint32_t i;
  ctx->h[0] = 0x6a09e667U; ctx->h[1] = 0xbb67ae85U;
  ctx->h[2] = 0x3c6ef372U; ctx->h[3] = 0xa54ff53aU;
  ctx->h[4] = 0x510e527fU; ctx->h[5] = 0x9b05688cU;
  ctx->h[6] = 0x1f83d9abU; ctx->h[7] = 0x5be0cd19U;
  for (i = 0U; i < 64U; i++) {
    ctx->buf[i] = 0U;
  }
  ctx->buf_len = 0U;
  ctx->total_bits = 0ULL;
}

static void kat_sha256_update(kat_sha256_t *ctx, const uint8_t *data, size_t len) {
  size_t i;
  for (i = 0U; i < len; i++) {
    ctx->buf[ctx->buf_len] = data[i];
    ctx->buf_len++;
    ctx->total_bits += 8ULL;
    if (ctx->buf_len == 64U) {
      kat_sha256_compress(ctx, ctx->buf);
      ctx->buf_len = 0U;
    }
  }
}

static void kat_sha256_update_i32(kat_sha256_t *ctx, int32_t val) {
  uint32_t u = (uint32_t)val;
  uint8_t b[4];
  b[0] = (uint8_t)((u >> 24U) & 0xFFU);
  b[1] = (uint8_t)((u >> 16U) & 0xFFU);
  b[2] = (uint8_t)((u >> 8U) & 0xFFU);
  b[3] = (uint8_t)(u & 0xFFU);
  kat_sha256_update(ctx, b, 4U);
}

static void kat_sha256_final(kat_sha256_t *ctx, uint8_t out[32]) {
  uint64_t bits = ctx->total_bits;
  uint8_t pad = 0x80U;
  uint8_t zero = 0x00U;
  uint8_t len_be[8];
  uint32_t i;

  kat_sha256_update(ctx, &pad, 1U);
  while (ctx->buf_len != 56U) {
    kat_sha256_update(ctx, &zero, 1U);
  }
  for (i = 0U; i < 8U; i++) {
    len_be[i] = (uint8_t)((bits >> (56U - 8U * i)) & 0xFFULL);
  }
  kat_sha256_update(ctx, len_be, 8U);
  for (i = 0U; i < 8U; i++) {
    out[4U * i]      = (uint8_t)((ctx->h[i] >> 24U) & 0xFFU);
    out[4U * i + 1U] = (uint8_t)((ctx->h[i] >> 16U) & 0xFFU);
    out[4U * i + 2U] = (uint8_t)((ctx->h[i] >> 8U) & 0xFFU);
    out[4U * i + 3U] = (uint8_t)(ctx->h[i] & 0xFFU);
  }
}

static void kat_sha256_oneshot(const uint8_t *data, size_t len, uint8_t out[32]) {
  kat_sha256_t ctx;
  kat_sha256_init(&ctx);
  kat_sha256_update(&ctx, data, len);
  kat_sha256_final(&ctx, out);
}

static void kat_sha256_two(const uint8_t *a, size_t alen,
                           const uint8_t *b, size_t blen,
                           uint8_t out[32]) {
  kat_sha256_t ctx;
  kat_sha256_init(&ctx);
  kat_sha256_update(&ctx, a, alen);
  kat_sha256_update(&ctx, b, blen);
  kat_sha256_final(&ctx, out);
}

/* --------------------------------------------------------------------------
 * Hex & Assertion Helpers
 * -------------------------------------------------------------------------- */
static int hex_nibble(char c) {
  if (c >= '0' && c <= '9') {
    return (int)(c - '0');
  }
  if (c >= 'a' && c <= 'f') {
    return 10 + (int)(c - 'a');
  }
  if (c >= 'A' && c <= 'F') {
    return 10 + (int)(c - 'A');
  }
  return -1;
}

static int hex_decode(const char *hex, uint8_t *out, size_t out_len) {
  size_t i;
  if (strlen(hex) != out_len * 2U) {
    return -1;
  }
  for (i = 0U; i < out_len; i++) {
    int hi = hex_nibble(hex[2U * i]);
    int lo = hex_nibble(hex[2U * i + 1U]);
    if (hi < 0 || lo < 0) {
      return -1;
    }
    out[i] = (uint8_t)((hi << 4) | lo);
  }
  return 0;
}

static int bytes_eq(const uint8_t *a, const uint8_t *b, size_t len) {
  size_t i;
  for (i = 0U; i < len; i++) {
    if (a[i] != b[i]) {
      return 0;
    }
  }
  return 1;
}

static int bytes_eq_hex(const uint8_t *buf, size_t len, const char *hex) {
  size_t i;
  if (strlen(hex) != len * 2U) {
    return 0;
  }
  for (i = 0U; i < len; i++) {
    int hi = hex_nibble(hex[2U * i]);
    int lo = hex_nibble(hex[2U * i + 1U]);
    if (hi < 0 || lo < 0) {
      return 0;
    }
    if (buf[i] != (uint8_t)((hi << 4) | lo)) {
      return 0;
    }
  }
  return 1;
}

static int sha256_eq_hex(const uint8_t *buf, size_t len, const char *hex) {
  uint8_t d[32];
  kat_sha256_oneshot(buf, len, d);
  return bytes_eq_hex(d, 32U, hex);
}

static int sha256_two_eq_hex(const uint8_t *a, size_t alen,
                             const uint8_t *b, size_t blen,
                             const char *hex) {
  uint8_t d[32];
  kat_sha256_two(a, alen, b, blen, d);
  return bytes_eq_hex(d, 32U, hex);
}

static int bytes_all_zero(const uint8_t *buf, size_t len) {
  size_t i;
  for (i = 0U; i < len; i++) {
    if (buf[i] != 0U) {
      return 0;
    }
  }
  return 1;
}

static int check_ephem_zeroized(const tls13_conn_t *c) {
  return (c->ephem_active == 0U &&
          bytes_all_zero(c->ephem_ec_sk, P384_SCALAR_BYTES) &&
          bytes_all_zero(c->ephem_mlkem_dk, MLKEM_DK_BYTES));
}

static int check_hs_zeroized(const tls13_conn_t *c) {
  return (c->hs_keys_active == 0U &&
          bytes_all_zero(c->handshake_secret, TLS13_SHA384_HASH_LEN) &&
          bytes_all_zero(c->client_hs_traffic_secret, TLS13_SHA384_HASH_LEN) &&
          bytes_all_zero(c->server_hs_traffic_secret, TLS13_SHA384_HASH_LEN) &&
          bytes_all_zero(c->hs_tx_aead.key, AES256_KEY_BYTES) &&
          bytes_all_zero(c->hs_tx_aead.iv, GCM_IV96_BYTES) &&
          c->hs_tx_aead.seq == 0ULL &&
          bytes_all_zero(c->hs_rx_aead.key, AES256_KEY_BYTES) &&
          bytes_all_zero(c->hs_rx_aead.iv, GCM_IV96_BYTES) &&
          c->hs_rx_aead.seq == 0ULL);
}

static int check_app_zeroized(const tls13_conn_t *c) {
  return (c->app_keys_active == 0U &&
          c->pending_key_update_tx == 0U &&
          bytes_all_zero(c->master_secret, TLS13_SHA384_HASH_LEN) &&
          bytes_all_zero(c->sf_transcript_hash, TLS13_SHA384_HASH_LEN) &&
          bytes_all_zero(c->client_app_traffic_secret, TLS13_SHA384_HASH_LEN) &&
          bytes_all_zero(c->server_app_traffic_secret, TLS13_SHA384_HASH_LEN) &&
          bytes_all_zero(c->app_tx_aead.key, AES256_KEY_BYTES) &&
          bytes_all_zero(c->app_tx_aead.iv, GCM_IV96_BYTES) &&
          c->app_tx_aead.seq == 0ULL &&
          bytes_all_zero(c->app_rx_aead.key, AES256_KEY_BYTES) &&
          bytes_all_zero(c->app_rx_aead.iv, GCM_IV96_BYTES) &&
          c->app_rx_aead.seq == 0ULL);
}

static int check_all_secrets_zeroized(const tls13_conn_t *c) {
  return (check_ephem_zeroized(c) &&
          check_hs_zeroized(c) &&
          check_app_zeroized(c));
}

#define FAIL_MSG(tag) do { \
  fprintf(stderr, "KAT FAILURE: %s\n", (tag)); \
  return 1; \
} while (0)

/* --------------------------------------------------------------------------
 * Static Storage for Deterministic Handshake Fixtures & Scratch Buffers
 * -------------------------------------------------------------------------- */
static const char *HEX_CLI_RAND =
  "0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20";
static const char *HEX_SRV_RAND =
  "a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0";
static const char *HEX_CLI_EC_SK =
  "958baeccb7bb953aa92fce3a136a7b8a68001c4ed00cf7da6fcf83c0f552636d0063e7c8a511cc45534f1a7f0f7dd959";
static const char *HEX_SRV_EC_SK =
  "0a77bac0231565a2ca9362a9e0dab6a2f0faa8c2873801de579f5d3dcf4326bb52e95001c4727ac07cb03816fb4ae3b8";
static const char *HEX_MLKEM_D =
  "7c8871d318c2c067887104c7e51c86d10f91ce1ebbfdc1c05584468e878d1114";
static const char *HEX_MLKEM_Z =
  "ef0634e59c78932b723a17fd4053a08b61ceaa9abef3b2b16e0d4babee33a2a0";
static const char *HEX_MLKEM_M =
  "0772afc48a26f9f9509eb2a0116e272c9c1d32225e10666c259d0fe3e3b189d4";
static const char *HEX_SRV_MLDSA_XI =
  "8998d24ac3c5bc14f7a882db264ad148bda19ca0245b5ff3619c23886eaae8e8";
static const char *HEX_CLI_MLDSA_XI =
  "d698fa936dab984ba0edf571fb8bb036d6a2752e0f933b2d88e0ef547db30e8d";
static const char *HEX_WRONG_CLI_XI =
  "0b9be8ee4b9d8d41abef5f6ca7382b9929b7c528130590d24770d3dfa85d11b7";
static const char *HEX_SRV_SIG_RND =
  "0000000000000000000000000000000000000000000000000000000000000000";
static const char *HEX_CLI_SIG_RND =
  "1111111111111111111111111111111111111111111111111111111111111111";

static uint8_t g_srv_pk[MLDSA_PK_BYTES];
static uint8_t g_srv_sk[MLDSA_SK_BYTES];
static uint8_t g_cli_pk[MLDSA_PK_BYTES];
static uint8_t g_cli_sk[MLDSA_SK_BYTES];
static uint8_t g_wrong_cli_pk[MLDSA_PK_BYTES];
static uint8_t g_wrong_cli_sk[MLDSA_SK_BYTES];

static tls13_conn_t g_sa_client;
static tls13_conn_t g_sa_server;
static tls13_conn_t g_client;
static tls13_conn_t g_server;
static tls13_conn_t g_tmp_conn;
static tls13_server_flight_t g_s_flight;
static tls13_client_flight_t g_c_flight;

static uint8_t g_ch_msg[TLS13_CH_MSG_LEN];
static uint8_t g_sh_msg[TLS13_SH_MSG_LEN];
static uint8_t g_cert_msg[TLS13_CERT_MSG_LEN];
static uint8_t g_cv_msg[TLS13_CV_MSG_LEN];
static uint8_t g_sig[MLDSA_SIG_BYTES];
static uint8_t g_sig2[MLDSA_SIG_BYTES];
static uint8_t g_pk_dec[MLDSA_PK_BYTES];
static uint8_t g_client_share[HYBRID_CLIENT_SHARE_BYTES];
static uint8_t g_server_share[HYBRID_SERVER_SHARE_BYTES];
static uint8_t g_mlkem_dk[MLKEM_DK_BYTES];
static uint8_t g_app_enc[TLS13_MAX_APP_PAYLOAD_LEN + 1U + GCM_TAG_BYTES];
static uint8_t g_app_pt[TLS13_MAX_APP_PAYLOAD_LEN];

static kat_sha256_t g_summary;
static uint32_t g_passed = 0U;

static void record_pass(const char *vid) {
  kat_sha256_update(&g_summary, (const uint8_t *)vid, strlen(vid));
  g_passed++;
}

/* Shared helper to run a full deterministic 1-RTT handshake */
static int run_full_handshake(tls13_conn_t *cli,
                              tls13_conn_t *srv,
                              uint8_t require_client_auth,
                              uint8_t pin_keys,
                              tls13_server_flight_t *sf_out,
                              tls13_client_flight_t *cf_out,
                              uint8_t ch_out[TLS13_CH_MSG_LEN],
                              uint8_t master_secret_out[TLS13_SHA384_HASH_LEN],
                              uint8_t sf_hash_out[TLS13_SHA384_HASH_LEN]) {
  uint8_t cli_rand[32], srv_rand[32];
  uint8_t cli_ec[48], srv_ec[48];
  uint8_t d[32], z[32], m[32];
  uint8_t srv_rnd[32], cli_rnd[32];
  int rc;

  if (hex_decode(HEX_CLI_RAND, cli_rand, 32U) != 0 ||
      hex_decode(HEX_SRV_RAND, srv_rand, 32U) != 0 ||
      hex_decode(HEX_CLI_EC_SK, cli_ec, 48U) != 0 ||
      hex_decode(HEX_SRV_EC_SK, srv_ec, 48U) != 0 ||
      hex_decode(HEX_MLKEM_D, d, 32U) != 0 ||
      hex_decode(HEX_MLKEM_Z, z, 32U) != 0 ||
      hex_decode(HEX_MLKEM_M, m, 32U) != 0 ||
      hex_decode(HEX_SRV_SIG_RND, srv_rnd, 32U) != 0 ||
      hex_decode(HEX_CLI_SIG_RND, cli_rnd, 32U) != 0) {
    return -1;
  }

  if (tls13_conn_init(cli, TLS13_ROLE_CLIENT, 0U) != TLS13_OK) {
    return -2;
  }
  if (tls13_conn_init(srv, TLS13_ROLE_SERVER, require_client_auth) != TLS13_OK) {
    return -3;
  }
  if (pin_keys != 0U) {
    if (tls13_conn_pin_peer_pk(cli, g_srv_pk) != TLS13_OK) {
      return -4;
    }
    if (require_client_auth != 0U) {
      if (tls13_conn_pin_peer_pk(srv, g_cli_pk) != TLS13_OK) {
        return -5;
      }
    }
  }

  rc = tls13_client_start(cli, cli_rand, cli_ec, d, z, ch_out);
  if (rc != TLS13_OK || cli->state != TLS13_ST_C_WAIT_SH || cli->ephem_active != 1U) {
    return -6;
  }

  rc = tls13_server_recv_client_hello(srv, ch_out, TLS13_CH_MSG_LEN,
                                      srv_rand, srv_ec, m,
                                      g_srv_pk, g_srv_sk, srv_rnd, sf_out);
  if (rc != TLS13_OK) {
    return -7;
  }

  rc = tls13_client_recv_server_hello(cli, sf_out->sh_msg, TLS13_SH_MSG_LEN);
  if (rc != TLS13_OK || !check_ephem_zeroized(cli)) {
    return -8;
  }

  if (tls13_client_recv_handshake_record(cli, sf_out->ee_aad, sf_out->ee_enc,
                                         sf_out->ee_enc_len) != TLS13_OK) {
    return -9;
  }
  if (require_client_auth != 0U) {
    if (tls13_client_recv_handshake_record(cli, sf_out->cr_aad, sf_out->cr_enc,
                                           sf_out->cr_enc_len) != TLS13_OK) {
      return -10;
    }
  }
  if (tls13_client_recv_handshake_record(cli, sf_out->cert_aad, sf_out->cert_enc,
                                         sf_out->cert_enc_len) != TLS13_OK) {
    return -11;
  }
  if (tls13_client_recv_handshake_record(cli, sf_out->cv_aad, sf_out->cv_enc,
                                         sf_out->cv_enc_len) != TLS13_OK) {
    return -12;
  }
  if (tls13_client_recv_handshake_record(cli, sf_out->sf_aad, sf_out->sf_enc,
                                         sf_out->sf_enc_len) != TLS13_OK) {
    return -13;
  }

  /* Capture pre-CONNECTED master_secret and sf_transcript_hash before scrubbing */
  if (!bytes_eq(cli->master_secret, srv->master_secret, TLS13_SHA384_HASH_LEN) ||
      !bytes_eq(cli->sf_transcript_hash, srv->sf_transcript_hash, TLS13_SHA384_HASH_LEN)) {
    return -19;
  }
  if (master_secret_out != NULL) {
    memcpy(master_secret_out, cli->master_secret, TLS13_SHA384_HASH_LEN);
  }
  if (sf_hash_out != NULL) {
    memcpy(sf_hash_out, cli->sf_transcript_hash, TLS13_SHA384_HASH_LEN);
  }

  if (require_client_auth != 0U) {
    rc = tls13_client_finish(cli, g_cli_pk, g_cli_sk, cli_rnd, cf_out);
  } else {
    rc = tls13_client_finish(cli, NULL, NULL, NULL, cf_out);
  }
  if (rc != TLS13_OK || cli->state != TLS13_ST_CONNECTED ||
      !check_ephem_zeroized(cli) || !check_hs_zeroized(cli) ||
      !bytes_all_zero(cli->master_secret, TLS13_SHA384_HASH_LEN) ||
      !bytes_all_zero(cli->sf_transcript_hash, TLS13_SHA384_HASH_LEN) ||
      cli->pending_key_update_tx != 0U) {
    return -14;
  }

  if (require_client_auth != 0U) {
    if (tls13_server_recv_client_record(srv, cf_out->cert_aad, cf_out->cert_enc,
                                        cf_out->cert_enc_len) != TLS13_OK) {
      return -15;
    }
    if (tls13_server_recv_client_record(srv, cf_out->cv_aad, cf_out->cv_enc,
                                        cf_out->cv_enc_len) != TLS13_OK) {
      return -16;
    }
  }
  if (tls13_server_recv_client_record(srv, cf_out->fin_aad, cf_out->fin_enc,
                                      cf_out->fin_enc_len) != TLS13_OK) {
    return -17;
  }
  if (srv->state != TLS13_ST_CONNECTED || !check_hs_zeroized(srv) ||
      !bytes_all_zero(srv->master_secret, TLS13_SHA384_HASH_LEN) ||
      !bytes_all_zero(srv->sf_transcript_hash, TLS13_SHA384_HASH_LEN) ||
      srv->pending_key_update_tx != 0U) {
    return -18;
  }
  return 0;
}

/* ==========================================================================
 * Group 1: wire_codecs (6 vectors)
 * ========================================================================== */
static int test_group1_wire_codecs(void) {
  uint8_t cli_rand[32], srv_rand[32], cli_ec[48], srv_ec[48];
  uint8_t d[32], z[32], m[32], ss[80];
  uint8_t dec_rand[32], dec_share[HYBRID_CLIENT_SHARE_BYTES];
  uint8_t ee[TLS13_EE_MSG_LEN], cr[TLS13_CR_MSG_LEN];
  uint8_t fin_vd[48], fin_dec[48], fin_msg[TLS13_FINISHED_MSG_LEN];
  uint8_t ku0[TLS13_KEY_UPDATE_MSG_LEN], ku1[TLS13_KEY_UPDATE_MSG_LEN];
  uint8_t alert_cn[TLS13_ALERT_LEN];
  uint8_t ku_req = 0U, al_lvl = 0U, al_desc = 0U;
  uint8_t th[48], sig_rnd[32], cv_srv[146], cv_cli[146];

  if (hex_decode(HEX_CLI_RAND, cli_rand, 32U) != 0 ||
      hex_decode(HEX_SRV_RAND, srv_rand, 32U) != 0 ||
      hex_decode(HEX_CLI_EC_SK, cli_ec, 48U) != 0 ||
      hex_decode(HEX_SRV_EC_SK, srv_ec, 48U) != 0 ||
      hex_decode(HEX_MLKEM_D, d, 32U) != 0 ||
      hex_decode(HEX_MLKEM_Z, z, 32U) != 0 ||
      hex_decode(HEX_MLKEM_M, m, 32U) != 0) {
    FAIL_MSG("g1_hex_decode");
  }

  /* wc_01_client_hello_codec */
  if (secp384r1_mlkem1024_client_keygen(cli_ec, d, z, g_client_share, g_mlkem_dk) != 0) {
    FAIL_MSG("wc_01_keygen");
  }
  tls13_encode_client_hello(cli_rand, g_client_share, g_ch_msg);
  if (!bytes_eq_hex(g_ch_msg, 80U,
        "010006cd03030102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f200000021302010006a2002b0003020304000a0004000211ed000d00040002090600330687068511ed0681")) {
    FAIL_MSG("wc_01_prefix");
  }
  if (!sha256_eq_hex(g_ch_msg, TLS13_CH_MSG_LEN,
        "f3b7c7b7b50c51d33d6227d97ff3f1ec7351101d4e245995a97f92560ed65a7e")) {
    FAIL_MSG("wc_01_sha256");
  }
  if (tls13_decode_client_hello(g_ch_msg, TLS13_CH_MSG_LEN, dec_rand, dec_share) != TLS13_OK ||
      !bytes_eq(dec_rand, cli_rand, 32U) ||
      !bytes_eq(dec_share, g_client_share, HYBRID_CLIENT_SHARE_BYTES)) {
    FAIL_MSG("wc_01_roundtrip");
  }
  kat_sha256_update(&g_summary, g_ch_msg, TLS13_CH_MSG_LEN);
  record_pass("wc_01_client_hello_codec");

  /* wc_02_server_hello_codec */
  if (secp384r1_mlkem1024_server_encaps(srv_ec, m, g_client_share, g_server_share, ss) != 0) {
    FAIL_MSG("wc_02_encaps");
  }
  tls13_encode_server_hello(srv_rand, g_server_share, g_sh_msg);
  if (!bytes_eq_hex(g_sh_msg, 58U,
        "020006b70303a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc000130200068f002b000203040033068511ed0681")) {
    FAIL_MSG("wc_02_prefix");
  }
  if (!sha256_eq_hex(g_sh_msg, TLS13_SH_MSG_LEN,
        "0767959c38798181425f668dcc535c50459c9c36d6c3fb0128b18bfdde30baea")) {
    FAIL_MSG("wc_02_sha256");
  }
  if (tls13_decode_server_hello(g_sh_msg, TLS13_SH_MSG_LEN, dec_rand, dec_share) != TLS13_OK ||
      !bytes_eq(dec_rand, srv_rand, 32U) ||
      !bytes_eq(dec_share, g_server_share, HYBRID_SERVER_SHARE_BYTES)) {
    FAIL_MSG("wc_02_roundtrip");
  }
  kat_sha256_update(&g_summary, g_sh_msg, TLS13_SH_MSG_LEN);
  record_pass("wc_02_server_hello_codec");

  /* wc_03_ee_cr_finished_ku_codecs */
  if (hex_decode("1e36c1a8e613dd23ec3afdcc0d604d8bafbbf8afd859c2c068a312480b6d7e509a9b11a47701289638a5e7f8e6616bfc",
                 fin_vd, 48U) != 0) {
    FAIL_MSG("wc_03_hex");
  }
  tls13_encode_encrypted_extensions(ee);
  tls13_encode_certificate_request(cr);
  tls13_encode_finished(fin_vd, fin_msg);
  if (tls13_encode_key_update(TLS13_KEY_UPDATE_NOT_REQUESTED, ku0) != TLS13_OK ||
      tls13_encode_key_update(TLS13_KEY_UPDATE_REQUESTED, ku1) != TLS13_OK) {
    FAIL_MSG("wc_03_ku_enc");
  }
  tls13_encode_alert(TLS13_ALERT_WARNING, TLS13_ALERT_CLOSE_NOTIFY, alert_cn);
  if (!bytes_eq_hex(ee, 6U, "080000020000") ||
      !bytes_eq_hex(cr, 15U, "0d00000b000008000d000400020906") ||
      !bytes_eq_hex(fin_msg, 52U, "140000301e36c1a8e613dd23ec3afdcc0d604d8bafbbf8afd859c2c068a312480b6d7e509a9b11a47701289638a5e7f8e6616bfc") ||
      !bytes_eq_hex(ku0, 5U, "1800000100") ||
      !bytes_eq_hex(ku1, 5U, "1800000101") ||
      !bytes_eq_hex(alert_cn, 2U, "0100")) {
    FAIL_MSG("wc_03_bytes");
  }
  if (tls13_decode_encrypted_extensions(ee, 6U) != TLS13_OK ||
      tls13_decode_certificate_request(cr, 15U) != TLS13_OK ||
      tls13_decode_finished(fin_msg, 52U, fin_dec) != TLS13_OK ||
      !bytes_eq(fin_dec, fin_vd, 48U) ||
      tls13_decode_key_update(ku0, 5U, &ku_req) != TLS13_OK || ku_req != 0U ||
      tls13_decode_key_update(ku1, 5U, &ku_req) != TLS13_OK || ku_req != 1U ||
      tls13_decode_alert(alert_cn, 2U, &al_lvl, &al_desc) != TLS13_OK ||
      al_lvl != TLS13_ALERT_WARNING || al_desc != TLS13_ALERT_CLOSE_NOTIFY) {
    FAIL_MSG("wc_03_decode");
  }
  kat_sha256_update(&g_summary, ee, 6U);
  kat_sha256_update(&g_summary, cr, 15U);
  kat_sha256_update(&g_summary, fin_msg, 52U);
  record_pass("wc_03_ee_cr_finished_ku_codecs");

  /* wc_04_certificate_rpk_codec */
  if (!sha256_eq_hex(g_srv_pk, MLDSA_PK_BYTES,
        "50fd0cb1bdcec5db75098c5acfd140cd0cf09ebae89b761fab699e549b81f8ef")) {
    FAIL_MSG("wc_04_pk_sha256");
  }
  tls13_encode_certificate(g_srv_pk, g_cert_msg);
  if (!bytes_eq_hex(g_cert_msg, 11U, "0b000a2900000a25000a20") ||
      !sha256_eq_hex(g_cert_msg, TLS13_CERT_MSG_LEN,
        "4a9a63fe307cc8c0f83b09f984aa665b51ff897673b56a77782c3cdaef907b4f")) {
    FAIL_MSG("wc_04_cert_sha256");
  }
  if (tls13_decode_certificate(g_cert_msg, TLS13_CERT_MSG_LEN, g_pk_dec) != TLS13_OK ||
      !bytes_eq(g_pk_dec, g_srv_pk, MLDSA_PK_BYTES)) {
    FAIL_MSG("wc_04_roundtrip");
  }
  kat_sha256_update(&g_summary, g_cert_msg, TLS13_CERT_MSG_LEN);
  record_pass("wc_04_certificate_rpk_codec");

  /* wc_05_certificate_verify_codec */
  if (hex_decode("ab1c7a29030e6086a4c81ff8fd86f1c1149d48d1713ef275f00265a43d5249b4bae32417e8d4f9c5db9b1dd1aefeb8eb",
                 th, 48U) != 0 ||
      hex_decode(HEX_SRV_SIG_RND, sig_rnd, 32U) != 0) {
    FAIL_MSG("wc_05_hex");
  }
  tls13_build_cv_input(1U, th, cv_srv);
  if (mldsa87_sign(g_sig, g_srv_sk, cv_srv, (size_t)TLS13_CV_INPUT_LEN,
                   NULL, (size_t)0U, sig_rnd) != 0) {
    FAIL_MSG("wc_05_sign");
  }
  if (!sha256_eq_hex(g_sig, MLDSA_SIG_BYTES,
        "d85b245c49afca5319000994922b4d59fca0f40aa6fec546b53bab7114f8bc8e")) {
    FAIL_MSG("wc_05_sig_sha256");
  }
  tls13_encode_certificate_verify(g_sig, g_cv_msg);
  if (!bytes_eq_hex(g_cv_msg, 8U, "0f00121709061213") ||
      !sha256_eq_hex(g_cv_msg, TLS13_CV_MSG_LEN,
        "7c8a654c4c6e0fa93d9a0e6e980d0b092230071717cdf1830c0861685b844791")) {
    FAIL_MSG("wc_05_msg_sha256");
  }
  if (tls13_decode_certificate_verify(g_cv_msg, TLS13_CV_MSG_LEN, g_sig2) != TLS13_OK ||
      !bytes_eq(g_sig2, g_sig, MLDSA_SIG_BYTES) ||
      mldsa87_verify(g_srv_pk, cv_srv, (size_t)TLS13_CV_INPUT_LEN,
                     NULL, (size_t)0U, g_sig2) != 0) {
    FAIL_MSG("wc_05_verify");
  }
  kat_sha256_update(&g_summary, g_cv_msg, TLS13_CV_MSG_LEN);
  record_pass("wc_05_certificate_verify_codec");

  /* wc_06_cv_input_server_vs_client (catches mut_cv_context_prefix) */
  tls13_build_cv_input(1U, th, cv_srv);
  tls13_build_cv_input(0U, th, cv_cli);
  if (!bytes_eq_hex(cv_srv, 146U,
        "20202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020544c5320312e332c2073657276657220436572746966696361746556657269667900ab1c7a29030e6086a4c81ff8fd86f1c1149d48d1713ef275f00265a43d5249b4bae32417e8d4f9c5db9b1dd1aefeb8eb") ||
      !bytes_eq_hex(cv_cli, 146U,
        "20202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020544c5320312e332c20636c69656e7420436572746966696361746556657269667900ab1c7a29030e6086a4c81ff8fd86f1c1149d48d1713ef275f00265a43d5249b4bae32417e8d4f9c5db9b1dd1aefeb8eb")) {
    FAIL_MSG("wc_06_cv_input_hex");
  }
  if (bytes_eq(cv_srv, cv_cli, 146U)) {
    FAIL_MSG("wc_06_cv_disjoint");
  }
  kat_sha256_update(&g_summary, cv_srv, 146U);
  kat_sha256_update(&g_summary, cv_cli, 146U);
  record_pass("wc_06_cv_input_server_vs_client");
  return 0;
}

/* ==========================================================================
 * Group 2: downgrade_and_validation (7 vectors)
 * ========================================================================== */
static int test_group2_downgrade_validation(void) {
  uint8_t zero_share[HYBRID_CLIENT_SHARE_BYTES];
  uint8_t valid_rand[32], bad_rand[32], dec_rand[32];
  uint8_t dec_share[HYBRID_CLIENT_SHARE_BYTES];
  uint8_t base_ch[TLS13_CH_MSG_LEN], mut_ch[TLS13_CH_MSG_LEN];
  uint8_t base_sh[TLS13_SH_MSG_LEN], mut_sh[TLS13_SH_MSG_LEN];
  uint8_t cr_mut[TLS13_CR_MSG_LEN];
  uint32_t i;
  int rc, rc2, rc3;

  memset(zero_share, 0, sizeof(zero_share));
  zero_share[0] = 0x04U;
  for (i = 0U; i < 32U; i++) {
    valid_rand[i] = (uint8_t)i;
  }
  tls13_encode_client_hello(valid_rand, zero_share, base_ch);
  tls13_encode_server_hello(valid_rand, zero_share, base_sh);

  /* dv_01_downgrade_tls12 (catches mut_downgrade_skip_tls12) */
  if (hex_decode("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa444f574e47524401",
                 bad_rand, 32U) != 0) {
    FAIL_MSG("dv_01_hex");
  }
  tls13_encode_server_hello(bad_rand, zero_share, mut_sh);
  rc = tls13_decode_server_hello(mut_sh, TLS13_SH_MSG_LEN, dec_rand, dec_share);
  if (rc != TLS13_ERR_DOWNGRADE || tls13_check_server_random(bad_rand) != TLS13_ERR_DOWNGRADE) {
    FAIL_MSG("dv_01_downgrade_tls12");
  }
  kat_sha256_update_i32(&g_summary, rc);
  record_pass("dv_01_downgrade_tls12");

  /* dv_02_downgrade_tls11 */
  if (hex_decode("bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb444f574e47524400",
                 bad_rand, 32U) != 0) {
    FAIL_MSG("dv_02_hex");
  }
  tls13_encode_server_hello(bad_rand, zero_share, mut_sh);
  rc = tls13_decode_server_hello(mut_sh, TLS13_SH_MSG_LEN, dec_rand, dec_share);
  if (rc != TLS13_ERR_DOWNGRADE) {
    FAIL_MSG("dv_02_downgrade_tls11");
  }
  kat_sha256_update_i32(&g_summary, rc);
  record_pass("dv_02_downgrade_tls11");

  /* dv_03_hrr_magic_random */
  if (hex_decode("cf21ad74e59a6111be1d8c021e65b891c2a211167abb8c5e079e09e2c8a8339c",
                 bad_rand, 32U) != 0) {
    FAIL_MSG("dv_03_hex");
  }
  tls13_encode_server_hello(bad_rand, zero_share, mut_sh);
  rc = tls13_decode_server_hello(mut_sh, TLS13_SH_MSG_LEN, dec_rand, dec_share);
  if (rc != TLS13_ERR_HRR_REJECTED) {
    FAIL_MSG("dv_03_hrr_magic_random");
  }
  kat_sha256_update_i32(&g_summary, rc);
  record_pass("dv_03_hrr_magic_random");

  /* dv_04_wrong_cipher_suite (0x1301) */
  memcpy(mut_ch, base_ch, TLS13_CH_MSG_LEN);
  mut_ch[41] = 0x13U; mut_ch[42] = 0x01U;
  memcpy(mut_sh, base_sh, TLS13_SH_MSG_LEN);
  mut_sh[39] = 0x13U; mut_sh[40] = 0x01U;
  rc = tls13_decode_client_hello(mut_ch, TLS13_CH_MSG_LEN, dec_rand, dec_share);
  rc2 = tls13_decode_server_hello(mut_sh, TLS13_SH_MSG_LEN, dec_rand, dec_share);
  if (rc != TLS13_ERR_UNSUPPORTED_CIPHER || rc2 != TLS13_ERR_UNSUPPORTED_CIPHER) {
    FAIL_MSG("dv_04_wrong_cipher_suite");
  }
  kat_sha256_update_i32(&g_summary, rc);
  record_pass("dv_04_wrong_cipher_suite");

  /* dv_05_wrong_named_group (0x001D) */
  memcpy(mut_ch, base_ch, TLS13_CH_MSG_LEN);
  mut_ch[60] = 0x00U; mut_ch[61] = 0x1DU;
  rc = tls13_decode_client_hello(mut_ch, TLS13_CH_MSG_LEN, dec_rand, dec_share);
  memcpy(mut_ch, base_ch, TLS13_CH_MSG_LEN);
  mut_ch[76] = 0x00U; mut_ch[77] = 0x1DU;
  rc2 = tls13_decode_client_hello(mut_ch, TLS13_CH_MSG_LEN, dec_rand, dec_share);
  memcpy(mut_sh, base_sh, TLS13_SH_MSG_LEN);
  mut_sh[54] = 0x00U; mut_sh[55] = 0x1DU;
  rc3 = tls13_decode_server_hello(mut_sh, TLS13_SH_MSG_LEN, dec_rand, dec_share);
  if (rc != TLS13_ERR_UNSUPPORTED_GROUP ||
      rc2 != TLS13_ERR_UNSUPPORTED_GROUP ||
      rc3 != TLS13_ERR_UNSUPPORTED_GROUP) {
    FAIL_MSG("dv_05_wrong_named_group");
  }
  kat_sha256_update_i32(&g_summary, rc);
  record_pass("dv_05_wrong_named_group");

  /* dv_06_wrong_sig_alg (0x0804, catches mut_cv_sig_alg_skip) */
  memcpy(mut_ch, base_ch, TLS13_CH_MSG_LEN);
  mut_ch[68] = 0x08U; mut_ch[69] = 0x04U;
  rc = tls13_decode_client_hello(mut_ch, TLS13_CH_MSG_LEN, dec_rand, dec_share);
  tls13_encode_certificate_request(cr_mut);
  cr_mut[13] = 0x08U; cr_mut[14] = 0x04U;
  rc2 = tls13_decode_certificate_request(cr_mut, TLS13_CR_MSG_LEN);
  memset(g_sig, 0, MLDSA_SIG_BYTES);
  tls13_encode_certificate_verify(g_sig, g_cv_msg);
  g_cv_msg[4] = 0x08U; g_cv_msg[5] = 0x04U;
  rc3 = tls13_decode_certificate_verify(g_cv_msg, TLS13_CV_MSG_LEN, g_sig2);
  if (rc != TLS13_ERR_UNSUPPORTED_SIGALG ||
      rc2 != TLS13_ERR_UNSUPPORTED_SIGALG ||
      rc3 != TLS13_ERR_UNSUPPORTED_SIGALG) {
    FAIL_MSG("dv_06_wrong_sig_alg");
  }
  kat_sha256_update_i32(&g_summary, rc3);
  record_pass("dv_06_wrong_sig_alg");

  /* dv_07_wrong_tls_version (0x0303) */
  memcpy(mut_ch, base_ch, TLS13_CH_MSG_LEN);
  mut_ch[52] = 0x03U; mut_ch[53] = 0x03U;
  memcpy(mut_sh, base_sh, TLS13_SH_MSG_LEN);
  mut_sh[48] = 0x03U; mut_sh[49] = 0x03U;
  rc = tls13_decode_client_hello(mut_ch, TLS13_CH_MSG_LEN, dec_rand, dec_share);
  rc2 = tls13_decode_server_hello(mut_sh, TLS13_SH_MSG_LEN, dec_rand, dec_share);
  if (rc != TLS13_ERR_UNSUPPORTED_VERSION || rc2 != TLS13_ERR_UNSUPPORTED_VERSION) {
    FAIL_MSG("dv_07_wrong_tls_version");
  }
  kat_sha256_update_i32(&g_summary, rc);
  record_pass("dv_07_wrong_tls_version");
  return 0;
}

/* Helper for ACVP TLS 1.3 SHA-384 KDF + Finished vectors (arbitrary PSK/DHE lens) */
static int check_acvp_kdf_finished(const char *vid,
                                   const char *psk_hex, size_t psk_len,
                                   const char *dhe_hex, size_t dhe_len,
                                   const char *ch_sh_hex,
                                   const char *sf_hex,
                                   const char *exp_c_hs,
                                   const char *exp_s_hs,
                                   const char *exp_c_app,
                                   const char *exp_s_app,
                                   const char *exp_s_fk,
                                   const char *exp_s_vd,
                                   const char *exp_c_fk,
                                   const char *exp_c_vd) {
  static const uint8_t LBL_DERIVED[7] = {'d','e','r','i','v','e','d'};
  static const uint8_t LBL_C_HS[12] = {'c',' ','h','s',' ','t','r','a','f','f','i','c'};
  static const uint8_t LBL_S_HS[12] = {'s',' ','h','s',' ','t','r','a','f','f','i','c'};
  static const uint8_t LBL_FIN[8] = {'f','i','n','i','s','h','e','d'};
  uint8_t zero48[48];
  uint8_t empty_hash[48] = TLS13_SHA384_EMPTY_HASH_INIT;
  uint8_t psk[48], dhe[48], ch_sh[48], sf[48];
  uint8_t early[48], derived_early[48], hs_sec[48];
  uint8_t c_hs[48], s_hs[48];
  uint8_t s_fk[48], s_vd[48], c_fk[48], c_vd[48];
  tls13_app_keys_t app;

  memset(zero48, 0, sizeof(zero48));
  if (hex_decode(psk_hex, psk, psk_len) != 0 ||
      hex_decode(dhe_hex, dhe, dhe_len) != 0 ||
      hex_decode(ch_sh_hex, ch_sh, 48U) != 0 ||
      hex_decode(sf_hex, sf, 48U) != 0) {
    FAIL_MSG(vid);
  }
  hkdf_sha384_extract(zero48, 48U, psk, (uint32_t)psk_len, early);
  if (tls13_derive_secret(early, LBL_DERIVED, 7U, empty_hash, derived_early) != 0) {
    FAIL_MSG(vid);
  }
  hkdf_sha384_extract(derived_early, 48U, dhe, (uint32_t)dhe_len, hs_sec);
  if (tls13_derive_secret(hs_sec, LBL_C_HS, 12U, ch_sh, c_hs) != 0 ||
      tls13_derive_secret(hs_sec, LBL_S_HS, 12U, ch_sh, s_hs) != 0 ||
      tls13_derive_app_keys(hs_sec, sf, &app) != 0) {
    FAIL_MSG(vid);
  }

  if (tls13_hkdf_expand_label(s_hs, LBL_FIN, 8U, NULL, 0U, s_fk, 48U) != 0) {
    FAIL_MSG(vid);
  }
  tls13_compute_finished(s_hs, ch_sh, s_vd);
  if (tls13_hkdf_expand_label(c_hs, LBL_FIN, 8U, NULL, 0U, c_fk, 48U) != 0) {
    FAIL_MSG(vid);
  }
  tls13_compute_finished(c_hs, sf, c_vd);

  if (!bytes_eq_hex(c_hs, 48U, exp_c_hs) ||
      !bytes_eq_hex(s_hs, 48U, exp_s_hs) ||
      !bytes_eq_hex(app.client_app_traffic_secret_0, 48U, exp_c_app) ||
      !bytes_eq_hex(app.server_app_traffic_secret_0, 48U, exp_s_app) ||
      !bytes_eq_hex(s_fk, 48U, exp_s_fk) ||
      !bytes_eq_hex(s_vd, 48U, exp_s_vd) ||
      !bytes_eq_hex(c_fk, 48U, exp_c_fk) ||
      !bytes_eq_hex(c_vd, 48U, exp_c_vd)) {
    FAIL_MSG(vid);
  }
  kat_sha256_update(&g_summary, s_vd, 48U);
  kat_sha256_update(&g_summary, c_vd, 48U);
  record_pass(vid);
  return 0;
}

/* ==========================================================================
 * Group 3: finished_and_key_update (5 vectors)
 * ========================================================================== */
static int test_group3_finished_key_update(void) {
  static const char *STEP_SECS[3] = {
    "1b26d661c465132541bc31bd063cd1aaf6668f00e4a936cc8a9840a49aa9b0ccd9bd05ec9a3670781eab3102154564a9",
    "d7b6d90c027530520bd4c721d670fbe47dfbf6081fa21166bab0eb4753b463e6755cbb76c95d23ceb36e7a4bded7716c",
    "9c26db96b2916c24e9cc0771aaf95c7026410bf39516a1214a981c5b8387f86d7cb7023857237b53db9ffdbbd1e64bff"
  };
  static const char *STEP_KEYS[3] = {
    "c8e560a763254fae6e9559e068bd10bc8bbb07aeb3e42c102d6c791e56b53059",
    "cd430595ec6895f875985b83f938ad91752525a1aa792d3d5c55a0ccee74abe6",
    "486678c245a7b643aa6a97e03a2959ecc80729efc79cd9add832dfb664a9e51c"
  };
  static const char *STEP_IVS[3] = {
    "d2208607656f37dcbaa04af8",
    "4c5daa3d68230d6076f62cf7",
    "fa496203bf301d3c575fb6be"
  };
  uint8_t bad_vals[2] = { 2U, 255U };
  uint8_t ku_buf[TLS13_KEY_UPDATE_MSG_LEN];
  uint8_t ku_req = 0U;
  uint8_t aad[5], enc[TLS13_KEY_UPDATE_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint32_t enc_len = 0U;
  tls13_traffic_keys_t tk;
  uint8_t saved_sec[48];
  uint32_t i;
  int rc;

  /* fku_01_acvp_sha384_kdf_tg6_tc126 */
  if (check_acvp_kdf_finished(
        "fku_01_acvp_sha384_kdf_tg6_tc126",
        "b1b4a59d44151e67ba0bb9db08281c5a02ad54ec804c98a44e2b49b298b07f50", 32U,
        "feb1e6339330f5749652410448e3f1598f69b39a464e8fda8680e3d5d0bd2d60", 32U,
        "af456ba72ff6d20cd099967198a152edc303e4e724fdf403bd7b9b2e5de4a9abb62d41054b650ce980ae4bc4d69ce0b2",
        "03520c2a9bd269958e62ccbc155ed63ddb3c4cfd588b121311ba183a7d77fd4779f88b2fd5d004344d9e4979c554188e",
        "22551b24d73a9da63e554b4a2d294f435f79a0c34a07b923388b0b83cf09318d6ee7e58a20a2b49962f77ad5871a5bc0",
        "27418452c8ab5ab52f132e0a9fc63bdaba50eb8f481827102e45ecb0a517fc83c758a1e58904e356bcdcb0c1fcc46cd0",
        "2f486b564aab67c67bb704c6ce094284465fde38ede645caf982e37def3e5d14bc9ca95a0f18de9371c7e53f358fc748",
        "4054738e270239394e925516a30d4648beb60b42bd1be9e35269192425ca6a624bfd4d5098c684486c96a22eea683576",
        "0245ce412e0535698810405465011b44d7cdfd878cc285502bf6498118db41b0379a6c57125f6d7cc59943788c3192fe",
        "6bff7b9a5aabd477c6b1c35a90252b1577b9156887c7a367e4ee8a65c5a77ffa95b28ab27fa0e0ba255c5edb1bef5173",
        "83efcdbc653a9f6d055839dfc8dcadff1a81c86f5a995674a7e9cdd34970dc1e4458c70dea202cf28cff9d2737c6f161",
        "266b0720d463abb74971d95796d1a2125e36c43048e52bc5ba0b2383905107abc459274a08f8bbe869fdf0f7f833b3b6") != 0) {
    return 1;
  }

  /* fku_02_acvp_sha384_kdf_tg7_tc151 */
  if (check_acvp_kdf_finished(
        "fku_02_acvp_sha384_kdf_tg7_tc151",
        "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000", 48U,
        "90726f73f09f6e819a385ff1372056eb25f1182399814db302c0318b5a03fed8", 32U,
        "ff4e8b246758d0678735ebbdef419e4bd5407ac47d7b6f72084bab582d34b93363d582d1e52ba90fced118a99609957f",
        "53fe3ea39ba021fdb5ceb4f79f90d212593512d22a5b4076d0a22fb253ec32dcf9767f2768b8fe9914d78d25e734e929",
        "994d4b6c4cbfe65bbed765ddd37829aea7359cc9a44aef4bd984b9c0f7c516b1b9a17b78570a44afb2c1e70447961951",
        "ac566692327804c5fbaaf4ac880f900bd6b23c9fa1f61b073a50401a5574f80035b721a89c0cecaf4a117895a8be94f6",
        "2f747244c09d8b3056df955595e4da251ec92207a109eeefd0ccf111d0f1ac540e2bd03ab3fb28d8ee24bd33fc6c60c2",
        "1562aed53988067c226c65eb86f0d9c5fa7ba74c17614efabc3bccca2911a6a6378c378c4b5a4058b3c440dcdeca1aa2",
        "3bff09fe90b2118e820eaea5de18ea84cd07693582ddbba99811dbe53ed378e83bf4fb6f9645f60394dc4d7d7b0121af",
        "248e17fbe326147fc572e890e6d82f02e405627037287281bd478620eb16e30081e7208c9d55c86bcd2e579e6d791879",
        "95160ed5110ae0ffbe04af6d2923c5b3e8ea75e6ca9cbd9953161eabbe06749dc2e2179a25ace8794edbc8acedbda7ee",
        "54ba369c5d5b20539e7b9ccfca69a18d1bb786fb2b0ab7d29e7201361598b286cf52fadc3302f32918b4af513ffa70e6") != 0) {
    return 1;
  }

  /* fku_03_traffic_upd_ratchet_3step (catches mut_key_update_skip_seq_reset) */
  if (tls13_conn_init(&g_tmp_conn, TLS13_ROLE_CLIENT, 0U) != TLS13_OK) {
    FAIL_MSG("fku_03_init");
  }
  g_tmp_conn.state = TLS13_ST_CONNECTED;
  g_tmp_conn.app_keys_active = 1U;
  g_tmp_conn.peer_cert_received = 1U;
  g_tmp_conn.peer_cv_verified = 1U;
  g_tmp_conn.peer_fin_verified = 1U;
  if (hex_decode("798077f59ce9985b88f14955b9e849be84c531443caa0fbb8f9e43760fe8923966a42cf4808e292bdefc84e5f9021a92",
                 g_tmp_conn.client_app_traffic_secret, 48U) != 0) {
    FAIL_MSG("fku_03_hex");
  }
  for (i = 0U; i < 3U; i++) {
    g_tmp_conn.app_tx_aead.seq = 7ULL + (uint64_t)i;
    if (tls13_key_update_tx(&g_tmp_conn) != TLS13_OK ||
        g_tmp_conn.app_tx_aead.seq != 0ULL ||
        g_tmp_conn.key_updates_tx != (uint8_t)(i + 1U) ||
        !bytes_eq_hex(g_tmp_conn.client_app_traffic_secret, 48U, STEP_SECS[i]) ||
        !bytes_eq_hex(g_tmp_conn.app_tx_aead.key, 32U, STEP_KEYS[i]) ||
        !bytes_eq_hex(g_tmp_conn.app_tx_aead.iv, 12U, STEP_IVS[i])) {
      FAIL_MSG("fku_03_step");
    }
    kat_sha256_update(&g_summary, g_tmp_conn.client_app_traffic_secret, 48U);
  }
  record_pass("fku_03_traffic_upd_ratchet_3step");

  /* fku_04_key_update_bad_request_value (catches mut_key_update_allow_flag_2) */
  for (i = 0U; i < 2U; i++) {
    tls13_encode_hs_hdr(TLS13_HS_KEY_UPDATE, 1U, ku_buf);
    ku_buf[4] = bad_vals[i];
    rc = tls13_decode_key_update(ku_buf, TLS13_KEY_UPDATE_MSG_LEN, &ku_req);
    if (rc != TLS13_ERR_DECODE) {
      FAIL_MSG("fku_04_decode");
    }
    if (tls13_encode_key_update(bad_vals[i], ku_buf) != TLS13_ERR_INVALID_ARG) {
      FAIL_MSG("fku_04_encode");
    }
    kat_sha256_update_i32(&g_summary, rc);
  }
  record_pass("fku_04_key_update_bad_request_value");

  /* fku_05_key_update_16_cap_exhaustion */
  if (tls13_conn_init(&g_tmp_conn, TLS13_ROLE_CLIENT, 0U) != TLS13_OK) {
    FAIL_MSG("fku_05_init");
  }
  g_tmp_conn.state = TLS13_ST_CONNECTED;
  g_tmp_conn.app_keys_active = 1U;
  g_tmp_conn.peer_cert_received = 1U;
  g_tmp_conn.peer_cv_verified = 1U;
  g_tmp_conn.peer_fin_verified = 1U;
  if (hex_decode("1b617fb573f77ff00422e90a501b65abab4327864f2bc042c5cdb8be89cf4d6a5eaf9621b3343c57f9ebb1924cf90aa7",
                 g_tmp_conn.client_app_traffic_secret, 48U) != 0) {
    FAIL_MSG("fku_05_hex");
  }
  if (tls13_derive_traffic_keys(g_tmp_conn.client_app_traffic_secret, &tk) != 0) {
    FAIL_MSG("fku_05_tk");
  }
  memcpy(g_tmp_conn.app_tx_aead.key, tk.key, 32U);
  memcpy(g_tmp_conn.app_tx_aead.iv, tk.iv, 12U);
  g_tmp_conn.app_tx_aead.seq = 0ULL;
  for (i = 0U; i < TLS13_MAX_KEY_UPDATES; i++) {
    rc = tls13_send_key_update(&g_tmp_conn, TLS13_KEY_UPDATE_NOT_REQUESTED,
                               aad, enc, &enc_len);
    if (rc != TLS13_OK ||
        g_tmp_conn.key_updates_tx != (uint8_t)(i + 1U) ||
        g_tmp_conn.app_tx_aead.seq != 0ULL) {
      FAIL_MSG("fku_05_iter");
    }
  }
  if (!bytes_eq_hex(g_tmp_conn.client_app_traffic_secret, 48U,
        "33d3239adcc775e4669de5e1351efd0786603b682814c3dffd2db1a99048d6df9be1c7ad9add08b9f22b35867d4a91b7")) {
    FAIL_MSG("fku_05_gen16");
  }
  memcpy(saved_sec, g_tmp_conn.client_app_traffic_secret, 48U);
  rc = tls13_send_key_update(&g_tmp_conn, TLS13_KEY_UPDATE_NOT_REQUESTED,
                             aad, enc, &enc_len);
  if (rc != TLS13_ERR_KEY_UPDATE_LIMIT ||
      !bytes_eq(g_tmp_conn.client_app_traffic_secret, saved_sec, 48U)) {
    FAIL_MSG("fku_05_17th");
  }
  kat_sha256_update(&g_summary, saved_sec, 48U);
  kat_sha256_update_i32(&g_summary, rc);
  record_pass("fku_05_key_update_16_cap_exhaustion");
  return 0;
}

/* ==========================================================================
 * Group 4: server_auth_handshake (4 vectors)
 * ========================================================================== */
static int test_group4_server_auth_handshake(void) {
  static const char *EX_PT[4] = {
    "434e5341322d544c5331332d434c49454e542d4150502d30",
    "434e5341322d544c5331332d5345525645522d4150502d30",
    "434e5341322d544c5331332d434c49454e542d4150502d312d54454c454d45545259",
    "434e5341322d544c5331332d5345525645522d4150502d312d41434b"
  };
  static const char *EX_AAD[4] = {
    "1703030029", "1703030029", "1703030033", "170303002d"
  };
  static const char *EX_ENC[4] = {
    "88fa9f8aa46c8d7136cf2ba3a88e078556274e4cae61e5356361e1da0fecce7f76684ef2324efb9b45",
    "9eac76ad6d1af173c74582abfa970d9fee49a263fb471dfb497af398713df18701eb1a2bfa853c5c64",
    "db9bdde69c01724d5faba0742029a2d141ef799e738d25fbfce6f6a715270331a504d9864b77b009536d14f57f8e806c361ba1",
    "aa4b487594e9844155a8654b6e000bacb093ee03bdaaf3af820e2440a64fae36c230480327d097a74ea8b63870"
  };
  static const uint8_t EX_DIR[4] = { 0U, 1U, 0U, 1U };
  static const uint64_t EX_SEQ[4] = { 1ULL, 1ULL, 2ULL, 2ULL };
  uint8_t pt_buf[64], aad[5], ctype = 0U, ku_req = 0U;
  uint8_t ku_enc[TLS13_KEY_UPDATE_MSG_LEN + 1U + GCM_TAG_BYTES];
  uint8_t cn_enc[TLS13_ALERT_LEN + 1U + GCM_TAG_BYTES];
  uint8_t sa_ms[TLS13_SHA384_HASH_LEN], sa_sf_hash[TLS13_SHA384_HASH_LEN];
  uint32_t enc_len = 0U, pt_len = 0U, i;

  /* sa_01_full_1rtt_handshake (catches mut_connected_skip_hs_scrub & mut_connected_skip_ms_scrub) */
  if (run_full_handshake(&g_sa_client, &g_sa_server, 0U, 1U,
                         &g_s_flight, &g_c_flight, g_ch_msg,
                         sa_ms, sa_sf_hash) != 0) {
    FAIL_MSG("sa_01_handshake");
  }
  if (!check_ephem_zeroized(&g_sa_client) ||
      !check_hs_zeroized(&g_sa_client) ||
      !check_hs_zeroized(&g_sa_server) ||
      !bytes_all_zero(g_sa_client.master_secret, TLS13_SHA384_HASH_LEN) ||
      !bytes_all_zero(g_sa_client.sf_transcript_hash, TLS13_SHA384_HASH_LEN) ||
      !bytes_all_zero(g_sa_server.master_secret, TLS13_SHA384_HASH_LEN) ||
      !bytes_all_zero(g_sa_server.sf_transcript_hash, TLS13_SHA384_HASH_LEN) ||
      g_sa_client.app_keys_active != 1U ||
      g_sa_server.app_keys_active != 1U ||
      g_sa_client.peer_cert_received != 1U ||
      g_sa_client.peer_cv_verified != 1U ||
      g_sa_client.peer_fin_verified != 1U ||
      g_sa_server.peer_fin_verified != 1U) {
    FAIL_MSG("sa_01_flags_zeroize");
  }
  if (!sha256_eq_hex(g_ch_msg, TLS13_CH_MSG_LEN,
        "f3b7c7b7b50c51d33d6227d97ff3f1ec7351101d4e245995a97f92560ed65a7e") ||
      !sha256_eq_hex(g_s_flight.sh_msg, TLS13_SH_MSG_LEN,
        "0767959c38798181425f668dcc535c50459c9c36d6c3fb0128b18bfdde30baea") ||
      !sha256_two_eq_hex(g_s_flight.ee_aad, 5U, g_s_flight.ee_enc, g_s_flight.ee_enc_len,
        "4965b42f2323c0a3a381f79bdc9296ecb377ef300a6f2f79d9f60fb865e66a72") ||
      !sha256_two_eq_hex(g_s_flight.cert_aad, 5U, g_s_flight.cert_enc, g_s_flight.cert_enc_len,
        "ae844634e7362cf0e511d28e88c87ed06184685d99afce2b2298bba1863bbff3") ||
      !sha256_two_eq_hex(g_s_flight.cv_aad, 5U, g_s_flight.cv_enc, g_s_flight.cv_enc_len,
        "13731cd52be2be0ebfbcbe9a693f4db5293a49e0c58e5fa33842200fa33e9883") ||
      !sha256_two_eq_hex(g_s_flight.sf_aad, 5U, g_s_flight.sf_enc, g_s_flight.sf_enc_len,
        "a7fb6eafd6768bff60239c8800e8e4778685eb8aeb109286462f0976b0fcbaae") ||
      !sha256_two_eq_hex(g_c_flight.fin_aad, 5U, g_c_flight.fin_enc, g_c_flight.fin_enc_len,
        "241dd85813330f1c6d9290e92cae38cfce9f55689418f82ce40b22510541b91d") ||
      !bytes_eq_hex(g_s_flight.ch_sh_hash, 48U,
        "ae9ac2a946e0dd62b6629c153792d1b059ebc5f1678042575da04c1bb2c9f89a7a4af15da81855e6e0d3c84136d1b9c2") ||
      !bytes_eq_hex(sa_sf_hash, 48U,
        "0e26e07e688b86ba5747dca0f5206883dd4555f001b45bb1feb7eb342893cb5b1ea7f961bd835c7fb41d367adeda9683") ||
      !bytes_eq_hex(g_s_flight.server_verify_data, 48U,
        "52e4d1a7132f853e00dade9acef2658ea0d62f50dd4f4d1813e0d9ff1a581697bb9811c981b4f741ce090b00bcfd3650") ||
      !bytes_eq_hex(g_c_flight.client_verify_data, 48U,
        "1f7157087114e96fe121d3822f675d4d730627230b7a5cf094b7f0ceaaddb176a31aa218624938a7370cbd43de2179d9") ||
      !bytes_eq_hex(sa_ms, 48U,
        "3213abe844171351b6910ec20f4de5e892eb7ca873712e2cc48ecc744c6e2b57c78dd0a4d8245a06c1fdd32c65911006") ||
      !bytes_eq_hex(g_sa_client.app_tx_aead.key, 32U,
        "a1a19cdae159c5bb2a74bb02bfd1e89c42d907574c80f989a94a8663a5011a8e") ||
      !bytes_eq_hex(g_sa_client.app_tx_aead.iv, 12U,
        "cd5c1bfbc4e250541c7ff386") ||
      !bytes_eq_hex(g_sa_server.app_tx_aead.key, 32U,
        "d7e5d8a3c83ba59da7beacac190b94aff74194d927407218c0a4c285e22024d7") ||
      !bytes_eq_hex(g_sa_server.app_tx_aead.iv, 12U,
        "e76b15db8e88bc44c6ca393e") ||
      !bytes_eq(g_sa_client.app_tx_aead.key, g_sa_server.app_rx_aead.key, 32U)) {
    FAIL_MSG("sa_01_expected");
  }
  kat_sha256_update(&g_summary, sa_ms, 48U);
  kat_sha256_update(&g_summary, g_c_flight.fin_enc, g_c_flight.fin_enc_len);
  record_pass("sa_01_full_1rtt_handshake");

  /* sa_02_bidirectional_app_data */
  g_client = g_sa_client;
  g_server = g_sa_server;
  for (i = 0U; i < 4U; i++) {
    size_t plen = strlen(EX_PT[i]) / 2U;
    tls13_conn_t *sender = (EX_DIR[i] == 0U) ? &g_client : &g_server;
    tls13_conn_t *receiver = (EX_DIR[i] == 0U) ? &g_server : &g_client;
    if (hex_decode(EX_PT[i], pt_buf, plen) != 0) {
      FAIL_MSG("sa_02_hex");
    }
    if (tls13_app_send(sender, pt_buf, (uint32_t)plen, aad, g_app_enc, &enc_len) != TLS13_OK ||
        !bytes_eq_hex(aad, 5U, EX_AAD[i]) ||
        !bytes_eq_hex(g_app_enc, enc_len, EX_ENC[i])) {
      FAIL_MSG("sa_02_send");
    }
    if (tls13_app_recv(receiver, aad, g_app_enc, enc_len,
                       &ctype, g_app_pt, &pt_len, &ku_req) != TLS13_OK ||
        ctype != TLS13_CT_APPLICATION_DATA ||
        pt_len != (uint32_t)plen ||
        !bytes_eq(g_app_pt, pt_buf, plen) ||
        sender->app_tx_aead.seq != EX_SEQ[i] ||
        receiver->app_rx_aead.seq != EX_SEQ[i]) {
      FAIL_MSG("sa_02_recv");
    }
    kat_sha256_update(&g_summary, g_app_enc, enc_len);
  }
  record_pass("sa_02_bidirectional_app_data");

  /* sa_03_key_update_and_post_update_app_data */
  g_client = g_sa_client;
  g_server = g_sa_server;
  if (hex_decode("5052452d4b45592d5550444154452d5245434f5244", pt_buf, 21U) != 0) {
    FAIL_MSG("sa_03_pre_hex");
  }
  if (tls13_app_send(&g_client, pt_buf, 21U, aad, g_app_enc, &enc_len) != TLS13_OK ||
      tls13_app_recv(&g_server, aad, g_app_enc, enc_len,
                     &ctype, g_app_pt, &pt_len, &ku_req) != TLS13_OK ||
      pt_len != 21U || !bytes_eq(g_app_pt, pt_buf, 21U)) {
    FAIL_MSG("sa_03_pre_exchange");
  }
  if (tls13_send_key_update(&g_client, TLS13_KEY_UPDATE_REQUESTED,
                            aad, ku_enc, &enc_len) != TLS13_OK ||
      !bytes_eq_hex(aad, 5U, "1703030016") ||
      !bytes_eq_hex(ku_enc, enc_len, "80d58ea6af3a7f788a0817467605bff7641f21003596") ||
      g_client.app_tx_aead.seq != 0ULL || g_client.key_updates_tx != 1U) {
    FAIL_MSG("sa_03_c2s_ku");
  }
  if (tls13_app_recv(&g_server, aad, ku_enc, enc_len,
                     &ctype, g_app_pt, &pt_len, &ku_req) != TLS13_OK ||
      ctype != TLS13_CT_HANDSHAKE ||
      ku_req != TLS13_KEY_UPDATE_REQUESTED ||
      g_server.app_rx_aead.seq != 0ULL || g_server.key_updates_rx != 1U ||
      g_server.pending_key_update_tx != 1U) {
    FAIL_MSG("sa_03_s_recv_ku");
  }
  /* RFC 8446 Section 4.6.3: must reply KeyUpdate(0) before sending app data */
  if (tls13_app_send(&g_server, pt_buf, 1U, aad, g_app_enc, &enc_len) != TLS13_ERR_STATE ||
      tls13_send_key_update(&g_server, TLS13_KEY_UPDATE_REQUESTED,
                            aad, ku_enc, &enc_len) != TLS13_ERR_INVALID_ARG) {
    FAIL_MSG("sa_03_pending_ku_guard");
  }
  if (tls13_send_key_update(&g_server, TLS13_KEY_UPDATE_NOT_REQUESTED,
                            aad, ku_enc, &enc_len) != TLS13_OK ||
      !bytes_eq_hex(aad, 5U, "1703030016") ||
      !bytes_eq_hex(ku_enc, enc_len, "c5e225ed5f21dbe97ff4637632494f068ea7c78baaea") ||
      g_server.app_tx_aead.seq != 0ULL || g_server.key_updates_tx != 1U ||
      g_server.pending_key_update_tx != 0U) {
    FAIL_MSG("sa_03_s2c_ku");
  }
  if (tls13_app_recv(&g_client, aad, ku_enc, enc_len,
                     &ctype, g_app_pt, &pt_len, &ku_req) != TLS13_OK ||
      ctype != TLS13_CT_HANDSHAKE ||
      ku_req != TLS13_KEY_UPDATE_NOT_REQUESTED ||
      g_client.app_rx_aead.seq != 0ULL || g_client.key_updates_rx != 1U) {
    FAIL_MSG("sa_03_c_recv_ku");
  }
  if (hex_decode("504f53542d4b45592d5550444154452d434c49454e542d47454e31", pt_buf, 27U) != 0) {
    FAIL_MSG("sa_03_post_c_hex");
  }
  if (tls13_app_send(&g_client, pt_buf, 27U, aad, g_app_enc, &enc_len) != TLS13_OK ||
      !bytes_eq_hex(g_app_enc, enc_len,
        "2fc567ba2840d17609a8256e294290426b2893e9d5375f7ff3329991d7241f9d62fecc4acae5c50b54763bfe") ||
      tls13_app_recv(&g_server, aad, g_app_enc, enc_len,
                     &ctype, g_app_pt, &pt_len, &ku_req) != TLS13_OK ||
      ctype != TLS13_CT_APPLICATION_DATA || pt_len != 27U ||
      !bytes_eq(g_app_pt, pt_buf, 27U)) {
    FAIL_MSG("sa_03_post_c2s");
  }
  kat_sha256_update(&g_summary, g_app_enc, enc_len);
  if (hex_decode("504f53542d4b45592d5550444154452d5345525645522d47454e31", pt_buf, 27U) != 0) {
    FAIL_MSG("sa_03_post_s_hex");
  }
  if (tls13_app_send(&g_server, pt_buf, 27U, aad, g_app_enc, &enc_len) != TLS13_OK ||
      !bytes_eq_hex(g_app_enc, enc_len,
        "fb9f8b1ea1cfcc961ebb00af29fb8f54d1e27825e4f43cce267fb76515afba334c64188fc09882017eb8d9d0") ||
      tls13_app_recv(&g_client, aad, g_app_enc, enc_len,
                     &ctype, g_app_pt, &pt_len, &ku_req) != TLS13_OK ||
      ctype != TLS13_CT_APPLICATION_DATA || pt_len != 27U ||
      !bytes_eq(g_app_pt, pt_buf, 27U)) {
    FAIL_MSG("sa_03_post_s2c");
  }
  kat_sha256_update(&g_summary, g_app_enc, enc_len);
  record_pass("sa_03_key_update_and_post_update_app_data");

  /* sa_04_close_notify_clean_shutdown */
  g_client = g_sa_client;
  g_server = g_sa_server;
  if (tls13_send_close_notify(&g_client, aad, cn_enc, &enc_len) != TLS13_OK ||
      !bytes_eq_hex(aad, 5U, "1703030013") ||
      !bytes_eq_hex(cn_enc, enc_len, "cab4d9774814ac50a7d1adb78b63b8e42f772a") ||
      g_client.state != TLS13_ST_CLOSED ||
      !check_all_secrets_zeroized(&g_client)) {
    FAIL_MSG("sa_04_send_cn");
  }
  if (tls13_app_recv(&g_server, aad, cn_enc, enc_len,
                     &ctype, g_app_pt, &pt_len, &ku_req) != TLS13_OK ||
      ctype != TLS13_CT_ALERT || pt_len != 2U ||
      g_app_pt[0] != 0x01U || g_app_pt[1] != 0x00U ||
      g_server.state != TLS13_ST_CLOSED ||
      g_server.last_alert != TLS13_ALERT_CLOSE_NOTIFY ||
      !check_all_secrets_zeroized(&g_server)) {
    FAIL_MSG("sa_04_recv_cn");
  }
  pt_buf[0] = 0x41U;
  if (tls13_app_send(&g_client, pt_buf, 1U, aad, g_app_enc, &enc_len) != TLS13_ERR_STATE ||
      tls13_app_send(&g_server, pt_buf, 1U, aad, g_app_enc, &enc_len) != TLS13_ERR_STATE) {
    FAIL_MSG("sa_04_post_close");
  }
  kat_sha256_update(&g_summary, cn_enc, enc_len);
  record_pass("sa_04_close_notify_clean_shutdown");
  return 0;
}

/* ==========================================================================
 * Group 5: mtls_handshake (3 vectors)
 * ========================================================================== */
static int test_group5_mtls_handshake(void) {
  uint8_t pt_buf[64], aad[5], ctype = 0U, ku_req = 0U;
  uint8_t th[48], sig_rnd[32], cv_srv[146], cv_cli[146];
  uint8_t cli_rand[32], srv_rand[32], cli_ec[48], srv_ec[48];
  uint8_t d[32], z[32], m[32], srv_rnd[32], cli_rnd[32];
  uint8_t mtls_ms[TLS13_SHA384_HASH_LEN], mtls_sf_hash[TLS13_SHA384_HASH_LEN];
  uint32_t enc_len = 0U, pt_len = 0U;
  int rc;

  /* mtls_01_full_1rtt_mutual_auth */
  if (run_full_handshake(&g_client, &g_server, 1U, 1U,
                         &g_s_flight, &g_c_flight, g_ch_msg,
                         mtls_ms, mtls_sf_hash) != 0) {
    FAIL_MSG("mtls_01_handshake");
  }
  if (g_client.cert_requested != 1U ||
      g_server.cert_requested != 1U ||
      g_server.peer_cert_received != 1U ||
      g_server.peer_cv_verified != 1U ||
      g_server.peer_fin_verified != 1U ||
      !check_hs_zeroized(&g_client) ||
      !check_hs_zeroized(&g_server) ||
      !bytes_all_zero(g_client.master_secret, TLS13_SHA384_HASH_LEN) ||
      !bytes_all_zero(g_client.sf_transcript_hash, TLS13_SHA384_HASH_LEN) ||
      !bytes_all_zero(g_server.master_secret, TLS13_SHA384_HASH_LEN) ||
      !bytes_all_zero(g_server.sf_transcript_hash, TLS13_SHA384_HASH_LEN)) {
    FAIL_MSG("mtls_01_flags");
  }
  if (!sha256_two_eq_hex(g_s_flight.cr_aad, 5U, g_s_flight.cr_enc, g_s_flight.cr_enc_len,
        "a3ef34404195aaa0adcff0dd069f89c872611aa25d20204058f7309bff1cef9f") ||
      !sha256_two_eq_hex(g_c_flight.cert_aad, 5U, g_c_flight.cert_enc, g_c_flight.cert_enc_len,
        "477826d57aace115c0d3ba7a5af0c36806792186b08cc37da8afecebb7882061") ||
      !sha256_two_eq_hex(g_c_flight.cv_aad, 5U, g_c_flight.cv_enc, g_c_flight.cv_enc_len,
        "b77b4a29987b1dbd0de3b52ebf88986fb42030b886d42225d3817baa2d202a9a") ||
      !sha256_two_eq_hex(g_c_flight.fin_aad, 5U, g_c_flight.fin_enc, g_c_flight.fin_enc_len,
        "44c08553b8823d05f34747eeed8ea9dc089526bfdf9eb25e7ea461a454a16f8f") ||
      !bytes_eq_hex(mtls_sf_hash, 48U,
        "343a19c3bc268f3b3cdc31e93203551f28ce0348d65d85d41eb22bd7be795c9e29c33f39a92fce89b6a0d64feead48c6") ||
      !bytes_eq_hex(g_s_flight.server_verify_data, 48U,
        "8b107f77abffc17d6f3ed019e27634204b5e007df66707623575085d708bf929f048d85b1adab0e02e96a8f85011de43") ||
      !bytes_eq_hex(g_c_flight.client_verify_data, 48U,
        "932c9401c92cd82adeb675d174f536291a8e91b77cdcbae59996965c5e0e44f5d6adf8090a5cab47cadd8a081244a8f2") ||
      !bytes_eq_hex(mtls_ms, 48U,
        "3213abe844171351b6910ec20f4de5e892eb7ca873712e2cc48ecc744c6e2b57c78dd0a4d8245a06c1fdd32c65911006")) {
    FAIL_MSG("mtls_01_expected");
  }
  if (hex_decode("4d544c532d4d555455414c4c592d41555448454e544943415445442d5041594c4f4144",
                 pt_buf, 35U) != 0) {
    FAIL_MSG("mtls_01_pt_hex");
  }
  if (tls13_app_send(&g_client, pt_buf, 35U, aad, g_app_enc, &enc_len) != TLS13_OK ||
      !bytes_eq_hex(g_app_enc, enc_len,
        "a4b587296b956f014954404d1b2193e8899f9ee217f3b6f013b87bbf571b6bec04d0fa13451abc00fac39cc550dc62a4ce949c24") ||
      tls13_app_recv(&g_server, aad, g_app_enc, enc_len,
                     &ctype, g_app_pt, &pt_len, &ku_req) != TLS13_OK ||
      ctype != TLS13_CT_APPLICATION_DATA || pt_len != 35U ||
      !bytes_eq(g_app_pt, pt_buf, 35U)) {
    FAIL_MSG("mtls_01_app");
  }
  kat_sha256_update(&g_summary, g_app_enc, enc_len);
  record_pass("mtls_01_full_1rtt_mutual_auth");

  /* mtls_02_cv_context_disjointness */
  if (hex_decode("2efc48ba872192f4241d3a4a8a5693a83f6942c81081bd5ebb4f4b275fdc577946e500c019608aec02c0509649fbd4c0",
                 th, 48U) != 0 ||
      hex_decode(HEX_SRV_SIG_RND, sig_rnd, 32U) != 0) {
    FAIL_MSG("mtls_02_hex");
  }
  tls13_build_cv_input(1U, th, cv_srv);
  tls13_build_cv_input(0U, th, cv_cli);
  if (mldsa87_sign(g_sig, g_srv_sk, cv_srv, 146U, NULL, 0U, sig_rnd) != 0 ||
      mldsa87_sign(g_sig2, g_srv_sk, cv_cli, 146U, NULL, 0U, sig_rnd) != 0) {
    FAIL_MSG("mtls_02_sign");
  }
  if (mldsa87_verify(g_srv_pk, cv_srv, 146U, NULL, 0U, g_sig) != 0 ||
      mldsa87_verify(g_srv_pk, cv_cli, 146U, NULL, 0U, g_sig2) != 0 ||
      mldsa87_verify(g_srv_pk, cv_cli, 146U, NULL, 0U, g_sig) == 0 ||
      mldsa87_verify(g_srv_pk, cv_srv, 146U, NULL, 0U, g_sig2) == 0 ||
      !sha256_eq_hex(g_sig, MLDSA_SIG_BYTES,
        "f1c0beb07c396e7fb7d2e4bfe852c67d39f7feee02a8a1a5e865b2b1b3967c7e") ||
      !sha256_eq_hex(g_sig2, MLDSA_SIG_BYTES,
        "77da4ff9038d223b1d4526353ce0de591b4366d7e3b94e032d0d26b5d291bd1e")) {
    FAIL_MSG("mtls_02_verify");
  }
  kat_sha256_update(&g_summary, g_sig, 64U);
  kat_sha256_update(&g_summary, g_sig2, 64U);
  record_pass("mtls_02_cv_context_disjointness");

  /* mtls_03_pinned_client_pk_mismatch (also catches mut_abort_skip_zeroize) */
  if (hex_decode(HEX_CLI_RAND, cli_rand, 32U) != 0 ||
      hex_decode(HEX_SRV_RAND, srv_rand, 32U) != 0 ||
      hex_decode(HEX_CLI_EC_SK, cli_ec, 48U) != 0 ||
      hex_decode(HEX_SRV_EC_SK, srv_ec, 48U) != 0 ||
      hex_decode(HEX_MLKEM_D, d, 32U) != 0 ||
      hex_decode(HEX_MLKEM_Z, z, 32U) != 0 ||
      hex_decode(HEX_MLKEM_M, m, 32U) != 0 ||
      hex_decode(HEX_SRV_SIG_RND, srv_rnd, 32U) != 0 ||
      hex_decode(HEX_CLI_SIG_RND, cli_rnd, 32U) != 0) {
    FAIL_MSG("mtls_03_hex");
  }
  if (tls13_conn_init(&g_client, TLS13_ROLE_CLIENT, 0U) != TLS13_OK ||
      tls13_conn_init(&g_server, TLS13_ROLE_SERVER, 1U) != TLS13_OK ||
      tls13_conn_pin_peer_pk(&g_client, g_srv_pk) != TLS13_OK ||
      tls13_conn_pin_peer_pk(&g_server, g_cli_pk) != TLS13_OK) {
    FAIL_MSG("mtls_03_init");
  }
  if (tls13_client_start(&g_client, cli_rand, cli_ec, d, z, g_ch_msg) != TLS13_OK ||
      tls13_server_recv_client_hello(&g_server, g_ch_msg, TLS13_CH_MSG_LEN,
                                     srv_rand, srv_ec, m,
                                     g_srv_pk, g_srv_sk, srv_rnd, &g_s_flight) != TLS13_OK ||
      tls13_client_recv_server_hello(&g_client, g_s_flight.sh_msg, TLS13_SH_MSG_LEN) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.ee_aad, g_s_flight.ee_enc, g_s_flight.ee_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cr_aad, g_s_flight.cr_enc, g_s_flight.cr_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cert_aad, g_s_flight.cert_enc, g_s_flight.cert_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cv_aad, g_s_flight.cv_enc, g_s_flight.cv_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.sf_aad, g_s_flight.sf_enc, g_s_flight.sf_enc_len) != TLS13_OK ||
      tls13_client_finish(&g_client, g_wrong_cli_pk, g_wrong_cli_sk, cli_rnd, &g_c_flight) != TLS13_OK) {
    FAIL_MSG("mtls_03_setup");
  }
  rc = tls13_server_recv_client_record(&g_server, g_c_flight.cert_aad,
                                       g_c_flight.cert_enc, g_c_flight.cert_enc_len);
  if (rc != TLS13_ERR_PEER_PK_MISMATCH ||
      g_server.state != TLS13_ST_ERROR ||
      !check_all_secrets_zeroized(&g_server)) {
    FAIL_MSG("mtls_03_reject");
  }
  kat_sha256_update_i32(&g_summary, rc);
  record_pass("mtls_03_pinned_client_pk_mismatch");
  return 0;
}

/* Helper to set up client/server right after ServerHello + EE (server-auth) */
static int setup_sa_through_ee(void) {
  uint8_t cli_rand[32], srv_rand[32], cli_ec[48], srv_ec[48];
  uint8_t d[32], z[32], m[32], srv_rnd[32];
  if (hex_decode(HEX_CLI_RAND, cli_rand, 32U) != 0 ||
      hex_decode(HEX_SRV_RAND, srv_rand, 32U) != 0 ||
      hex_decode(HEX_CLI_EC_SK, cli_ec, 48U) != 0 ||
      hex_decode(HEX_SRV_EC_SK, srv_ec, 48U) != 0 ||
      hex_decode(HEX_MLKEM_D, d, 32U) != 0 ||
      hex_decode(HEX_MLKEM_Z, z, 32U) != 0 ||
      hex_decode(HEX_MLKEM_M, m, 32U) != 0 ||
      hex_decode(HEX_SRV_SIG_RND, srv_rnd, 32U) != 0) {
    return -1;
  }
  if (tls13_conn_init(&g_client, TLS13_ROLE_CLIENT, 0U) != TLS13_OK ||
      tls13_conn_init(&g_server, TLS13_ROLE_SERVER, 0U) != TLS13_OK ||
      tls13_conn_pin_peer_pk(&g_client, g_srv_pk) != TLS13_OK) {
    return -3;
  }
  if (tls13_client_start(&g_client, cli_rand, cli_ec, d, z, g_ch_msg) != TLS13_OK ||
      tls13_server_recv_client_hello(&g_server, g_ch_msg, TLS13_CH_MSG_LEN,
                                     srv_rand, srv_ec, m,
                                     g_srv_pk, g_srv_sk, srv_rnd, &g_s_flight) != TLS13_OK ||
      tls13_client_recv_server_hello(&g_client, g_s_flight.sh_msg, TLS13_SH_MSG_LEN) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.ee_aad, g_s_flight.ee_enc, g_s_flight.ee_enc_len) != TLS13_OK) {
    return -2;
  }
  return 0;
}

/* ==========================================================================
 * Group 6: state_machine_attacks (6 vectors)
 * ========================================================================== */
static int test_group6_state_machine_attacks(void) {
  tls13_aead_ctx_t rogue_tx;
  uint8_t rogue_vd[48], rogue_fin[TLS13_FINISHED_MSG_LEN];
  uint8_t rogue_aad[5], rogue_enc[TLS13_MAX_HS_RECORD_LEN];
  uint32_t rogue_enc_len = 0U, pt_len = 0U, enc_len = 0U;
  uint8_t ctype = 0U, ku_req = 0U;
  uint8_t bad_cv[TLS13_CV_MSG_LEN], bad_sf[TLS13_FINISHED_MSG_LEN];
  uint8_t dummy_aad[5] = { 0x17U, 0x03U, 0x03U, 0x00U, 0x12U };
  uint8_t dummy_enc[18];
  uint8_t cli_rand[32], srv_rand[32], cli_ec[48], srv_ec[48];
  uint8_t d[32], z[32], m[32], srv_rnd[32], cli_rnd[32];
  uint64_t seq_before;
  int rc;

  /* atk_01_client_skip_cv_finished_early (catches mut_skip_state_cv_guard & mut_abort_skip_zeroize) */
  if (setup_sa_through_ee() != 0 ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cert_aad,
                                         g_s_flight.cert_enc, g_s_flight.cert_enc_len) != TLS13_OK ||
      g_client.state != TLS13_ST_C_WAIT_CV) {
    FAIL_MSG("atk_01_setup");
  }
  rogue_tx = g_client.hs_rx_aead;
  memset(rogue_vd, 0xAA, 48U);
  tls13_encode_finished(rogue_vd, rogue_fin);
  if (tls13_record_protect(&rogue_tx, rogue_fin, TLS13_FINISHED_MSG_LEN,
                           TLS13_CT_HANDSHAKE, 0U, rogue_aad, rogue_enc, &rogue_enc_len) != 0) {
    FAIL_MSG("atk_01_protect");
  }
  rc = tls13_client_recv_handshake_record(&g_client, rogue_aad, rogue_enc, rogue_enc_len);
  if (rc != TLS13_ERR_UNEXPECTED_MSG ||
      g_client.state != TLS13_ST_ERROR ||
      g_client.app_keys_active != 0U ||
      !check_all_secrets_zeroized(&g_client)) {
    FAIL_MSG("atk_01_reject");
  }
  kat_sha256_update_i32(&g_summary, rc);
  record_pass("atk_01_client_skip_cv_finished_early");

  /* atk_02_client_finished_before_cert */
  if (setup_sa_through_ee() != 0 || g_client.state != TLS13_ST_C_WAIT_CR_OR_CERT) {
    FAIL_MSG("atk_02_setup");
  }
  rogue_tx = g_client.hs_rx_aead;
  memset(rogue_vd, 0xBB, 48U);
  tls13_encode_finished(rogue_vd, rogue_fin);
  if (tls13_record_protect(&rogue_tx, rogue_fin, TLS13_FINISHED_MSG_LEN,
                           TLS13_CT_HANDSHAKE, 0U, rogue_aad, rogue_enc, &rogue_enc_len) != 0) {
    FAIL_MSG("atk_02_protect");
  }
  rc = tls13_client_recv_handshake_record(&g_client, rogue_aad, rogue_enc, rogue_enc_len);
  if (rc != TLS13_ERR_UNEXPECTED_MSG ||
      g_client.state != TLS13_ST_ERROR ||
      !check_all_secrets_zeroized(&g_client)) {
    FAIL_MSG("atk_02_reject");
  }
  kat_sha256_update_i32(&g_summary, rc);
  record_pass("atk_02_client_finished_before_cert");

  /* atk_03_forged_server_cv_signature */
  if (setup_sa_through_ee() != 0 ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cert_aad,
                                         g_s_flight.cert_enc, g_s_flight.cert_enc_len) != TLS13_OK) {
    FAIL_MSG("atk_03_setup");
  }
  /* Decrypt authentic server CV to mutate 1 bit of signature and re-encrypt */
  rogue_tx = g_client.hs_rx_aead;
  if (tls13_record_unprotect(&rogue_tx, g_s_flight.cv_aad, g_s_flight.cv_enc,
                             g_s_flight.cv_enc_len, bad_cv, &pt_len, &ctype) != 0 ||
      pt_len != TLS13_CV_MSG_LEN) {
    FAIL_MSG("atk_03_unprotect");
  }
  bad_cv[8] ^= 0x01U;
  rogue_tx = g_client.hs_rx_aead;
  if (tls13_record_protect(&rogue_tx, bad_cv, TLS13_CV_MSG_LEN,
                           TLS13_CT_HANDSHAKE, 0U, rogue_aad, rogue_enc, &rogue_enc_len) != 0) {
    FAIL_MSG("atk_03_reprotect");
  }
  rc = tls13_client_recv_handshake_record(&g_client, rogue_aad, rogue_enc, rogue_enc_len);
  if (rc != TLS13_ERR_BAD_SIGNATURE ||
      g_client.state != TLS13_ST_ERROR ||
      g_client.peer_cv_verified != 0U ||
      !check_all_secrets_zeroized(&g_client)) {
    FAIL_MSG("atk_03_reject");
  }
  kat_sha256_update_i32(&g_summary, rc);
  record_pass("atk_03_forged_server_cv_signature");

  /* atk_04_forged_server_finished_mac (catches mut_finished_skip_ct_memeq) */
  if (setup_sa_through_ee() != 0 ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cert_aad,
                                         g_s_flight.cert_enc, g_s_flight.cert_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cv_aad,
                                         g_s_flight.cv_enc, g_s_flight.cv_enc_len) != TLS13_OK) {
    FAIL_MSG("atk_04_setup");
  }
  tls13_encode_finished(g_s_flight.server_verify_data, bad_sf);
  bad_sf[4] ^= 0x01U;
  rogue_tx = g_client.hs_rx_aead;
  if (tls13_record_protect(&rogue_tx, bad_sf, TLS13_FINISHED_MSG_LEN,
                           TLS13_CT_HANDSHAKE, 0U, rogue_aad, rogue_enc, &rogue_enc_len) != 0) {
    FAIL_MSG("atk_04_protect");
  }
  rc = tls13_client_recv_handshake_record(&g_client, rogue_aad, rogue_enc, rogue_enc_len);
  if (rc != TLS13_ERR_BAD_FINISHED ||
      g_client.state != TLS13_ST_ERROR ||
      g_client.app_keys_active != 0U ||
      !check_all_secrets_zeroized(&g_client)) {
    FAIL_MSG("atk_04_reject");
  }
  kat_sha256_update_i32(&g_summary, rc);
  record_pass("atk_04_forged_server_finished_mac");

  /* atk_05_app_io_before_connected (catches mut_app_send_before_connected) */
  memset(dummy_enc, 0, sizeof(dummy_enc));
  {
    static const uint8_t ROLES[5] = {
      TLS13_ROLE_CLIENT, TLS13_ROLE_CLIENT, TLS13_ROLE_CLIENT,
      TLS13_ROLE_CLIENT, TLS13_ROLE_SERVER
    };
    static const tls13_state_t STATES[5] = {
      TLS13_ST_INIT, TLS13_ST_C_WAIT_SH, TLS13_ST_C_WAIT_FIN,
      TLS13_ST_C_READY_FINISH, TLS13_ST_S_WAIT_CLIENT_FIN
    };
    uint8_t msg_early[5] = {'e','a','r','l','y'};
    uint32_t k;
    for (k = 0U; k < 5U; k++) {
      if (tls13_conn_init(&g_tmp_conn, ROLES[k], 0U) != TLS13_OK) {
        FAIL_MSG("atk_05_init");
      }
      g_tmp_conn.state = STATES[k];
      /* Set app_keys_active = 1 for READY_FINISH / S_WAIT_CLIENT_FIN so
       * any mutant dropping the state != TLS13_ST_CONNECTED check is caught! */
      if (STATES[k] == TLS13_ST_C_READY_FINISH ||
          STATES[k] == TLS13_ST_S_WAIT_CLIENT_FIN) {
        g_tmp_conn.app_keys_active = 1U;
      }
      rc = tls13_app_send(&g_tmp_conn, msg_early, 5U, rogue_aad, g_app_enc, &enc_len);
      if (rc != TLS13_ERR_STATE) {
        FAIL_MSG("atk_05_app_send");
      }
      rc = tls13_app_recv(&g_tmp_conn, dummy_aad, dummy_enc, 18U,
                          &ctype, g_app_pt, &pt_len, &ku_req);
      if (rc != TLS13_ERR_STATE) {
        FAIL_MSG("atk_05_app_recv");
      }
    }
  }
  kat_sha256_update_i32(&g_summary, TLS13_ERR_STATE);
  record_pass("atk_05_app_io_before_connected");

  /* atk_06_mtls_skip_client_cv_and_forged_app_tag */
  if (hex_decode(HEX_CLI_RAND, cli_rand, 32U) != 0 ||
      hex_decode(HEX_SRV_RAND, srv_rand, 32U) != 0 ||
      hex_decode(HEX_CLI_EC_SK, cli_ec, 48U) != 0 ||
      hex_decode(HEX_SRV_EC_SK, srv_ec, 48U) != 0 ||
      hex_decode(HEX_MLKEM_D, d, 32U) != 0 ||
      hex_decode(HEX_MLKEM_Z, z, 32U) != 0 ||
      hex_decode(HEX_MLKEM_M, m, 32U) != 0 ||
      hex_decode(HEX_SRV_SIG_RND, srv_rnd, 32U) != 0 ||
      hex_decode(HEX_CLI_SIG_RND, cli_rnd, 32U) != 0) {
    FAIL_MSG("atk_06_hex");
  }
  if (tls13_conn_init(&g_client, TLS13_ROLE_CLIENT, 0U) != TLS13_OK ||
      tls13_conn_init(&g_server, TLS13_ROLE_SERVER, 1U) != TLS13_OK ||
      tls13_conn_pin_peer_pk(&g_client, g_srv_pk) != TLS13_OK ||
      tls13_conn_pin_peer_pk(&g_server, g_cli_pk) != TLS13_OK) {
    FAIL_MSG("atk_06_init");
  }
  if (tls13_client_start(&g_client, cli_rand, cli_ec, d, z, g_ch_msg) != TLS13_OK ||
      tls13_server_recv_client_hello(&g_server, g_ch_msg, TLS13_CH_MSG_LEN,
                                     srv_rand, srv_ec, m,
                                     g_srv_pk, g_srv_sk, srv_rnd, &g_s_flight) != TLS13_OK ||
      tls13_client_recv_server_hello(&g_client, g_s_flight.sh_msg, TLS13_SH_MSG_LEN) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.ee_aad, g_s_flight.ee_enc, g_s_flight.ee_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cr_aad, g_s_flight.cr_enc, g_s_flight.cr_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cert_aad, g_s_flight.cert_enc, g_s_flight.cert_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cv_aad, g_s_flight.cv_enc, g_s_flight.cv_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.sf_aad, g_s_flight.sf_enc, g_s_flight.sf_enc_len) != TLS13_OK ||
      tls13_client_finish(&g_client, g_cli_pk, g_cli_sk, cli_rnd, &g_c_flight) != TLS13_OK) {
    FAIL_MSG("atk_06_setup");
  }
  /* (a) mTLS server skips client CV */
  g_tmp_conn = g_server;
  if (tls13_server_recv_client_record(&g_tmp_conn, g_c_flight.cert_aad,
                                      g_c_flight.cert_enc, g_c_flight.cert_enc_len) != TLS13_OK ||
      g_tmp_conn.state != TLS13_ST_S_WAIT_CLIENT_CV) {
    FAIL_MSG("atk_06a_cert");
  }
  rogue_tx = g_tmp_conn.hs_rx_aead;
  memset(rogue_vd, 0xCC, 48U);
  tls13_encode_finished(rogue_vd, rogue_fin);
  if (tls13_record_protect(&rogue_tx, rogue_fin, TLS13_FINISHED_MSG_LEN,
                           TLS13_CT_HANDSHAKE, 0U, rogue_aad, rogue_enc, &rogue_enc_len) != 0) {
    FAIL_MSG("atk_06a_protect");
  }
  rc = tls13_server_recv_client_record(&g_tmp_conn, rogue_aad, rogue_enc, rogue_enc_len);
  if (rc != TLS13_ERR_UNEXPECTED_MSG ||
      g_tmp_conn.state != TLS13_ST_ERROR ||
      !check_all_secrets_zeroized(&g_tmp_conn)) {
    FAIL_MSG("atk_06a_reject");
  }
  kat_sha256_update_i32(&g_summary, rc);

  /* (b) Forged application record GCM tag */
  if (tls13_server_recv_client_record(&g_server, g_c_flight.cert_aad, g_c_flight.cert_enc, g_c_flight.cert_enc_len) != TLS13_OK ||
      tls13_server_recv_client_record(&g_server, g_c_flight.cv_aad, g_c_flight.cv_enc, g_c_flight.cv_enc_len) != TLS13_OK ||
      tls13_server_recv_client_record(&g_server, g_c_flight.fin_aad, g_c_flight.fin_enc, g_c_flight.fin_enc_len) != TLS13_OK) {
    FAIL_MSG("atk_06b_finish");
  }
  {
    static const uint8_t TELEM[20] = "classified-telemetry";
    if (tls13_app_send(&g_client, TELEM, 20U, rogue_aad, g_app_enc, &enc_len) != TLS13_OK) {
      FAIL_MSG("atk_06b_send");
    }
    g_app_enc[enc_len - 1U] ^= 0x01U;
    seq_before = g_server.app_rx_aead.seq;
    rc = tls13_app_recv(&g_server, rogue_aad, g_app_enc, enc_len,
                        &ctype, g_app_pt, &pt_len, &ku_req);
    if (rc != TLS13_ERR_BAD_RECORD_MAC ||
        pt_len != 0U ||
        g_server.app_rx_aead.seq != seq_before ||
        g_server.state != TLS13_ST_ERROR ||
        !check_all_secrets_zeroized(&g_server)) {
      FAIL_MSG("atk_06b_reject");
    }
  }
  kat_sha256_update_i32(&g_summary, rc);
  record_pass("atk_06_mtls_skip_client_cv_and_forged_app_tag");
  return 0;
}

/* ==========================================================================
 * Hardening Invariants (Mandatory Pinning, mTLS Attacks, Fail-Closed KU/Alert)
 * ========================================================================== */
static int test_hardening_invariants(void) {
  tls13_aead_ctx_t rogue_tx;
  uint8_t cli_rand[32], srv_rand[32], cli_ec[48], srv_ec[48];
  uint8_t d[32], z[32], m[32], srv_rnd[32], cli_rnd[32];
  uint8_t aad[5], enc[TLS13_MAX_HS_RECORD_LEN], bad_cv[TLS13_CV_MSG_LEN];
  uint8_t bad_fin[TLS13_FINISHED_MSG_LEN], ku_bad[TLS13_KEY_UPDATE_MSG_LEN];
  uint8_t al_buf[TLS13_ALERT_LEN];
  uint8_t ctype = 0U, ku_req = 0U, al_lvl = 0U, al_desc = 0U;
  uint32_t enc_len = 0U, pt_len = 0U, i;
  int rc;

  if (hex_decode(HEX_CLI_RAND, cli_rand, 32U) != 0 ||
      hex_decode(HEX_SRV_RAND, srv_rand, 32U) != 0 ||
      hex_decode(HEX_CLI_EC_SK, cli_ec, 48U) != 0 ||
      hex_decode(HEX_SRV_EC_SK, srv_ec, 48U) != 0 ||
      hex_decode(HEX_MLKEM_D, d, 32U) != 0 ||
      hex_decode(HEX_MLKEM_Z, z, 32U) != 0 ||
      hex_decode(HEX_MLKEM_M, m, 32U) != 0 ||
      hex_decode(HEX_SRV_SIG_RND, srv_rnd, 32U) != 0 ||
      hex_decode(HEX_CLI_SIG_RND, cli_rnd, 32U) != 0) {
    FAIL_MSG("hard_hex");
  }

  /* (h1) Client unpinned server cert must fail closed */
  if (tls13_conn_init(&g_client, TLS13_ROLE_CLIENT, 0U) != TLS13_OK ||
      tls13_conn_init(&g_server, TLS13_ROLE_SERVER, 0U) != TLS13_OK ||
      tls13_client_start(&g_client, cli_rand, cli_ec, d, z, g_ch_msg) != TLS13_OK ||
      tls13_server_recv_client_hello(&g_server, g_ch_msg, TLS13_CH_MSG_LEN,
                                     srv_rand, srv_ec, m,
                                     g_srv_pk, g_srv_sk, srv_rnd, &g_s_flight) != TLS13_OK ||
      tls13_client_recv_server_hello(&g_client, g_s_flight.sh_msg, TLS13_SH_MSG_LEN) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.ee_aad, g_s_flight.ee_enc, g_s_flight.ee_enc_len) != TLS13_OK) {
    FAIL_MSG("hard_h1_setup");
  }
  /* Also check (h4) post-init pin_peer_pk rejected */
  if (tls13_conn_pin_peer_pk(&g_client, g_srv_pk) != TLS13_ERR_STATE ||
      tls13_conn_pin_peer_pk(&g_server, g_cli_pk) != TLS13_ERR_STATE) {
    FAIL_MSG("hard_h4_pin_state");
  }
  rc = tls13_client_recv_handshake_record(&g_client, g_s_flight.cert_aad,
                                          g_s_flight.cert_enc, g_s_flight.cert_enc_len);
  if (rc != TLS13_ERR_PEER_PK_MISMATCH ||
      g_client.state != TLS13_ST_ERROR ||
      !check_all_secrets_zeroized(&g_client)) {
    FAIL_MSG("hard_h1_unpinned_client");
  }
  kat_sha256_update_i32(&g_summary, rc);

  /* (h2) Client pinned wrong server PK mismatch (catches mut_peer_pk_pin_bypass) */
  if (tls13_conn_init(&g_client, TLS13_ROLE_CLIENT, 0U) != TLS13_OK ||
      tls13_conn_pin_peer_pk(&g_client, g_wrong_cli_pk) != TLS13_OK ||
      tls13_conn_init(&g_server, TLS13_ROLE_SERVER, 0U) != TLS13_OK ||
      tls13_client_start(&g_client, cli_rand, cli_ec, d, z, g_ch_msg) != TLS13_OK ||
      tls13_server_recv_client_hello(&g_server, g_ch_msg, TLS13_CH_MSG_LEN,
                                     srv_rand, srv_ec, m,
                                     g_srv_pk, g_srv_sk, srv_rnd, &g_s_flight) != TLS13_OK ||
      tls13_client_recv_server_hello(&g_client, g_s_flight.sh_msg, TLS13_SH_MSG_LEN) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.ee_aad, g_s_flight.ee_enc, g_s_flight.ee_enc_len) != TLS13_OK) {
    FAIL_MSG("hard_h2_setup");
  }
  rc = tls13_client_recv_handshake_record(&g_client, g_s_flight.cert_aad,
                                          g_s_flight.cert_enc, g_s_flight.cert_enc_len);
  if (rc != TLS13_ERR_PEER_PK_MISMATCH ||
      g_client.state != TLS13_ST_ERROR ||
      !check_all_secrets_zeroized(&g_client)) {
    FAIL_MSG("hard_h2_wrong_srv_pk");
  }
  kat_sha256_update_i32(&g_summary, rc);

  /* (h3) mTLS server unpinned client cert fails closed */
  if (tls13_conn_init(&g_client, TLS13_ROLE_CLIENT, 0U) != TLS13_OK ||
      tls13_conn_pin_peer_pk(&g_client, g_srv_pk) != TLS13_OK ||
      tls13_conn_init(&g_server, TLS13_ROLE_SERVER, 1U) != TLS13_OK ||
      tls13_client_start(&g_client, cli_rand, cli_ec, d, z, g_ch_msg) != TLS13_OK ||
      tls13_server_recv_client_hello(&g_server, g_ch_msg, TLS13_CH_MSG_LEN,
                                     srv_rand, srv_ec, m,
                                     g_srv_pk, g_srv_sk, srv_rnd, &g_s_flight) != TLS13_OK ||
      tls13_client_recv_server_hello(&g_client, g_s_flight.sh_msg, TLS13_SH_MSG_LEN) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.ee_aad, g_s_flight.ee_enc, g_s_flight.ee_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cr_aad, g_s_flight.cr_enc, g_s_flight.cr_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cert_aad, g_s_flight.cert_enc, g_s_flight.cert_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cv_aad, g_s_flight.cv_enc, g_s_flight.cv_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.sf_aad, g_s_flight.sf_enc, g_s_flight.sf_enc_len) != TLS13_OK ||
      tls13_client_finish(&g_client, g_cli_pk, g_cli_sk, cli_rnd, &g_c_flight) != TLS13_OK) {
    FAIL_MSG("hard_h3_setup");
  }
  rc = tls13_server_recv_client_record(&g_server, g_c_flight.cert_aad,
                                       g_c_flight.cert_enc, g_c_flight.cert_enc_len);
  if (rc != TLS13_ERR_PEER_PK_MISMATCH ||
      g_server.state != TLS13_ST_ERROR ||
      !check_all_secrets_zeroized(&g_server)) {
    FAIL_MSG("hard_h3_unpinned_mtls_server");
  }
  kat_sha256_update_i32(&g_summary, rc);

  /* (h5) Forged client CV signature & (h6) Forged client Finished MAC */
  if (tls13_conn_init(&g_client, TLS13_ROLE_CLIENT, 0U) != TLS13_OK ||
      tls13_conn_pin_peer_pk(&g_client, g_srv_pk) != TLS13_OK ||
      tls13_conn_init(&g_server, TLS13_ROLE_SERVER, 1U) != TLS13_OK ||
      tls13_conn_pin_peer_pk(&g_server, g_cli_pk) != TLS13_OK ||
      tls13_client_start(&g_client, cli_rand, cli_ec, d, z, g_ch_msg) != TLS13_OK ||
      tls13_server_recv_client_hello(&g_server, g_ch_msg, TLS13_CH_MSG_LEN,
                                     srv_rand, srv_ec, m,
                                     g_srv_pk, g_srv_sk, srv_rnd, &g_s_flight) != TLS13_OK ||
      tls13_client_recv_server_hello(&g_client, g_s_flight.sh_msg, TLS13_SH_MSG_LEN) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.ee_aad, g_s_flight.ee_enc, g_s_flight.ee_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cr_aad, g_s_flight.cr_enc, g_s_flight.cr_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cert_aad, g_s_flight.cert_enc, g_s_flight.cert_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.cv_aad, g_s_flight.cv_enc, g_s_flight.cv_enc_len) != TLS13_OK ||
      tls13_client_recv_handshake_record(&g_client, g_s_flight.sf_aad, g_s_flight.sf_enc, g_s_flight.sf_enc_len) != TLS13_OK ||
      tls13_client_finish(&g_client, g_cli_pk, g_cli_sk, cli_rnd, &g_c_flight) != TLS13_OK ||
      tls13_server_recv_client_record(&g_server, g_c_flight.cert_aad, g_c_flight.cert_enc, g_c_flight.cert_enc_len) != TLS13_OK) {
    FAIL_MSG("hard_h5_setup");
  }
  g_tmp_conn = g_server;
  rogue_tx = g_tmp_conn.hs_rx_aead;
  if (tls13_record_unprotect(&rogue_tx, g_c_flight.cv_aad, g_c_flight.cv_enc,
                             g_c_flight.cv_enc_len, bad_cv, &pt_len, &ctype) != 0 ||
      pt_len != TLS13_CV_MSG_LEN) {
    FAIL_MSG("hard_h5_unprotect");
  }
  bad_cv[8] ^= 0x01U;
  rogue_tx = g_tmp_conn.hs_rx_aead;
  if (tls13_record_protect(&rogue_tx, bad_cv, TLS13_CV_MSG_LEN,
                           TLS13_CT_HANDSHAKE, 0U, aad, enc, &enc_len) != 0) {
    FAIL_MSG("hard_h5_protect");
  }
  rc = tls13_server_recv_client_record(&g_tmp_conn, aad, enc, enc_len);
  if (rc != TLS13_ERR_BAD_SIGNATURE ||
      g_tmp_conn.state != TLS13_ST_ERROR ||
      !check_all_secrets_zeroized(&g_tmp_conn)) {
    FAIL_MSG("hard_h5_forged_cli_cv");
  }
  kat_sha256_update_i32(&g_summary, rc);

  if (tls13_server_recv_client_record(&g_server, g_c_flight.cv_aad, g_c_flight.cv_enc, g_c_flight.cv_enc_len) != TLS13_OK) {
    FAIL_MSG("hard_h6_cv");
  }
  tls13_encode_finished(g_c_flight.client_verify_data, bad_fin);
  bad_fin[4] ^= 0x01U;
  rogue_tx = g_server.hs_rx_aead;
  if (tls13_record_protect(&rogue_tx, bad_fin, TLS13_FINISHED_MSG_LEN,
                           TLS13_CT_HANDSHAKE, 0U, aad, enc, &enc_len) != 0) {
    FAIL_MSG("hard_h6_protect");
  }
  rc = tls13_server_recv_client_record(&g_server, aad, enc, enc_len);
  if (rc != TLS13_ERR_BAD_FINISHED ||
      g_server.state != TLS13_ST_ERROR ||
      !check_all_secrets_zeroized(&g_server)) {
    FAIL_MSG("hard_h6_forged_cli_fin");
  }
  kat_sha256_update_i32(&g_summary, rc);

  /* (h7) RX KeyUpdate 16-cap exhaustion fails closed */
  g_client = g_sa_client;
  g_server = g_sa_server;
  for (i = 0U; i < TLS13_MAX_KEY_UPDATES; i++) {
    if (tls13_send_key_update(&g_client, TLS13_KEY_UPDATE_NOT_REQUESTED,
                              aad, enc, &enc_len) != TLS13_OK ||
        tls13_app_recv(&g_server, aad, enc, enc_len,
                       &ctype, g_app_pt, &pt_len, &ku_req) != TLS13_OK ||
        g_server.key_updates_rx != (uint8_t)(i + 1U)) {
      FAIL_MSG("hard_h7_iter");
    }
  }
  tls13_encode_hs_hdr(TLS13_HS_KEY_UPDATE, 1U, ku_bad);
  ku_bad[4] = TLS13_KEY_UPDATE_NOT_REQUESTED;
  rogue_tx = g_client.app_tx_aead;
  if (tls13_record_protect(&rogue_tx, ku_bad, TLS13_KEY_UPDATE_MSG_LEN,
                           TLS13_CT_HANDSHAKE, 0U, aad, enc, &enc_len) != 0) {
    FAIL_MSG("hard_h7_protect17");
  }
  rc = tls13_app_recv(&g_server, aad, enc, enc_len,
                      &ctype, g_app_pt, &pt_len, &ku_req);
  if (rc != TLS13_ERR_KEY_UPDATE_LIMIT ||
      g_server.state != TLS13_ST_ERROR ||
      !check_all_secrets_zeroized(&g_server)) {
    FAIL_MSG("hard_h7_rx_cap_abort");
  }
  kat_sha256_update_i32(&g_summary, rc);

  /* (h8) Malformed post-handshake KeyUpdate fails closed (catches mut_app_recv_ku_fail_open) */
  g_client = g_sa_client;
  g_server = g_sa_server;
  tls13_encode_hs_hdr(TLS13_HS_KEY_UPDATE, 1U, ku_bad);
  ku_bad[4] = 2U;
  rogue_tx = g_client.app_tx_aead;
  if (tls13_record_protect(&rogue_tx, ku_bad, TLS13_KEY_UPDATE_MSG_LEN,
                           TLS13_CT_HANDSHAKE, 0U, aad, enc, &enc_len) != 0) {
    FAIL_MSG("hard_h8_protect");
  }
  rc = tls13_app_recv(&g_server, aad, enc, enc_len,
                      &ctype, g_app_pt, &pt_len, &ku_req);
  if (rc != TLS13_ERR_DECODE ||
      g_server.state != TLS13_ST_ERROR ||
      g_server.last_alert != TLS13_ALERT_ILLEGAL_PARAMETER ||
      !check_all_secrets_zeroized(&g_server)) {
    FAIL_MSG("hard_h8_bad_ku_abort");
  }
  kat_sha256_update_i32(&g_summary, rc);

  /* (h9) Invalid alert level rejected + fatal close_notify aborts */
  al_buf[0] = 0U; al_buf[1] = TLS13_ALERT_CLOSE_NOTIFY;
  if (tls13_decode_alert(al_buf, TLS13_ALERT_LEN, &al_lvl, &al_desc) != TLS13_ERR_DECODE) {
    FAIL_MSG("hard_h9_lvl0");
  }
  al_buf[0] = 3U; al_buf[1] = TLS13_ALERT_CLOSE_NOTIFY;
  if (tls13_decode_alert(al_buf, TLS13_ALERT_LEN, &al_lvl, &al_desc) != TLS13_ERR_DECODE) {
    FAIL_MSG("hard_h9_lvl3");
  }
  g_client = g_sa_client;
  g_server = g_sa_server;
  tls13_encode_alert(TLS13_ALERT_FATAL, TLS13_ALERT_CLOSE_NOTIFY, al_buf);
  rogue_tx = g_client.app_tx_aead;
  if (tls13_record_protect(&rogue_tx, al_buf, TLS13_ALERT_LEN,
                           TLS13_CT_ALERT, 0U, aad, enc, &enc_len) != 0) {
    FAIL_MSG("hard_h9_protect");
  }
  rc = tls13_app_recv(&g_server, aad, enc, enc_len,
                      &ctype, g_app_pt, &pt_len, &ku_req);
  if (rc != TLS13_ERR_ALERT_RECEIVED ||
      g_server.state != TLS13_ST_ERROR ||
      g_server.last_alert != TLS13_ALERT_CLOSE_NOTIFY ||
      !check_all_secrets_zeroized(&g_server)) {
    FAIL_MSG("hard_h9_fatal_cn");
  }
  kat_sha256_update_i32(&g_summary, rc);

  /* (h10) Encrypted handshake TLS13_CT_ALERT decoded as TLS13_ERR_ALERT_RECEIVED */
  if (setup_sa_through_ee() != 0) {
    FAIL_MSG("hard_h10_setup");
  }
  tls13_encode_alert(TLS13_ALERT_FATAL, TLS13_ALERT_ILLEGAL_PARAMETER, al_buf);
  rogue_tx = g_client.hs_rx_aead;
  if (tls13_record_protect(&rogue_tx, al_buf, TLS13_ALERT_LEN,
                           TLS13_CT_ALERT, 0U, aad, enc, &enc_len) != 0) {
    FAIL_MSG("hard_h10_protect");
  }
  rc = tls13_client_recv_handshake_record(&g_client, aad, enc, enc_len);
  if (rc != TLS13_ERR_ALERT_RECEIVED ||
      g_client.state != TLS13_ST_ERROR ||
      g_client.last_alert != TLS13_ALERT_ILLEGAL_PARAMETER ||
      !check_all_secrets_zeroized(&g_client)) {
    FAIL_MSG("hard_h10_hs_alert");
  }
  kat_sha256_update_i32(&g_summary, rc);

  /* (h11) Oversized records emit TLS13_ALERT_RECORD_OVERFLOW */
  if (setup_sa_through_ee() != 0) {
    FAIL_MSG("hard_h11_setup");
  }
  memset(aad, 0, sizeof(aad));
  rc = tls13_client_recv_handshake_record(&g_client, aad, enc, TLS13_MAX_HS_RECORD_LEN + 1U);
  if (rc != TLS13_ERR_DECODE ||
      g_client.state != TLS13_ST_ERROR ||
      g_client.last_alert != TLS13_ALERT_RECORD_OVERFLOW ||
      !check_all_secrets_zeroized(&g_client)) {
    FAIL_MSG("hard_h11_hs_overflow");
  }
  g_server = g_sa_server;
  rc = tls13_app_recv(&g_server, aad, enc, TLS13_MAX_APP_PAYLOAD_LEN + 2U + GCM_TAG_BYTES,
                      &ctype, g_app_pt, &pt_len, &ku_req);
  if (rc != TLS13_ERR_DECODE ||
      g_server.state != TLS13_ST_ERROR ||
      g_server.last_alert != TLS13_ALERT_RECORD_OVERFLOW ||
      !check_all_secrets_zeroized(&g_server)) {
    FAIL_MSG("hard_h11_app_overflow");
  }
  kat_sha256_update_i32(&g_summary, rc);
  return 0;
}

int main(void) {
  uint8_t xi_srv[32], xi_cli[32], xi_wrong[32];
  uint8_t digest[32];
  uint32_t i;

  kat_sha256_init(&g_summary);

  if (hex_decode(HEX_SRV_MLDSA_XI, xi_srv, 32U) != 0 ||
      hex_decode(HEX_CLI_MLDSA_XI, xi_cli, 32U) != 0 ||
      hex_decode(HEX_WRONG_CLI_XI, xi_wrong, 32U) != 0) {
    FAIL_MSG("keygen_hex");
  }
  if (mldsa87_keygen_internal(g_srv_pk, g_srv_sk, xi_srv) != 0 ||
      mldsa87_keygen_internal(g_cli_pk, g_cli_sk, xi_cli) != 0 ||
      mldsa87_keygen_internal(g_wrong_cli_pk, g_wrong_cli_sk, xi_wrong) != 0) {
    FAIL_MSG("mldsa87_keygen");
  }

  if (test_group1_wire_codecs() != 0) {
    return 1;
  }
  if (test_group2_downgrade_validation() != 0) {
    return 1;
  }
  if (test_group3_finished_key_update() != 0) {
    return 1;
  }
  if (test_group4_server_auth_handshake() != 0) {
    return 1;
  }
  if (test_group5_mtls_handshake() != 0) {
    return 1;
  }
  if (test_group6_state_machine_attacks() != 0) {
    return 1;
  }
  if (test_hardening_invariants() != 0) {
    return 1;
  }

  if (g_passed != 31U) {
    fprintf(stderr, "KAT COUNT MISMATCH: %u != 31\n", (unsigned)g_passed);
    return 1;
  }

  kat_sha256_final(&g_summary, digest);
  printf("KAT_SUMMARY_DIGEST=");
  for (i = 0U; i < 32U; i++) {
    printf("%02x", (unsigned)digest[i]);
  }
  printf("\nALL_KATS_PASSED (%u/31)\n", (unsigned)g_passed);
  return 0;
}
