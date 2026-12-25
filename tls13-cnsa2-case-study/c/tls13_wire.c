/*
 * tls13_wire.c -- Verified ISO C99 implementation of Layer 1:
 * RFC 8446 + RFC 10024 + draft-ietf-tls-mldsa + custom raw-key profile
 * (inspired by RFC 7250; not RFC 7250 wire-compliant) canonical wire
 * codecs, downgrade/HRR sentinel checks, CertificateVerify 146B input
 * builder, and Finished HMAC-SHA-384 computation.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero bitfields, zero signed-shift UB.
 */
#include "tls13_wire_spec.h"

/*@
  requires \valid_read(p + (0 .. 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == Tls13Be16{Pre}(p);
*/
static uint16_t tls13_load_be16(const uint8_t *p) {
  return (uint16_t)(((uint32_t)p[0] * 256U) + (uint32_t)p[1]);
}

/*@
  requires \valid(out + (0 .. 1));
  terminates \true;
  exits \false;
  assigns out[0 .. 1];
  ensures out[0] == (uint8_t)(v / 256);
  ensures out[1] == (uint8_t)(v % 256);
  ensures Tls13Be16{Here}(out) == v;
*/
static void tls13_store_be16(uint8_t *out, uint16_t v) {
  out[0] = (uint8_t)(v / 256U);
  out[1] = (uint8_t)(v % 256U);
}

/*@
  requires \valid_read(p + (0 .. 2));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == Tls13Be24{Pre}(p);
  ensures \result <= 0xFFFFFFU;
*/
static uint32_t tls13_load_be24(const uint8_t *p) {
  return ((uint32_t)p[0] * 65536U) +
         ((uint32_t)p[1] * 256U) +
         (uint32_t)p[2];
}

/*@
  requires v <= 0xFFFFFFU;
  requires \valid(out + (0 .. 2));
  terminates \true;
  exits \false;
  assigns out[0 .. 2];
  ensures out[0] == (uint8_t)((v / 65536) % 256);
  ensures out[1] == (uint8_t)((v / 256) % 256);
  ensures out[2] == (uint8_t)(v % 256);
  ensures Tls13Be24{Here}(out) == v;
*/
static void tls13_store_be24(uint8_t *out, uint32_t v) {
  out[0] = (uint8_t)((v / 65536U) % 256U);
  out[1] = (uint8_t)((v / 256U) % 256U);
  out[2] = (uint8_t)(v % 256U);
}

/*@
  requires len > 0 ==> \valid(dst + (0 .. len - 1));
  requires len > 0 ==> \valid_read(src + (0 .. len - 1));
  requires len > 0 ==> \separated(dst + (0 .. len - 1), src + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns dst[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> dst[i] == \at(src[i], Pre);
*/
static void tls13_copy_bytes(uint8_t *dst, const uint8_t *src, uint32_t len) {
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

void tls13_encode_hs_hdr(uint8_t msg_type,
                         uint32_t body_len,
                         uint8_t out[TLS13_HS_HDR_LEN]) {
  out[0] = msg_type;
  tls13_store_be24(out + 1, body_len);
}

int tls13_decode_hs_hdr(const uint8_t *buf,
                        uint32_t buf_len,
                        uint8_t *msg_type_out,
                        uint32_t *body_len_out) {
  if (buf_len < TLS13_HS_HDR_LEN) {
    *msg_type_out = 0U;
    *body_len_out = 0U;
    return TLS13_ERR_DECODE;
  }
  *msg_type_out = buf[0];
  *body_len_out = tls13_load_be24(buf + 1);
  return TLS13_OK;
}

/*@
  requires \valid(out + (0 .. TLS13_CH_MSG_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[38 .. 79];
  ensures out[38] == 0U;
  ensures Tls13Be16{Here}(out + 39) == 2 &&
          Tls13Be16{Here}(out + 41) == TLS13_CNSA2_CIPHER_SUITE;
  ensures out[43] == 1U && out[44] == 0U;
  ensures Tls13Be16{Here}(out + 45) == 1698;
  ensures Tls13Be16{Here}(out + 47) == TLS13_EXT_SUPPORTED_VERSIONS &&
          Tls13Be16{Here}(out + 49) == 3 &&
          out[51] == 2U &&
          Tls13Be16{Here}(out + 52) == TLS13_VERSION;
  ensures Tls13Be16{Here}(out + 54) == TLS13_EXT_SUPPORTED_GROUPS &&
          Tls13Be16{Here}(out + 56) == 4 &&
          Tls13Be16{Here}(out + 58) == 2 &&
          Tls13Be16{Here}(out + 60) == TLS13_CNSA2_GROUP_ID;
  ensures Tls13Be16{Here}(out + 62) == TLS13_EXT_SIGNATURE_ALGORITHMS &&
          Tls13Be16{Here}(out + 64) == 4 &&
          Tls13Be16{Here}(out + 66) == 2 &&
          Tls13Be16{Here}(out + 68) == TLS13_SIG_ALG_MLDSA87;
  ensures Tls13Be16{Here}(out + 70) == TLS13_EXT_KEY_SHARE &&
          Tls13Be16{Here}(out + 72) == 1671 &&
          Tls13Be16{Here}(out + 74) == 1669 &&
          Tls13Be16{Here}(out + 76) == TLS13_CNSA2_GROUP_ID &&
          Tls13Be16{Here}(out + 78) == HYBRID_CLIENT_SHARE_BYTES;
*/
static void tls13_write_ch_fixed_exts(uint8_t out[TLS13_CH_MSG_LEN]) {
  out[38] = 0x00U;
  out[39] = 0x00U;
  out[40] = 0x02U;
  out[41] = 0x13U;
  out[42] = 0x02U;
  out[43] = 0x01U;
  out[44] = 0x00U;
  out[45] = 0x06U;
  out[46] = 0xA2U;
  out[47] = 0x00U;
  out[48] = 0x2BU;
  out[49] = 0x00U;
  out[50] = 0x03U;
  out[51] = 0x02U;
  out[52] = 0x03U;
  out[53] = 0x04U;
  out[54] = 0x00U;
  out[55] = 0x0AU;
  out[56] = 0x00U;
  out[57] = 0x04U;
  out[58] = 0x00U;
  out[59] = 0x02U;
  out[60] = 0x11U;
  out[61] = 0xEDU;
  out[62] = 0x00U;
  out[63] = 0x0DU;
  out[64] = 0x00U;
  out[65] = 0x04U;
  out[66] = 0x00U;
  out[67] = 0x02U;
  out[68] = 0x09U;
  out[69] = 0x06U;
  out[70] = 0x00U;
  out[71] = 0x33U;
  out[72] = 0x06U;
  out[73] = 0x87U;
  out[74] = 0x06U;
  out[75] = 0x85U;
  out[76] = 0x11U;
  out[77] = 0xEDU;
  out[78] = 0x06U;
  out[79] = 0x81U;
}

/*@ ghost
/@
  requires \valid_read(out + (0 .. TLS13_CH_MSG_LEN - 1));
  requires out[0] == TLS13_HS_CLIENT_HELLO;
  requires Tls13Be24{Pre}(out + 1) == TLS13_CH_BODY_LEN;
  requires Tls13Be16{Pre}(out + 4) == TLS13_LEGACY_VERSION;
  requires out[38] == 0U;
  requires Tls13Be16{Pre}(out + 39) == 2 &&
           Tls13Be16{Pre}(out + 41) == TLS13_CNSA2_CIPHER_SUITE;
  requires out[43] == 1U && out[44] == 0U;
  requires Tls13Be16{Pre}(out + 45) == 1698;
  requires Tls13Be16{Pre}(out + 47) == TLS13_EXT_SUPPORTED_VERSIONS &&
           Tls13Be16{Pre}(out + 49) == 3 &&
           out[51] == 2U &&
           Tls13Be16{Pre}(out + 52) == TLS13_VERSION;
  requires Tls13Be16{Pre}(out + 54) == TLS13_EXT_SUPPORTED_GROUPS &&
           Tls13Be16{Pre}(out + 56) == 4 &&
           Tls13Be16{Pre}(out + 58) == 2 &&
           Tls13Be16{Pre}(out + 60) == TLS13_CNSA2_GROUP_ID;
  requires Tls13Be16{Pre}(out + 62) == TLS13_EXT_SIGNATURE_ALGORITHMS &&
           Tls13Be16{Pre}(out + 64) == 4 &&
           Tls13Be16{Pre}(out + 66) == 2 &&
           Tls13Be16{Pre}(out + 68) == TLS13_SIG_ALG_MLDSA87;
  requires Tls13Be16{Pre}(out + 70) == TLS13_EXT_KEY_SHARE &&
           Tls13Be16{Pre}(out + 72) == 1671 &&
           Tls13Be16{Pre}(out + 74) == 1669 &&
           Tls13Be16{Pre}(out + 76) == TLS13_CNSA2_GROUP_ID &&
           Tls13Be16{Pre}(out + 78) == HYBRID_CLIENT_SHARE_BYTES;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures Tls13ClientHelloValid{Here}(out, TLS13_CH_MSG_LEN);
@/
static void tls13_lemma_ch_valid(const uint8_t *out) {
  (void)out;
}
*/

/*@
  requires \valid(out + (0 .. TLS13_CH_MSG_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. 5];
  ensures out[0] == TLS13_HS_CLIENT_HELLO;
  ensures Tls13Be24{Here}(out + 1) == TLS13_CH_BODY_LEN;
  ensures Tls13Be16{Here}(out + 4) == TLS13_LEGACY_VERSION;
*/
static void tls13_write_ch_hdr(uint8_t out[TLS13_CH_MSG_LEN]) {
  out[0] = TLS13_HS_CLIENT_HELLO;
  out[1] = 0x00U;
  out[2] = 0x06U;
  out[3] = 0xCDU;
  out[4] = 0x03U;
  out[5] = 0x03U;
}

void tls13_encode_client_hello(const uint8_t client_random[TLS13_RANDOM_LEN],
                               const uint8_t client_share[HYBRID_CLIENT_SHARE_BYTES],
                               uint8_t out[TLS13_CH_MSG_LEN]) {
  tls13_write_ch_hdr(out);
  tls13_copy_bytes(out + 6, client_random, TLS13_RANDOM_LEN);
  tls13_write_ch_fixed_exts(out);
  tls13_copy_bytes(out + 80, client_share, HYBRID_CLIENT_SHARE_BYTES);
  //@ ghost tls13_lemma_ch_valid(out);
}

int tls13_decode_client_hello(const uint8_t *msg,
                              uint32_t msg_len,
                              uint8_t client_random_out[TLS13_RANDOM_LEN],
                              uint8_t client_share_out[HYBRID_CLIENT_SHARE_BYTES]) {
  uint8_t msg_type;
  uint32_t body_len;
  uint16_t u16;

  if (msg_len != TLS13_CH_MSG_LEN) {
    return TLS13_ERR_DECODE;
  }
  if (tls13_decode_hs_hdr(msg, msg_len, &msg_type, &body_len) != TLS13_OK ||
      msg_type != TLS13_HS_CLIENT_HELLO ||
      body_len != TLS13_CH_BODY_LEN) {
    return TLS13_ERR_DECODE;
  }
  if (tls13_load_be16(msg + 4) != (uint16_t)TLS13_LEGACY_VERSION) {
    return TLS13_ERR_UNSUPPORTED_VERSION;
  }
  if (msg[38] != 0U) {
    return TLS13_ERR_DECODE;
  }
  if (tls13_load_be16(msg + 39) != 2U) {
    return TLS13_ERR_DECODE;
  }
  if (tls13_load_be16(msg + 41) != (uint16_t)TLS13_CNSA2_CIPHER_SUITE) {
    return TLS13_ERR_UNSUPPORTED_CIPHER;
  }
  if (msg[43] != 1U || msg[44] != 0U) {
    return TLS13_ERR_DECODE;
  }
  if (tls13_load_be16(msg + 45) != 1698U) {
    return TLS13_ERR_DECODE;
  }

  /* Ext 1: supported_versions (msg[47..53]) */
  if (tls13_load_be16(msg + 47) != (uint16_t)TLS13_EXT_SUPPORTED_VERSIONS ||
      tls13_load_be16(msg + 49) != 3U ||
      msg[51] != 2U) {
    return TLS13_ERR_DECODE;
  }
  u16 = tls13_load_be16(msg + 52);
  if (u16 != (uint16_t)TLS13_VERSION) {
    return TLS13_ERR_UNSUPPORTED_VERSION;
  }

  /* Ext 2: supported_groups (msg[54..61]) */
  if (tls13_load_be16(msg + 54) != (uint16_t)TLS13_EXT_SUPPORTED_GROUPS ||
      tls13_load_be16(msg + 56) != 4U ||
      tls13_load_be16(msg + 58) != 2U) {
    return TLS13_ERR_DECODE;
  }
  u16 = tls13_load_be16(msg + 60);
  if (u16 != (uint16_t)TLS13_CNSA2_GROUP_ID) {
    return TLS13_ERR_UNSUPPORTED_GROUP;
  }

  /* Ext 3: signature_algorithms (msg[62..69]) */
  if (tls13_load_be16(msg + 62) != (uint16_t)TLS13_EXT_SIGNATURE_ALGORITHMS ||
      tls13_load_be16(msg + 64) != 4U ||
      tls13_load_be16(msg + 66) != 2U) {
    return TLS13_ERR_DECODE;
  }
  u16 = tls13_load_be16(msg + 68);
  if (u16 != (uint16_t)TLS13_SIG_ALG_MLDSA87) {
    return TLS13_ERR_UNSUPPORTED_SIGALG;
  }

  /* Ext 4: key_share (msg[70..1744]) */
  if (tls13_load_be16(msg + 70) != (uint16_t)TLS13_EXT_KEY_SHARE ||
      tls13_load_be16(msg + 72) != 1671U ||
      tls13_load_be16(msg + 74) != 1669U) {
    return TLS13_ERR_DECODE;
  }
  u16 = tls13_load_be16(msg + 76);
  if (u16 != (uint16_t)TLS13_CNSA2_GROUP_ID) {
    return TLS13_ERR_UNSUPPORTED_GROUP;
  }
  if (tls13_load_be16(msg + 78) != (uint16_t)HYBRID_CLIENT_SHARE_BYTES) {
    return TLS13_ERR_DECODE;
  }

  tls13_copy_bytes(client_random_out, msg + 6, TLS13_RANDOM_LEN);
  tls13_copy_bytes(client_share_out, msg + 80, HYBRID_CLIENT_SHARE_BYTES);
  return TLS13_OK;
}

int tls13_check_server_random(const uint8_t server_random[TLS13_RANDOM_LEN]) {
  const uint8_t k_hrr_random[TLS13_RANDOM_LEN] = TLS13_HRR_RANDOM_INIT;
  const uint8_t k_downgrade_tls12[TLS13_DOWNGRADE_SENTINEL_LEN] =
    TLS13_DOWNGRADE_TLS12_INIT;
  const uint8_t k_downgrade_tls11[TLS13_DOWNGRADE_SENTINEL_LEN] =
    TLS13_DOWNGRADE_TLS11_INIT;

  if (aes256_ct_memeq(server_random, k_hrr_random, TLS13_RANDOM_LEN) == 1) {
    return TLS13_ERR_HRR_REJECTED;
  }
  if (aes256_ct_memeq(server_random + 24, k_downgrade_tls12,
                      TLS13_DOWNGRADE_SENTINEL_LEN) == 1) {
    return TLS13_ERR_DOWNGRADE;
  }
  if (aes256_ct_memeq(server_random + 24, k_downgrade_tls11,
                      TLS13_DOWNGRADE_SENTINEL_LEN) == 1) {
    return TLS13_ERR_DOWNGRADE;
  }
  return TLS13_OK;
}

/*@ ghost
/@
  requires \valid_read(a + (0 .. TLS13_RANDOM_LEN - 1));
  requires \valid_read(b + (0 .. TLS13_RANDOM_LEN - 1));
  requires \forall integer i; 0 <= i < TLS13_RANDOM_LEN ==> b[i] == a[i];
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures !Tls13IsHrrRandom{Pre}(a) ==> !Tls13IsHrrRandom{Here}(b);
  ensures !Tls13HasDowngradeTls12{Pre}(a) ==> !Tls13HasDowngradeTls12{Here}(b);
  ensures !Tls13HasDowngradeTls11{Pre}(a) ==> !Tls13HasDowngradeTls11{Here}(b);
  ensures Tls13ServerRandomValid{Pre}(a) ==> Tls13ServerRandomValid{Here}(b);
@/
static void tls13_lemma_server_random_eq(const uint8_t *a, const uint8_t *b) {
  (void)a;
  (void)b;
}

/@
  requires \valid_read(out + (0 .. TLS13_SH_MSG_LEN - 1));
  requires out[0] == TLS13_HS_SERVER_HELLO;
  requires Tls13Be24{Pre}(out + 1) == TLS13_SH_BODY_LEN;
  requires Tls13Be16{Pre}(out + 4) == TLS13_LEGACY_VERSION;
  requires out[38] == 0U;
  requires Tls13Be16{Pre}(out + 39) == TLS13_CNSA2_CIPHER_SUITE;
  requires out[41] == 0U;
  requires Tls13Be16{Pre}(out + 42) == 1679;
  requires Tls13Be16{Pre}(out + 44) == TLS13_EXT_SUPPORTED_VERSIONS &&
           Tls13Be16{Pre}(out + 46) == 2 &&
           Tls13Be16{Pre}(out + 48) == TLS13_VERSION;
  requires Tls13Be16{Pre}(out + 50) == TLS13_EXT_KEY_SHARE &&
           Tls13Be16{Pre}(out + 52) == 1669 &&
           Tls13Be16{Pre}(out + 54) == TLS13_CNSA2_GROUP_ID &&
           Tls13Be16{Pre}(out + 56) == HYBRID_SERVER_SHARE_BYTES;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures Tls13ServerRandomValid{Pre}(out + 6) ==>
    Tls13ServerHelloValid{Here}(out, TLS13_SH_MSG_LEN);
@/
static void tls13_lemma_sh_valid(const uint8_t *out) {
  (void)out;
}
*/

/*@
  requires \valid(out + (0 .. TLS13_SH_MSG_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[38 .. 57];
  ensures out[38] == 0U;
  ensures Tls13Be16{Here}(out + 39) == TLS13_CNSA2_CIPHER_SUITE;
  ensures out[41] == 0U;
  ensures Tls13Be16{Here}(out + 42) == 1679;
  ensures Tls13Be16{Here}(out + 44) == TLS13_EXT_SUPPORTED_VERSIONS &&
          Tls13Be16{Here}(out + 46) == 2 &&
          Tls13Be16{Here}(out + 48) == TLS13_VERSION;
  ensures Tls13Be16{Here}(out + 50) == TLS13_EXT_KEY_SHARE &&
          Tls13Be16{Here}(out + 52) == 1669 &&
          Tls13Be16{Here}(out + 54) == TLS13_CNSA2_GROUP_ID &&
          Tls13Be16{Here}(out + 56) == HYBRID_SERVER_SHARE_BYTES;
*/
static void tls13_write_sh_fixed_exts(uint8_t out[TLS13_SH_MSG_LEN]) {
  out[38] = 0x00U;
  out[39] = 0x13U;
  out[40] = 0x02U;
  out[41] = 0x00U;
  out[42] = 0x06U;
  out[43] = 0x8FU;
  out[44] = 0x00U;
  out[45] = 0x2BU;
  out[46] = 0x00U;
  out[47] = 0x02U;
  out[48] = 0x03U;
  out[49] = 0x04U;
  out[50] = 0x00U;
  out[51] = 0x33U;
  out[52] = 0x06U;
  out[53] = 0x85U;
  out[54] = 0x11U;
  out[55] = 0xEDU;
  out[56] = 0x06U;
  out[57] = 0x81U;
}

/*@
  requires \valid(out + (0 .. TLS13_SH_MSG_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. 5];
  ensures out[0] == TLS13_HS_SERVER_HELLO;
  ensures Tls13Be24{Here}(out + 1) == TLS13_SH_BODY_LEN;
  ensures Tls13Be16{Here}(out + 4) == TLS13_LEGACY_VERSION;
*/
static void tls13_write_sh_hdr(uint8_t out[TLS13_SH_MSG_LEN]) {
  out[0] = TLS13_HS_SERVER_HELLO;
  out[1] = 0x00U;
  out[2] = 0x06U;
  out[3] = 0xB7U;
  out[4] = 0x03U;
  out[5] = 0x03U;
}

void tls13_encode_server_hello(const uint8_t server_random[TLS13_RANDOM_LEN],
                               const uint8_t server_share[HYBRID_SERVER_SHARE_BYTES],
                               uint8_t out[TLS13_SH_MSG_LEN]) {
  tls13_write_sh_hdr(out);
  tls13_copy_bytes(out + 6, server_random, TLS13_RANDOM_LEN);
  tls13_write_sh_fixed_exts(out);
  tls13_copy_bytes(out + 58, server_share, HYBRID_SERVER_SHARE_BYTES);
  //@ ghost tls13_lemma_server_random_eq(server_random, out + 6);
  //@ ghost tls13_lemma_sh_valid(out);
}

int tls13_decode_server_hello(const uint8_t *msg,
                              uint32_t msg_len,
                              uint8_t server_random_out[TLS13_RANDOM_LEN],
                              uint8_t server_share_out[HYBRID_SERVER_SHARE_BYTES]) {
  uint8_t msg_type;
  uint32_t body_len;
  int rc_rand;
  uint16_t u16;

  if (msg_len != TLS13_SH_MSG_LEN) {
    return TLS13_ERR_DECODE;
  }
  if (tls13_decode_hs_hdr(msg, msg_len, &msg_type, &body_len) != TLS13_OK ||
      msg_type != TLS13_HS_SERVER_HELLO ||
      body_len != TLS13_SH_BODY_LEN) {
    return TLS13_ERR_DECODE;
  }
  if (tls13_load_be16(msg + 4) != (uint16_t)TLS13_LEGACY_VERSION) {
    return TLS13_ERR_UNSUPPORTED_VERSION;
  }
  rc_rand = tls13_check_server_random(msg + 6);
  if (rc_rand != TLS13_OK) {
    return rc_rand;
  }
  if (msg[38] != 0U) {
    return TLS13_ERR_DECODE;
  }
  if (tls13_load_be16(msg + 39) != (uint16_t)TLS13_CNSA2_CIPHER_SUITE) {
    return TLS13_ERR_UNSUPPORTED_CIPHER;
  }
  if (msg[41] != 0U) {
    return TLS13_ERR_DECODE;
  }
  if (tls13_load_be16(msg + 42) != 1679U) {
    return TLS13_ERR_DECODE;
  }

  /* Ext 1: supported_versions (msg[44..49]) */
  if (tls13_load_be16(msg + 44) != (uint16_t)TLS13_EXT_SUPPORTED_VERSIONS ||
      tls13_load_be16(msg + 46) != 2U) {
    return TLS13_ERR_DECODE;
  }
  u16 = tls13_load_be16(msg + 48);
  if (u16 != (uint16_t)TLS13_VERSION) {
    return TLS13_ERR_UNSUPPORTED_VERSION;
  }

  /* Ext 2: key_share (msg[50..1722]) */
  if (tls13_load_be16(msg + 50) != (uint16_t)TLS13_EXT_KEY_SHARE ||
      tls13_load_be16(msg + 52) != 1669U) {
    return TLS13_ERR_DECODE;
  }
  u16 = tls13_load_be16(msg + 54);
  if (u16 != (uint16_t)TLS13_CNSA2_GROUP_ID) {
    return TLS13_ERR_UNSUPPORTED_GROUP;
  }
  if (tls13_load_be16(msg + 56) != (uint16_t)HYBRID_SERVER_SHARE_BYTES) {
    return TLS13_ERR_DECODE;
  }

  tls13_copy_bytes(server_random_out, msg + 6, TLS13_RANDOM_LEN);
  /*@ assert \forall integer i; 0 <= i < TLS13_RANDOM_LEN ==>
        server_random_out[i] == \at((msg + 6)[i], Pre); */
  /*@ assert \forall integer i; 0 <= i < TLS13_DOWNGRADE_SENTINEL_LEN ==>
        server_random_out[24 + i] == \at((msg + 6)[24 + i], Pre); */
  /*@ assert !Tls13IsHrrRandom{Here}(server_random_out); */
  /*@ assert !Tls13HasDowngradeTls12{Here}(server_random_out); */
  /*@ assert !Tls13HasDowngradeTls11{Here}(server_random_out); */
  tls13_copy_bytes(server_share_out, msg + 58, HYBRID_SERVER_SHARE_BYTES);
  return TLS13_OK;
}

void tls13_encode_encrypted_extensions(uint8_t out[TLS13_EE_MSG_LEN]) {
  tls13_encode_hs_hdr(TLS13_HS_ENCRYPTED_EXTENSIONS, TLS13_EE_BODY_LEN, out);
  out[4] = 0U;
  out[5] = 0U;
}

int tls13_decode_encrypted_extensions(const uint8_t *msg, uint32_t msg_len) {
  if (msg_len != TLS13_EE_MSG_LEN) {
    return TLS13_ERR_DECODE;
  }
  if (msg[0] != TLS13_HS_ENCRYPTED_EXTENSIONS ||
      msg[1] != 0U || msg[2] != 0U || msg[3] != 2U ||
      msg[4] != 0U || msg[5] != 0U) {
    return TLS13_ERR_DECODE;
  }
  return TLS13_OK;
}

void tls13_encode_certificate_request(uint8_t out[TLS13_CR_MSG_LEN]) {
  tls13_encode_hs_hdr(TLS13_HS_CERTIFICATE_REQUEST, TLS13_CR_BODY_LEN, out);
  out[4] = 0U;
  tls13_store_be16(out + 5, 8U);
  tls13_store_be16(out + 7, (uint16_t)TLS13_EXT_SIGNATURE_ALGORITHMS);
  tls13_store_be16(out + 9, 4U);
  tls13_store_be16(out + 11, 2U);
  tls13_store_be16(out + 13, (uint16_t)TLS13_SIG_ALG_MLDSA87);
}

int tls13_decode_certificate_request(const uint8_t *msg, uint32_t msg_len) {
  uint8_t msg_type;
  uint32_t body_len;

  if (msg_len != TLS13_CR_MSG_LEN) {
    return TLS13_ERR_DECODE;
  }
  if (tls13_decode_hs_hdr(msg, msg_len, &msg_type, &body_len) != TLS13_OK ||
      msg_type != TLS13_HS_CERTIFICATE_REQUEST ||
      body_len != TLS13_CR_BODY_LEN) {
    return TLS13_ERR_DECODE;
  }
  if (msg[4] != 0U ||
      tls13_load_be16(msg + 5) != 8U ||
      tls13_load_be16(msg + 7) != (uint16_t)TLS13_EXT_SIGNATURE_ALGORITHMS ||
      tls13_load_be16(msg + 9) != 4U ||
      tls13_load_be16(msg + 11) != 2U) {
    return TLS13_ERR_DECODE;
  }
  if (tls13_load_be16(msg + 13) != (uint16_t)TLS13_SIG_ALG_MLDSA87) {
    return TLS13_ERR_UNSUPPORTED_SIGALG;
  }
  return TLS13_OK;
}

void tls13_encode_certificate(const uint8_t pk[MLDSA_PK_BYTES],
                              uint8_t out[TLS13_CERT_MSG_LEN]) {
  tls13_encode_hs_hdr(TLS13_HS_CERTIFICATE, TLS13_CERT_BODY_LEN, out);
  out[4] = 0U;
  tls13_store_be24(out + 5, 2597U);
  tls13_store_be24(out + 8, (uint32_t)MLDSA_PK_BYTES);
  tls13_copy_bytes(out + 11, pk, (uint32_t)MLDSA_PK_BYTES);
  out[2603] = 0U;
  out[2604] = 0U;
}

int tls13_decode_certificate(const uint8_t *msg,
                             uint32_t msg_len,
                             uint8_t pk_out[MLDSA_PK_BYTES]) {
  uint8_t msg_type;
  uint32_t body_len;

  if (msg_len != TLS13_CERT_MSG_LEN) {
    return TLS13_ERR_DECODE;
  }
  if (tls13_decode_hs_hdr(msg, msg_len, &msg_type, &body_len) != TLS13_OK ||
      msg_type != TLS13_HS_CERTIFICATE ||
      body_len != TLS13_CERT_BODY_LEN) {
    return TLS13_ERR_DECODE;
  }
  if (msg[4] != 0U ||
      tls13_load_be24(msg + 5) != 2597U ||
      tls13_load_be24(msg + 8) != (uint32_t)MLDSA_PK_BYTES ||
      msg[2603] != 0U ||
      msg[2604] != 0U) {
    return TLS13_ERR_DECODE;
  }
  tls13_copy_bytes(pk_out, msg + 11, (uint32_t)MLDSA_PK_BYTES);
  return TLS13_OK;
}

void tls13_build_cv_input(uint8_t is_server,
                          const uint8_t transcript_hash[TLS13_SHA384_HASH_LEN],
                          uint8_t out[TLS13_CV_INPUT_LEN]) {
  const uint8_t k_server_ctx[TLS13_CV_CONTEXT_LEN] =
    TLS13_CV_SERVER_CONTEXT_INIT;
  const uint8_t k_client_ctx[TLS13_CV_CONTEXT_LEN] =
    TLS13_CV_CLIENT_CONTEXT_INIT;
  const uint8_t *ctx;
  uint32_t i;

  /*@
    loop invariant 0 <= i <= TLS13_CV_PAD_LEN;
    loop invariant \forall integer k; 0 <= k < i ==> out[k] == 0x20U;
    loop assigns i, out[0 .. TLS13_CV_PAD_LEN - 1];
    loop variant TLS13_CV_PAD_LEN - i;
  */
  for (i = 0U; i < TLS13_CV_PAD_LEN; i++) {
    out[i] = 0x20U;
  }

  ctx = (is_server != 0U) ? k_server_ctx : k_client_ctx;
  /*@
    loop invariant 0 <= i <= TLS13_CV_CONTEXT_LEN;
    loop invariant \forall integer k; 0 <= k < i ==>
      out[64 + k] == Tls13CvContextByte(is_server, k);
    loop assigns i, out[64 .. 96];
    loop variant TLS13_CV_CONTEXT_LEN - i;
  */
  for (i = 0U; i < TLS13_CV_CONTEXT_LEN; i++) {
    out[TLS13_CV_PAD_LEN + i] = ctx[i];
  }
  /*@ assert out[64 + 9] == Tls13CvContextByte(is_server, 9) &&
             out[64 + 10] == Tls13CvContextByte(is_server, 10) &&
             out[64 + 11] == Tls13CvContextByte(is_server, 11) &&
             out[64 + 12] == Tls13CvContextByte(is_server, 12) &&
             out[64 + 13] == Tls13CvContextByte(is_server, 13) &&
             out[64 + 14] == Tls13CvContextByte(is_server, 14); */

  out[97] = 0x00U;
  tls13_copy_bytes(out + 98, transcript_hash, TLS13_SHA384_HASH_LEN);
}

void tls13_encode_certificate_verify(const uint8_t sig[MLDSA_SIG_BYTES],
                                     uint8_t out[TLS13_CV_MSG_LEN]) {
  tls13_encode_hs_hdr(TLS13_HS_CERTIFICATE_VERIFY, TLS13_CV_BODY_LEN, out);
  tls13_store_be16(out + 4, (uint16_t)TLS13_SIG_ALG_MLDSA87);
  tls13_store_be16(out + 6, (uint16_t)MLDSA_SIG_BYTES);
  tls13_copy_bytes(out + 8, sig, (uint32_t)MLDSA_SIG_BYTES);
}

int tls13_decode_certificate_verify(const uint8_t *msg,
                                    uint32_t msg_len,
                                    uint8_t sig_out[MLDSA_SIG_BYTES]) {
  uint8_t msg_type;
  uint32_t body_len;

  if (msg_len != TLS13_CV_MSG_LEN) {
    return TLS13_ERR_DECODE;
  }
  if (tls13_decode_hs_hdr(msg, msg_len, &msg_type, &body_len) != TLS13_OK ||
      msg_type != TLS13_HS_CERTIFICATE_VERIFY ||
      body_len != TLS13_CV_BODY_LEN) {
    return TLS13_ERR_DECODE;
  }
  if (tls13_load_be16(msg + 4) != (uint16_t)TLS13_SIG_ALG_MLDSA87) {
    return TLS13_ERR_UNSUPPORTED_SIGALG;
  }
  if (tls13_load_be16(msg + 6) != (uint16_t)MLDSA_SIG_BYTES) {
    return TLS13_ERR_DECODE;
  }
  tls13_copy_bytes(sig_out, msg + 8, (uint32_t)MLDSA_SIG_BYTES);
  return TLS13_OK;
}

void tls13_compute_finished(const uint8_t base_key[TLS13_SHA384_HASH_LEN],
                            const uint8_t transcript_hash[TLS13_SHA384_HASH_LEN],
                            uint8_t verify_data_out[TLS13_FINISHED_LEN]) {
  const uint8_t k_label_finished[8] = {
    0x66U, 0x69U, 0x6EU, 0x69U, 0x73U, 0x68U, 0x65U, 0x64U
  };
  uint8_t finished_key[TLS13_SHA384_HASH_LEN];

  (void)tls13_hkdf_expand_label(base_key,
                                k_label_finished, 8U,
                                NULL, 0U,
                                finished_key, TLS13_SHA384_HASH_LEN);
  hmac_sha384(finished_key, TLS13_SHA384_HASH_LEN,
              transcript_hash, TLS13_SHA384_HASH_LEN,
              verify_data_out);
  aes256_secure_zero(finished_key, TLS13_SHA384_HASH_LEN);
}

void tls13_encode_finished(const uint8_t verify_data[TLS13_FINISHED_LEN],
                           uint8_t out[TLS13_FINISHED_MSG_LEN]) {
  tls13_encode_hs_hdr(TLS13_HS_FINISHED, TLS13_FINISHED_LEN, out);
  tls13_copy_bytes(out + 4, verify_data, TLS13_FINISHED_LEN);
}

int tls13_decode_finished(const uint8_t *msg,
                          uint32_t msg_len,
                          uint8_t verify_data_out[TLS13_FINISHED_LEN]) {
  uint8_t msg_type;
  uint32_t body_len;

  if (msg_len != TLS13_FINISHED_MSG_LEN) {
    return TLS13_ERR_DECODE;
  }
  if (tls13_decode_hs_hdr(msg, msg_len, &msg_type, &body_len) != TLS13_OK ||
      msg_type != TLS13_HS_FINISHED ||
      body_len != TLS13_FINISHED_LEN) {
    return TLS13_ERR_DECODE;
  }
  tls13_copy_bytes(verify_data_out, msg + 4, TLS13_FINISHED_LEN);
  return TLS13_OK;
}

int tls13_encode_key_update(uint8_t request_update,
                            uint8_t out[TLS13_KEY_UPDATE_MSG_LEN]) {
  if (request_update != TLS13_KEY_UPDATE_NOT_REQUESTED &&
      request_update != TLS13_KEY_UPDATE_REQUESTED) {
    return TLS13_ERR_INVALID_ARG;
  }
  tls13_encode_hs_hdr(TLS13_HS_KEY_UPDATE, TLS13_KEY_UPDATE_BODY_LEN, out);
  out[4] = request_update;
  return TLS13_OK;
}

int tls13_decode_key_update(const uint8_t *msg,
                            uint32_t msg_len,
                            uint8_t *request_update_out) {
  uint8_t msg_type;
  uint32_t body_len;

  if (msg_len != TLS13_KEY_UPDATE_MSG_LEN) {
    *request_update_out = 0U;
    return TLS13_ERR_DECODE;
  }
  if (tls13_decode_hs_hdr(msg, msg_len, &msg_type, &body_len) != TLS13_OK ||
      msg_type != TLS13_HS_KEY_UPDATE ||
      body_len != TLS13_KEY_UPDATE_BODY_LEN) {
    *request_update_out = 0U;
    return TLS13_ERR_DECODE;
  }
  if (msg[4] != TLS13_KEY_UPDATE_NOT_REQUESTED &&
      msg[4] != TLS13_KEY_UPDATE_REQUESTED) {
    *request_update_out = 0U;
    return TLS13_ERR_DECODE;
  }
  *request_update_out = msg[4];
  return TLS13_OK;
}

void tls13_encode_alert(uint8_t level,
                        uint8_t description,
                        uint8_t out[TLS13_ALERT_LEN]) {
  out[0] = level;
  out[1] = description;
}

int tls13_decode_alert(const uint8_t *buf,
                       uint32_t buf_len,
                       uint8_t *level_out,
                       uint8_t *desc_out) {
  if (buf_len != TLS13_ALERT_LEN ||
      (buf[0] != TLS13_ALERT_WARNING && buf[0] != TLS13_ALERT_FATAL)) {
    *level_out = 0U;
    *desc_out = 0U;
    return TLS13_ERR_DECODE;
  }
  *level_out = buf[0];
  *desc_out = buf[1];
  return TLS13_OK;
}
