/*
 * tls13_wire_spec.h -- Closed, zero-axiom ACSL specification and verified
 * ISO C99 API for Layer 1: RFC 8446 + RFC 10024 + draft-ietf-tls-mldsa +
 * custom raw-key profile (inspired by RFC 7250; not RFC 7250 wire-compliant)
 * canonical TLS 1.3 CNSA 2.0 wire codecs, downgrade/HRR sentinel verification,
 * CertificateVerify signing input builder, and Finished MAC.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero bitfields, zero signed-shift UB, zero ACSL axioms, zero nested C
 * comments inside ACSL blocks.
 */
#ifndef TLS13_WIRE_SPEC_H
#define TLS13_WIRE_SPEC_H

#include "tls13_cnsa2_types.h"

/*@
  // RFC 8446 Section 4.1.3 TLS 1.2 downgrade sentinel: "DOWNGRD\x01"
  logic uint8_t Tls13DowngradeTls12Byte(integer i) =
    (uint8_t)(
      (i == 0) ? 0x44 :
      ((i == 1) ? 0x4F :
      ((i == 2) ? 0x57 :
      ((i == 3) ? 0x4E :
      ((i == 4) ? 0x47 :
      ((i == 5) ? 0x52 :
      ((i == 6) ? 0x44 :
      ((i == 7) ? 0x01 : 0x00))))))));

  // RFC 8446 Section 4.1.3 TLS 1.1 or below downgrade sentinel: "DOWNGRD\x00"
  logic uint8_t Tls13DowngradeTls11Byte(integer i) =
    (uint8_t)(
      (i == 0) ? 0x44 :
      ((i == 1) ? 0x4F :
      ((i == 2) ? 0x57 :
      ((i == 3) ? 0x4E :
      ((i == 4) ? 0x47 :
      ((i == 5) ? 0x52 :
      ((i == 6) ? 0x44 :
      ((i == 7) ? 0x00 : 0x00))))))));

  // RFC 8446 Section 4.1.3 SHA-256("HelloRetryRequest") magic 32B random
  logic uint8_t Tls13HrrRandomByte(integer i) =
    (i < 0 || i >= 32) ? (uint8_t)0x00 :
      (uint8_t)(i < 16 ?
        (i < 8 ?
          (i < 4 ?
            (i < 2 ? (i < 1 ? 0xCF : 0x21) : (i < 3 ? 0xAD : 0x74))
          : (i < 6 ? (i < 5 ? 0xE5 : 0x9A) : (i < 7 ? 0x61 : 0x11)))
        : (i < 12 ?
            (i < 10 ? (i < 9 ? 0xBE : 0x1D) : (i < 11 ? 0x8C : 0x02))
          : (i < 14 ? (i < 13 ? 0x1E : 0x65) : (i < 15 ? 0xB8 : 0x91))))
      : (i < 24 ?
          (i < 20 ?
            (i < 18 ? (i < 17 ? 0xC2 : 0xA2) : (i < 19 ? 0x11 : 0x16))
          : (i < 22 ? (i < 21 ? 0x7A : 0xBB) : (i < 23 ? 0x8C : 0x5E)))
        : (i < 28 ?
            (i < 26 ? (i < 25 ? 0x07 : 0x9E) : (i < 27 ? 0x09 : 0xE2))
          : (i < 30 ? (i < 29 ? 0xC8 : 0xA8) : (i < 31 ? 0x33 : 0x9C)))));

  // "TLS 1.3, server CertificateVerify" (33 ASCII bytes)
  logic uint8_t Tls13CvServerContextByte(integer i) =
    (i < 0 || i >= 33) ? (uint8_t)0x00 :
      (uint8_t)(i < 16 ?
        (i < 8 ?
          (i < 4 ?
            (i < 2 ? (i < 1 ? 0x54 : 0x4C) : (i < 3 ? 0x53 : 0x20))
          : (i < 6 ? (i < 5 ? 0x31 : 0x2E) : (i < 7 ? 0x33 : 0x2C)))
        : (i < 12 ?
            (i < 10 ? (i < 9 ? 0x20 : 0x73) : (i < 11 ? 0x65 : 0x72))
          : (i < 14 ? (i < 13 ? 0x76 : 0x65) : (i < 15 ? 0x72 : 0x20))))
      : (i < 24 ?
          (i < 20 ?
            (i < 18 ? (i < 17 ? 0x43 : 0x65) : (i < 19 ? 0x72 : 0x74))
          : (i < 22 ? (i < 21 ? 0x69 : 0x66) : (i < 23 ? 0x69 : 0x63)))
        : (i < 28 ?
            (i < 26 ? (i < 25 ? 0x61 : 0x74) : (i < 27 ? 0x65 : 0x56))
          : (i < 31 ?
              (i < 29 ? 0x65 : (i < 30 ? 0x72 : 0x69))
            : (i < 32 ? 0x66 : 0x79)))));

  // "TLS 1.3, client CertificateVerify" (33 ASCII bytes)
  logic uint8_t Tls13CvClientContextByte(integer i) =
    (i < 0 || i >= 33) ? (uint8_t)0x00 :
      (uint8_t)(i < 16 ?
        (i < 8 ?
          (i < 4 ?
            (i < 2 ? (i < 1 ? 0x54 : 0x4C) : (i < 3 ? 0x53 : 0x20))
          : (i < 6 ? (i < 5 ? 0x31 : 0x2E) : (i < 7 ? 0x33 : 0x2C)))
        : (i < 12 ?
            (i < 10 ? (i < 9 ? 0x20 : 0x63) : (i < 11 ? 0x6C : 0x69))
          : (i < 14 ? (i < 13 ? 0x65 : 0x6E) : (i < 15 ? 0x74 : 0x20))))
      : (i < 24 ?
          (i < 20 ?
            (i < 18 ? (i < 17 ? 0x43 : 0x65) : (i < 19 ? 0x72 : 0x74))
          : (i < 22 ? (i < 21 ? 0x69 : 0x66) : (i < 23 ? 0x69 : 0x63)))
        : (i < 28 ?
            (i < 26 ? (i < 25 ? 0x61 : 0x74) : (i < 27 ? 0x65 : 0x56))
          : (i < 31 ?
              (i < 29 ? 0x65 : (i < 30 ? 0x72 : 0x69))
            : (i < 32 ? 0x66 : 0x79)))));

  logic uint8_t Tls13CvContextByte(integer is_server, integer i) =
    (is_server != 0) ? Tls13CvServerContextByte(i) : Tls13CvClientContextByte(i);

  logic integer Tls13Be16{L}(uint8_t *p) =
    (integer)p[0] * 256 + (integer)p[1];

  logic integer Tls13Be24{L}(uint8_t *p) =
    (integer)p[0] * 65536 + (integer)p[1] * 256 + (integer)p[2];

  predicate Tls13IsHrrRandom{L}(uint8_t *rnd) =
    \forall integer i; 0 <= i < TLS13_RANDOM_LEN ==>
      rnd[i] == Tls13HrrRandomByte(i);

  predicate Tls13HasDowngradeTls12{L}(uint8_t *rnd) =
    \forall integer i; 0 <= i < TLS13_DOWNGRADE_SENTINEL_LEN ==>
      rnd[24 + i] == Tls13DowngradeTls12Byte(i);

  predicate Tls13HasDowngradeTls11{L}(uint8_t *rnd) =
    \forall integer i; 0 <= i < TLS13_DOWNGRADE_SENTINEL_LEN ==>
      rnd[24 + i] == Tls13DowngradeTls11Byte(i);

  predicate Tls13ServerRandomValid{L}(uint8_t *rnd) =
    !Tls13IsHrrRandom{L}(rnd) &&
    !Tls13HasDowngradeTls12{L}(rnd) &&
    !Tls13HasDowngradeTls11{L}(rnd);

  predicate Tls13ClientHelloValid{L}(uint8_t *msg, integer msg_len) =
    msg_len == TLS13_CH_MSG_LEN &&
    msg[0] == TLS13_HS_CLIENT_HELLO &&
    Tls13Be24{L}(msg + 1) == TLS13_CH_BODY_LEN &&
    Tls13Be16{L}(msg + 4) == TLS13_LEGACY_VERSION &&
    msg[38] == 0U &&
    Tls13Be16{L}(msg + 39) == 2 &&
    Tls13Be16{L}(msg + 41) == TLS13_CNSA2_CIPHER_SUITE &&
    msg[43] == 1U &&
    msg[44] == 0U &&
    Tls13Be16{L}(msg + 45) == 1698 &&
    Tls13Be16{L}(msg + 47) == TLS13_EXT_SUPPORTED_VERSIONS &&
    Tls13Be16{L}(msg + 49) == 3 &&
    msg[51] == 2U &&
    Tls13Be16{L}(msg + 52) == TLS13_VERSION &&
    Tls13Be16{L}(msg + 54) == TLS13_EXT_SUPPORTED_GROUPS &&
    Tls13Be16{L}(msg + 56) == 4 &&
    Tls13Be16{L}(msg + 58) == 2 &&
    Tls13Be16{L}(msg + 60) == TLS13_CNSA2_GROUP_ID &&
    Tls13Be16{L}(msg + 62) == TLS13_EXT_SIGNATURE_ALGORITHMS &&
    Tls13Be16{L}(msg + 64) == 4 &&
    Tls13Be16{L}(msg + 66) == 2 &&
    Tls13Be16{L}(msg + 68) == TLS13_SIG_ALG_MLDSA87 &&
    Tls13Be16{L}(msg + 70) == TLS13_EXT_KEY_SHARE &&
    Tls13Be16{L}(msg + 72) == 1671 &&
    Tls13Be16{L}(msg + 74) == 1669 &&
    Tls13Be16{L}(msg + 76) == TLS13_CNSA2_GROUP_ID &&
    Tls13Be16{L}(msg + 78) == HYBRID_CLIENT_SHARE_BYTES;

  predicate Tls13ServerHelloValid{L}(uint8_t *msg, integer msg_len) =
    msg_len == TLS13_SH_MSG_LEN &&
    msg[0] == TLS13_HS_SERVER_HELLO &&
    Tls13Be24{L}(msg + 1) == TLS13_SH_BODY_LEN &&
    Tls13Be16{L}(msg + 4) == TLS13_LEGACY_VERSION &&
    Tls13ServerRandomValid{L}(msg + 6) &&
    msg[38] == 0U &&
    Tls13Be16{L}(msg + 39) == TLS13_CNSA2_CIPHER_SUITE &&
    msg[41] == 0U &&
    Tls13Be16{L}(msg + 42) == 1679 &&
    Tls13Be16{L}(msg + 44) == TLS13_EXT_SUPPORTED_VERSIONS &&
    Tls13Be16{L}(msg + 46) == 2 &&
    Tls13Be16{L}(msg + 48) == TLS13_VERSION &&
    Tls13Be16{L}(msg + 50) == TLS13_EXT_KEY_SHARE &&
    Tls13Be16{L}(msg + 52) == 1669 &&
    Tls13Be16{L}(msg + 54) == TLS13_CNSA2_GROUP_ID &&
    Tls13Be16{L}(msg + 56) == HYBRID_SERVER_SHARE_BYTES;
*/

/* ============================================================================
 * 0. Handshake Header (4 bytes)
 * ============================================================================ */

/*@
  requires body_len <= 0xFFFFFFU;
  requires \valid(out + (0 .. TLS13_HS_HDR_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. TLS13_HS_HDR_LEN - 1];
  ensures out[0] == msg_type;
  ensures out[1] == (uint8_t)((body_len / 65536) % 256);
  ensures out[2] == (uint8_t)((body_len / 256) % 256);
  ensures out[3] == (uint8_t)(body_len % 256);
  ensures Tls13Be24{Here}(out + 1) == body_len;
*/
void tls13_encode_hs_hdr(uint8_t msg_type,
                         uint32_t body_len,
                         uint8_t out[TLS13_HS_HDR_LEN]);

/*@
  requires buf_len >= TLS13_HS_HDR_LEN ==>
    \valid_read(buf + (0 .. TLS13_HS_HDR_LEN - 1));
  requires \valid(msg_type_out);
  requires \valid(body_len_out);
  requires \separated(msg_type_out, body_len_out);
  requires buf_len >= TLS13_HS_HDR_LEN ==>
    \separated(buf + (0 .. TLS13_HS_HDR_LEN - 1), msg_type_out, body_len_out);
  terminates \true;
  exits \false;
  assigns *msg_type_out, *body_len_out;
  ensures \result == TLS13_OK || \result == TLS13_ERR_DECODE;
  ensures buf_len < TLS13_HS_HDR_LEN ==>
    (\result == TLS13_ERR_DECODE && *msg_type_out == 0 && *body_len_out == 0);
  ensures buf_len >= TLS13_HS_HDR_LEN ==>
    (\result == TLS13_OK &&
     *msg_type_out == buf[0] &&
     *body_len_out == Tls13Be24{Pre}(buf + 1) &&
     *body_len_out <= 0xFFFFFFU);
*/
int tls13_decode_hs_hdr(const uint8_t *buf,
                        uint32_t buf_len,
                        uint8_t *msg_type_out,
                        uint32_t *body_len_out);

/* ============================================================================
 * 1. ClientHello (1745 bytes)
 * ============================================================================ */

/*@
  requires \valid_read(client_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \valid_read(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  requires \valid(out + (0 .. TLS13_CH_MSG_LEN - 1));
  requires \separated(out + (0 .. TLS13_CH_MSG_LEN - 1),
                      client_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \separated(out + (0 .. TLS13_CH_MSG_LEN - 1),
                      client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. TLS13_CH_MSG_LEN - 1];
  ensures out[0] == TLS13_HS_CLIENT_HELLO;
  ensures Tls13Be24{Here}(out + 1) == TLS13_CH_BODY_LEN;
  ensures Tls13Be16{Here}(out + 4) == TLS13_LEGACY_VERSION;
  ensures \forall integer i; 0 <= i < TLS13_RANDOM_LEN ==>
    out[6 + i] == client_random[i];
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
  ensures \forall integer i; 0 <= i < HYBRID_CLIENT_SHARE_BYTES ==>
    out[80 + i] == client_share[i];
  ensures Tls13ClientHelloValid{Here}(out, TLS13_CH_MSG_LEN);
*/
void tls13_encode_client_hello(const uint8_t client_random[TLS13_RANDOM_LEN],
                               const uint8_t client_share[HYBRID_CLIENT_SHARE_BYTES],
                               uint8_t out[TLS13_CH_MSG_LEN]);

/*@
  requires msg_len == TLS13_CH_MSG_LEN ==>
    \valid_read(msg + (0 .. TLS13_CH_MSG_LEN - 1));
  requires \valid(client_random_out + (0 .. TLS13_RANDOM_LEN - 1));
  requires \valid(client_share_out + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  requires \separated(client_random_out + (0 .. TLS13_RANDOM_LEN - 1),
                      client_share_out + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  requires msg_len == TLS13_CH_MSG_LEN ==>
    \separated(msg + (0 .. TLS13_CH_MSG_LEN - 1),
               client_random_out + (0 .. TLS13_RANDOM_LEN - 1),
               client_share_out + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  terminates \true;
  exits \false;
  assigns client_random_out[0 .. TLS13_RANDOM_LEN - 1],
          client_share_out[0 .. HYBRID_CLIENT_SHARE_BYTES - 1];
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_UNSUPPORTED_VERSION ||
          \result == TLS13_ERR_UNSUPPORTED_CIPHER ||
          \result == TLS13_ERR_UNSUPPORTED_GROUP ||
          \result == TLS13_ERR_UNSUPPORTED_SIGALG;
  ensures msg_len != TLS13_CH_MSG_LEN ==> \result == TLS13_ERR_DECODE;
  ensures (msg_len == TLS13_CH_MSG_LEN &&
           msg[0] == TLS13_HS_CLIENT_HELLO &&
           Tls13Be24{Pre}(msg + 1) == TLS13_CH_BODY_LEN &&
           Tls13Be16{Pre}(msg + 4) != TLS13_LEGACY_VERSION) ==>
    \result == TLS13_ERR_UNSUPPORTED_VERSION;
  ensures (msg_len == TLS13_CH_MSG_LEN &&
           msg[0] == TLS13_HS_CLIENT_HELLO &&
           Tls13Be24{Pre}(msg + 1) == TLS13_CH_BODY_LEN &&
           Tls13Be16{Pre}(msg + 4) == TLS13_LEGACY_VERSION &&
           msg[38] == 0U &&
           Tls13Be16{Pre}(msg + 39) == 2 &&
           Tls13Be16{Pre}(msg + 41) != TLS13_CNSA2_CIPHER_SUITE) ==>
    \result == TLS13_ERR_UNSUPPORTED_CIPHER;
  ensures (msg_len == TLS13_CH_MSG_LEN &&
           msg[0] == TLS13_HS_CLIENT_HELLO &&
           Tls13Be24{Pre}(msg + 1) == TLS13_CH_BODY_LEN &&
           Tls13Be16{Pre}(msg + 4) == TLS13_LEGACY_VERSION &&
           msg[38] == 0U &&
           Tls13Be16{Pre}(msg + 39) == 2 &&
           Tls13Be16{Pre}(msg + 41) == TLS13_CNSA2_CIPHER_SUITE &&
           msg[43] == 1U && msg[44] == 0U &&
           Tls13Be16{Pre}(msg + 45) == 1698 &&
           Tls13Be16{Pre}(msg + 47) == TLS13_EXT_SUPPORTED_VERSIONS &&
           Tls13Be16{Pre}(msg + 49) == 3 && msg[51] == 2U &&
           Tls13Be16{Pre}(msg + 52) != TLS13_VERSION) ==>
    \result == TLS13_ERR_UNSUPPORTED_VERSION;
  ensures (msg_len == TLS13_CH_MSG_LEN &&
           msg[0] == TLS13_HS_CLIENT_HELLO &&
           Tls13Be24{Pre}(msg + 1) == TLS13_CH_BODY_LEN &&
           Tls13Be16{Pre}(msg + 4) == TLS13_LEGACY_VERSION &&
           msg[38] == 0U &&
           Tls13Be16{Pre}(msg + 39) == 2 &&
           Tls13Be16{Pre}(msg + 41) == TLS13_CNSA2_CIPHER_SUITE &&
           msg[43] == 1U && msg[44] == 0U &&
           Tls13Be16{Pre}(msg + 45) == 1698 &&
           Tls13Be16{Pre}(msg + 47) == TLS13_EXT_SUPPORTED_VERSIONS &&
           Tls13Be16{Pre}(msg + 49) == 3 && msg[51] == 2U &&
           Tls13Be16{Pre}(msg + 52) == TLS13_VERSION &&
           Tls13Be16{Pre}(msg + 54) == TLS13_EXT_SUPPORTED_GROUPS &&
           Tls13Be16{Pre}(msg + 56) == 4 && Tls13Be16{Pre}(msg + 58) == 2 &&
           Tls13Be16{Pre}(msg + 60) != TLS13_CNSA2_GROUP_ID) ==>
    \result == TLS13_ERR_UNSUPPORTED_GROUP;
  ensures (msg_len == TLS13_CH_MSG_LEN &&
           msg[0] == TLS13_HS_CLIENT_HELLO &&
           Tls13Be24{Pre}(msg + 1) == TLS13_CH_BODY_LEN &&
           Tls13Be16{Pre}(msg + 4) == TLS13_LEGACY_VERSION &&
           msg[38] == 0U &&
           Tls13Be16{Pre}(msg + 39) == 2 &&
           Tls13Be16{Pre}(msg + 41) == TLS13_CNSA2_CIPHER_SUITE &&
           msg[43] == 1U && msg[44] == 0U &&
           Tls13Be16{Pre}(msg + 45) == 1698 &&
           Tls13Be16{Pre}(msg + 47) == TLS13_EXT_SUPPORTED_VERSIONS &&
           Tls13Be16{Pre}(msg + 49) == 3 && msg[51] == 2U &&
           Tls13Be16{Pre}(msg + 52) == TLS13_VERSION &&
           Tls13Be16{Pre}(msg + 54) == TLS13_EXT_SUPPORTED_GROUPS &&
           Tls13Be16{Pre}(msg + 56) == 4 && Tls13Be16{Pre}(msg + 58) == 2 &&
           Tls13Be16{Pre}(msg + 60) == TLS13_CNSA2_GROUP_ID &&
           Tls13Be16{Pre}(msg + 62) == TLS13_EXT_SIGNATURE_ALGORITHMS &&
           Tls13Be16{Pre}(msg + 64) == 4 && Tls13Be16{Pre}(msg + 66) == 2 &&
           Tls13Be16{Pre}(msg + 68) != TLS13_SIG_ALG_MLDSA87) ==>
    \result == TLS13_ERR_UNSUPPORTED_SIGALG;
  ensures (msg_len == TLS13_CH_MSG_LEN &&
           msg[0] == TLS13_HS_CLIENT_HELLO &&
           Tls13Be24{Pre}(msg + 1) == TLS13_CH_BODY_LEN &&
           Tls13Be16{Pre}(msg + 4) == TLS13_LEGACY_VERSION &&
           msg[38] == 0U &&
           Tls13Be16{Pre}(msg + 39) == 2 &&
           Tls13Be16{Pre}(msg + 41) == TLS13_CNSA2_CIPHER_SUITE &&
           msg[43] == 1U && msg[44] == 0U &&
           Tls13Be16{Pre}(msg + 45) == 1698 &&
           Tls13Be16{Pre}(msg + 47) == TLS13_EXT_SUPPORTED_VERSIONS &&
           Tls13Be16{Pre}(msg + 49) == 3 && msg[51] == 2U &&
           Tls13Be16{Pre}(msg + 52) == TLS13_VERSION &&
           Tls13Be16{Pre}(msg + 54) == TLS13_EXT_SUPPORTED_GROUPS &&
           Tls13Be16{Pre}(msg + 56) == 4 && Tls13Be16{Pre}(msg + 58) == 2 &&
           Tls13Be16{Pre}(msg + 60) == TLS13_CNSA2_GROUP_ID &&
           Tls13Be16{Pre}(msg + 62) == TLS13_EXT_SIGNATURE_ALGORITHMS &&
           Tls13Be16{Pre}(msg + 64) == 4 && Tls13Be16{Pre}(msg + 66) == 2 &&
           Tls13Be16{Pre}(msg + 68) == TLS13_SIG_ALG_MLDSA87 &&
           Tls13Be16{Pre}(msg + 70) == TLS13_EXT_KEY_SHARE &&
           Tls13Be16{Pre}(msg + 72) == 1671 && Tls13Be16{Pre}(msg + 74) == 1669 &&
           Tls13Be16{Pre}(msg + 76) != TLS13_CNSA2_GROUP_ID) ==>
    \result == TLS13_ERR_UNSUPPORTED_GROUP;
  ensures \result == TLS13_OK <==> Tls13ClientHelloValid{Pre}(msg, msg_len);
  ensures \result == TLS13_OK ==>
    ((\forall integer i; 0 <= i < TLS13_RANDOM_LEN ==>
       client_random_out[i] == \at(msg[6 + i], Pre)) &&
     (\forall integer i; 0 <= i < HYBRID_CLIENT_SHARE_BYTES ==>
       client_share_out[i] == \at(msg[80 + i], Pre)));
*/
int tls13_decode_client_hello(const uint8_t *msg,
                              uint32_t msg_len,
                              uint8_t client_random_out[TLS13_RANDOM_LEN],
                              uint8_t client_share_out[HYBRID_CLIENT_SHARE_BYTES]);

/* ============================================================================
 * 2. ServerHello (1723 bytes) & RFC 8446 Section 4.1.3 Downgrade / HRR Guard
 * ============================================================================ */

/*@
  requires \valid_read(server_random + (0 .. TLS13_RANDOM_LEN - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_HRR_REJECTED ||
          \result == TLS13_ERR_DOWNGRADE;
  ensures Tls13IsHrrRandom{Pre}(server_random) ==>
    \result == TLS13_ERR_HRR_REJECTED;
  ensures (!Tls13IsHrrRandom{Pre}(server_random) &&
           (Tls13HasDowngradeTls12{Pre}(server_random) ||
            Tls13HasDowngradeTls11{Pre}(server_random))) ==>
    \result == TLS13_ERR_DOWNGRADE;
  ensures \result == TLS13_OK <==> Tls13ServerRandomValid{Pre}(server_random);
*/
int tls13_check_server_random(const uint8_t server_random[TLS13_RANDOM_LEN]);

/*@
  requires \valid_read(server_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \valid_read(server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1));
  requires \valid(out + (0 .. TLS13_SH_MSG_LEN - 1));
  requires \separated(out + (0 .. TLS13_SH_MSG_LEN - 1),
                      server_random + (0 .. TLS13_RANDOM_LEN - 1));
  requires \separated(out + (0 .. TLS13_SH_MSG_LEN - 1),
                      server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. TLS13_SH_MSG_LEN - 1];
  ensures out[0] == TLS13_HS_SERVER_HELLO;
  ensures Tls13Be24{Here}(out + 1) == TLS13_SH_BODY_LEN;
  ensures Tls13Be16{Here}(out + 4) == TLS13_LEGACY_VERSION;
  ensures \forall integer i; 0 <= i < TLS13_RANDOM_LEN ==>
    out[6 + i] == server_random[i];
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
  ensures \forall integer i; 0 <= i < HYBRID_SERVER_SHARE_BYTES ==>
    out[58 + i] == server_share[i];
  ensures Tls13ServerRandomValid{Here}(server_random) ==>
    Tls13ServerHelloValid{Here}(out, TLS13_SH_MSG_LEN);
*/
void tls13_encode_server_hello(const uint8_t server_random[TLS13_RANDOM_LEN],
                               const uint8_t server_share[HYBRID_SERVER_SHARE_BYTES],
                               uint8_t out[TLS13_SH_MSG_LEN]);

/*@
  requires msg_len == TLS13_SH_MSG_LEN ==>
    \valid_read(msg + (0 .. TLS13_SH_MSG_LEN - 1));
  requires \valid(server_random_out + (0 .. TLS13_RANDOM_LEN - 1));
  requires \valid(server_share_out + (0 .. HYBRID_SERVER_SHARE_BYTES - 1));
  requires \separated(server_random_out + (0 .. TLS13_RANDOM_LEN - 1),
                      server_share_out + (0 .. HYBRID_SERVER_SHARE_BYTES - 1));
  requires msg_len == TLS13_SH_MSG_LEN ==>
    \separated(msg + (0 .. TLS13_SH_MSG_LEN - 1),
               server_random_out + (0 .. TLS13_RANDOM_LEN - 1),
               server_share_out + (0 .. HYBRID_SERVER_SHARE_BYTES - 1));
  terminates \true;
  exits \false;
  assigns server_random_out[0 .. TLS13_RANDOM_LEN - 1],
          server_share_out[0 .. HYBRID_SERVER_SHARE_BYTES - 1];
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_UNSUPPORTED_VERSION ||
          \result == TLS13_ERR_UNSUPPORTED_CIPHER ||
          \result == TLS13_ERR_UNSUPPORTED_GROUP ||
          \result == TLS13_ERR_HRR_REJECTED ||
          \result == TLS13_ERR_DOWNGRADE;
  ensures msg_len != TLS13_SH_MSG_LEN ==> \result == TLS13_ERR_DECODE;
  ensures (msg_len == TLS13_SH_MSG_LEN &&
           msg[0] == TLS13_HS_SERVER_HELLO &&
           Tls13Be24{Pre}(msg + 1) == TLS13_SH_BODY_LEN &&
           Tls13Be16{Pre}(msg + 4) != TLS13_LEGACY_VERSION) ==>
    \result == TLS13_ERR_UNSUPPORTED_VERSION;
  ensures (msg_len == TLS13_SH_MSG_LEN &&
           msg[0] == TLS13_HS_SERVER_HELLO &&
           Tls13Be24{Pre}(msg + 1) == TLS13_SH_BODY_LEN &&
           Tls13Be16{Pre}(msg + 4) == TLS13_LEGACY_VERSION &&
           Tls13IsHrrRandom{Pre}(msg + 6)) ==>
    \result == TLS13_ERR_HRR_REJECTED;
  ensures (msg_len == TLS13_SH_MSG_LEN &&
           msg[0] == TLS13_HS_SERVER_HELLO &&
           Tls13Be24{Pre}(msg + 1) == TLS13_SH_BODY_LEN &&
           Tls13Be16{Pre}(msg + 4) == TLS13_LEGACY_VERSION &&
           !Tls13IsHrrRandom{Pre}(msg + 6) &&
           (Tls13HasDowngradeTls12{Pre}(msg + 6) ||
            Tls13HasDowngradeTls11{Pre}(msg + 6))) ==>
    \result == TLS13_ERR_DOWNGRADE;
  ensures (msg_len == TLS13_SH_MSG_LEN &&
           msg[0] == TLS13_HS_SERVER_HELLO &&
           Tls13Be24{Pre}(msg + 1) == TLS13_SH_BODY_LEN &&
           Tls13Be16{Pre}(msg + 4) == TLS13_LEGACY_VERSION &&
           Tls13ServerRandomValid{Pre}(msg + 6) &&
           msg[38] == 0U &&
           Tls13Be16{Pre}(msg + 39) != TLS13_CNSA2_CIPHER_SUITE) ==>
    \result == TLS13_ERR_UNSUPPORTED_CIPHER;
  ensures (msg_len == TLS13_SH_MSG_LEN &&
           msg[0] == TLS13_HS_SERVER_HELLO &&
           Tls13Be24{Pre}(msg + 1) == TLS13_SH_BODY_LEN &&
           Tls13Be16{Pre}(msg + 4) == TLS13_LEGACY_VERSION &&
           Tls13ServerRandomValid{Pre}(msg + 6) &&
           msg[38] == 0U &&
           Tls13Be16{Pre}(msg + 39) == TLS13_CNSA2_CIPHER_SUITE &&
           msg[41] == 0U && Tls13Be16{Pre}(msg + 42) == 1679 &&
           Tls13Be16{Pre}(msg + 44) == TLS13_EXT_SUPPORTED_VERSIONS &&
           Tls13Be16{Pre}(msg + 46) == 2 &&
           Tls13Be16{Pre}(msg + 48) != TLS13_VERSION) ==>
    \result == TLS13_ERR_UNSUPPORTED_VERSION;
  ensures (msg_len == TLS13_SH_MSG_LEN &&
           msg[0] == TLS13_HS_SERVER_HELLO &&
           Tls13Be24{Pre}(msg + 1) == TLS13_SH_BODY_LEN &&
           Tls13Be16{Pre}(msg + 4) == TLS13_LEGACY_VERSION &&
           Tls13ServerRandomValid{Pre}(msg + 6) &&
           msg[38] == 0U &&
           Tls13Be16{Pre}(msg + 39) == TLS13_CNSA2_CIPHER_SUITE &&
           msg[41] == 0U && Tls13Be16{Pre}(msg + 42) == 1679 &&
           Tls13Be16{Pre}(msg + 44) == TLS13_EXT_SUPPORTED_VERSIONS &&
           Tls13Be16{Pre}(msg + 46) == 2 &&
           Tls13Be16{Pre}(msg + 48) == TLS13_VERSION &&
           Tls13Be16{Pre}(msg + 50) == TLS13_EXT_KEY_SHARE &&
           Tls13Be16{Pre}(msg + 52) == 1669 &&
           Tls13Be16{Pre}(msg + 54) != TLS13_CNSA2_GROUP_ID) ==>
    \result == TLS13_ERR_UNSUPPORTED_GROUP;
  ensures \result == TLS13_OK <==> Tls13ServerHelloValid{Pre}(msg, msg_len);
  ensures \result == TLS13_OK ==>
    (Tls13ServerRandomValid{Pre}(msg + 6) &&
     Tls13ServerRandomValid{Here}(server_random_out));
  ensures \result == TLS13_OK ==>
    (\forall integer i; 0 <= i < TLS13_RANDOM_LEN ==>
      server_random_out[i] == \at(msg[6 + i], Pre));
  ensures \result == TLS13_OK ==>
    (\forall integer i; 0 <= i < HYBRID_SERVER_SHARE_BYTES ==>
      server_share_out[i] == \at(msg[58 + i], Pre));
*/
int tls13_decode_server_hello(const uint8_t *msg,
                              uint32_t msg_len,
                              uint8_t server_random_out[TLS13_RANDOM_LEN],
                              uint8_t server_share_out[HYBRID_SERVER_SHARE_BYTES]);

/* ============================================================================
 * 3. EncryptedExtensions (6 bytes)
 * ============================================================================ */

/*@
  requires \valid(out + (0 .. TLS13_EE_MSG_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. TLS13_EE_MSG_LEN - 1];
  ensures out[0] == TLS13_HS_ENCRYPTED_EXTENSIONS &&
          out[1] == 0U && out[2] == 0U && out[3] == 2U &&
          out[4] == 0U && out[5] == 0U;
*/
void tls13_encode_encrypted_extensions(uint8_t out[TLS13_EE_MSG_LEN]);

/*@
  requires msg_len == TLS13_EE_MSG_LEN ==>
    \valid_read(msg + (0 .. TLS13_EE_MSG_LEN - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == TLS13_OK || \result == TLS13_ERR_DECODE;
  ensures \result == TLS13_OK <==>
    (msg_len == TLS13_EE_MSG_LEN &&
     msg[0] == TLS13_HS_ENCRYPTED_EXTENSIONS &&
     msg[1] == 0U && msg[2] == 0U && msg[3] == 2U &&
     msg[4] == 0U && msg[5] == 0U);
*/
int tls13_decode_encrypted_extensions(const uint8_t *msg, uint32_t msg_len);

/* ============================================================================
 * 4. CertificateRequest (15 bytes)
 * ============================================================================ */

/*@
  requires \valid(out + (0 .. TLS13_CR_MSG_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. TLS13_CR_MSG_LEN - 1];
  ensures out[0] == TLS13_HS_CERTIFICATE_REQUEST &&
          Tls13Be24{Here}(out + 1) == TLS13_CR_BODY_LEN &&
          out[4] == 0U &&
          Tls13Be16{Here}(out + 5) == 8 &&
          Tls13Be16{Here}(out + 7) == TLS13_EXT_SIGNATURE_ALGORITHMS &&
          Tls13Be16{Here}(out + 9) == 4 &&
          Tls13Be16{Here}(out + 11) == 2 &&
          Tls13Be16{Here}(out + 13) == TLS13_SIG_ALG_MLDSA87;
*/
void tls13_encode_certificate_request(uint8_t out[TLS13_CR_MSG_LEN]);

/*@
  requires msg_len == TLS13_CR_MSG_LEN ==>
    \valid_read(msg + (0 .. TLS13_CR_MSG_LEN - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_UNSUPPORTED_SIGALG;
  ensures msg_len != TLS13_CR_MSG_LEN ==> \result == TLS13_ERR_DECODE;
  ensures (msg_len == TLS13_CR_MSG_LEN &&
           msg[0] == TLS13_HS_CERTIFICATE_REQUEST &&
           Tls13Be24{Pre}(msg + 1) == TLS13_CR_BODY_LEN &&
           msg[4] == 0U &&
           Tls13Be16{Pre}(msg + 5) == 8 &&
           Tls13Be16{Pre}(msg + 7) == TLS13_EXT_SIGNATURE_ALGORITHMS &&
           Tls13Be16{Pre}(msg + 9) == 4 &&
           Tls13Be16{Pre}(msg + 11) == 2 &&
           Tls13Be16{Pre}(msg + 13) != TLS13_SIG_ALG_MLDSA87) ==>
    \result == TLS13_ERR_UNSUPPORTED_SIGALG;
  ensures \result == TLS13_OK <==>
    (msg_len == TLS13_CR_MSG_LEN &&
     msg[0] == TLS13_HS_CERTIFICATE_REQUEST &&
     Tls13Be24{Pre}(msg + 1) == TLS13_CR_BODY_LEN &&
     msg[4] == 0U &&
     Tls13Be16{Pre}(msg + 5) == 8 &&
     Tls13Be16{Pre}(msg + 7) == TLS13_EXT_SIGNATURE_ALGORITHMS &&
     Tls13Be16{Pre}(msg + 9) == 4 &&
     Tls13Be16{Pre}(msg + 11) == 2 &&
     Tls13Be16{Pre}(msg + 13) == TLS13_SIG_ALG_MLDSA87);
*/
int tls13_decode_certificate_request(const uint8_t *msg, uint32_t msg_len);

/* ============================================================================
 * 5. Certificate (Custom Raw-Key Profile inspired by RFC 7250, 2605 bytes)
 * ============================================================================ */

/*@
  requires \valid_read(pk + (0 .. MLDSA_PK_BYTES - 1));
  requires \valid(out + (0 .. TLS13_CERT_MSG_LEN - 1));
  requires \separated(out + (0 .. TLS13_CERT_MSG_LEN - 1),
                      pk + (0 .. MLDSA_PK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. TLS13_CERT_MSG_LEN - 1];
  ensures out[0] == TLS13_HS_CERTIFICATE &&
          Tls13Be24{Here}(out + 1) == TLS13_CERT_BODY_LEN &&
          out[4] == 0U &&
          Tls13Be24{Here}(out + 5) == 2597 &&
          Tls13Be24{Here}(out + 8) == MLDSA_PK_BYTES &&
          out[2603] == 0U && out[2604] == 0U;
  ensures \forall integer i; 0 <= i < MLDSA_PK_BYTES ==>
    out[11 + i] == pk[i];
*/
void tls13_encode_certificate(const uint8_t pk[MLDSA_PK_BYTES],
                              uint8_t out[TLS13_CERT_MSG_LEN]);

/*@
  requires msg_len == TLS13_CERT_MSG_LEN ==>
    \valid_read(msg + (0 .. TLS13_CERT_MSG_LEN - 1));
  requires \valid(pk_out + (0 .. MLDSA_PK_BYTES - 1));
  requires msg_len == TLS13_CERT_MSG_LEN ==>
    \separated(msg + (0 .. TLS13_CERT_MSG_LEN - 1),
               pk_out + (0 .. MLDSA_PK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns pk_out[0 .. MLDSA_PK_BYTES - 1];
  ensures \result == TLS13_OK || \result == TLS13_ERR_DECODE;
  ensures \result == TLS13_OK <==>
    (msg_len == TLS13_CERT_MSG_LEN &&
     msg[0] == TLS13_HS_CERTIFICATE &&
     Tls13Be24{Pre}(msg + 1) == TLS13_CERT_BODY_LEN &&
     msg[4] == 0U &&
     Tls13Be24{Pre}(msg + 5) == 2597 &&
     Tls13Be24{Pre}(msg + 8) == MLDSA_PK_BYTES &&
     msg[2603] == 0U && msg[2604] == 0U);
  ensures \result == TLS13_OK ==>
    (\forall integer i; 0 <= i < MLDSA_PK_BYTES ==>
      pk_out[i] == \at(msg[11 + i], Pre));
*/
int tls13_decode_certificate(const uint8_t *msg,
                             uint32_t msg_len,
                             uint8_t pk_out[MLDSA_PK_BYTES]);

/* ============================================================================
 * 6. CertificateVerify (4635 bytes) & 146-byte Signing Input
 * ============================================================================ */

/*@
  requires \valid_read(transcript_hash + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \valid(out + (0 .. TLS13_CV_INPUT_LEN - 1));
  requires \separated(out + (0 .. TLS13_CV_INPUT_LEN - 1),
                      transcript_hash + (0 .. TLS13_SHA384_HASH_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. TLS13_CV_INPUT_LEN - 1];
  ensures \forall integer i; 0 <= i < TLS13_CV_PAD_LEN ==>
    out[i] == 0x20U;
  ensures \forall integer i; 0 <= i < TLS13_CV_CONTEXT_LEN ==>
    out[64 + i] == Tls13CvContextByte(is_server, i);
  ensures is_server != 0 ==>
    (out[73] == 0x73U && out[74] == 0x65U && out[75] == 0x72U &&
     out[76] == 0x76U && out[77] == 0x65U && out[78] == 0x72U);
  ensures is_server == 0 ==>
    (out[73] == 0x63U && out[74] == 0x6CU && out[75] == 0x69U &&
     out[76] == 0x65U && out[77] == 0x6EU && out[78] == 0x74U);
  ensures out[97] == 0x00U;
  ensures \forall integer i; 0 <= i < TLS13_SHA384_HASH_LEN ==>
    out[98 + i] == transcript_hash[i];
*/
void tls13_build_cv_input(uint8_t is_server,
                          const uint8_t transcript_hash[TLS13_SHA384_HASH_LEN],
                          uint8_t out[TLS13_CV_INPUT_LEN]);

/*@
  requires \valid_read(sig + (0 .. MLDSA_SIG_BYTES - 1));
  requires \valid(out + (0 .. TLS13_CV_MSG_LEN - 1));
  requires \separated(out + (0 .. TLS13_CV_MSG_LEN - 1),
                      sig + (0 .. MLDSA_SIG_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. TLS13_CV_MSG_LEN - 1];
  ensures out[0] == TLS13_HS_CERTIFICATE_VERIFY &&
          Tls13Be24{Here}(out + 1) == TLS13_CV_BODY_LEN &&
          Tls13Be16{Here}(out + 4) == TLS13_SIG_ALG_MLDSA87 &&
          Tls13Be16{Here}(out + 6) == MLDSA_SIG_BYTES;
  ensures \forall integer i; 0 <= i < MLDSA_SIG_BYTES ==>
    out[8 + i] == sig[i];
*/
void tls13_encode_certificate_verify(const uint8_t sig[MLDSA_SIG_BYTES],
                                     uint8_t out[TLS13_CV_MSG_LEN]);

/*@
  requires msg_len == TLS13_CV_MSG_LEN ==>
    \valid_read(msg + (0 .. TLS13_CV_MSG_LEN - 1));
  requires \valid(sig_out + (0 .. MLDSA_SIG_BYTES - 1));
  requires msg_len == TLS13_CV_MSG_LEN ==>
    \separated(msg + (0 .. TLS13_CV_MSG_LEN - 1),
               sig_out + (0 .. MLDSA_SIG_BYTES - 1));
  terminates \true;
  exits \false;
  assigns sig_out[0 .. MLDSA_SIG_BYTES - 1];
  ensures \result == TLS13_OK ||
          \result == TLS13_ERR_DECODE ||
          \result == TLS13_ERR_UNSUPPORTED_SIGALG;
  ensures msg_len != TLS13_CV_MSG_LEN ==> \result == TLS13_ERR_DECODE;
  ensures (msg_len == TLS13_CV_MSG_LEN &&
           msg[0] == TLS13_HS_CERTIFICATE_VERIFY &&
           Tls13Be24{Pre}(msg + 1) == TLS13_CV_BODY_LEN &&
           Tls13Be16{Pre}(msg + 4) != TLS13_SIG_ALG_MLDSA87) ==>
    \result == TLS13_ERR_UNSUPPORTED_SIGALG;
  ensures (msg_len == TLS13_CV_MSG_LEN &&
           msg[0] == TLS13_HS_CERTIFICATE_VERIFY &&
           Tls13Be24{Pre}(msg + 1) == TLS13_CV_BODY_LEN &&
           Tls13Be16{Pre}(msg + 4) == TLS13_SIG_ALG_MLDSA87 &&
           Tls13Be16{Pre}(msg + 6) != MLDSA_SIG_BYTES) ==>
    \result == TLS13_ERR_DECODE;
  ensures \result == TLS13_OK <==>
    (msg_len == TLS13_CV_MSG_LEN &&
     msg[0] == TLS13_HS_CERTIFICATE_VERIFY &&
     Tls13Be24{Pre}(msg + 1) == TLS13_CV_BODY_LEN &&
     Tls13Be16{Pre}(msg + 4) == TLS13_SIG_ALG_MLDSA87 &&
     Tls13Be16{Pre}(msg + 6) == MLDSA_SIG_BYTES);
  ensures \result == TLS13_OK ==>
    (\forall integer i; 0 <= i < MLDSA_SIG_BYTES ==>
      sig_out[i] == \at(msg[8 + i], Pre));
*/
int tls13_decode_certificate_verify(const uint8_t *msg,
                                    uint32_t msg_len,
                                    uint8_t sig_out[MLDSA_SIG_BYTES]);

/* ============================================================================
 * 7. Finished (52 bytes) & RFC 8446 Section 4.4.4 MAC Computation
 * ============================================================================ */

/*@
  requires \valid_read(base_key + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \valid_read(transcript_hash + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \valid(verify_data_out + (0 .. TLS13_FINISHED_LEN - 1));
  requires \separated(verify_data_out + (0 .. TLS13_FINISHED_LEN - 1),
                      base_key + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \separated(verify_data_out + (0 .. TLS13_FINISHED_LEN - 1),
                      transcript_hash + (0 .. TLS13_SHA384_HASH_LEN - 1));
  terminates \true;
  exits \false;
  assigns verify_data_out[0 .. TLS13_FINISHED_LEN - 1];
*/
void tls13_compute_finished(const uint8_t base_key[TLS13_SHA384_HASH_LEN],
                            const uint8_t transcript_hash[TLS13_SHA384_HASH_LEN],
                            uint8_t verify_data_out[TLS13_FINISHED_LEN]);

/*@
  requires \valid_read(verify_data + (0 .. TLS13_FINISHED_LEN - 1));
  requires \valid(out + (0 .. TLS13_FINISHED_MSG_LEN - 1));
  requires \separated(out + (0 .. TLS13_FINISHED_MSG_LEN - 1),
                      verify_data + (0 .. TLS13_FINISHED_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. TLS13_FINISHED_MSG_LEN - 1];
  ensures out[0] == TLS13_HS_FINISHED &&
          Tls13Be24{Here}(out + 1) == TLS13_FINISHED_LEN;
  ensures \forall integer i; 0 <= i < TLS13_FINISHED_LEN ==>
    out[4 + i] == verify_data[i];
*/
void tls13_encode_finished(const uint8_t verify_data[TLS13_FINISHED_LEN],
                           uint8_t out[TLS13_FINISHED_MSG_LEN]);

/*@
  requires msg_len == TLS13_FINISHED_MSG_LEN ==>
    \valid_read(msg + (0 .. TLS13_FINISHED_MSG_LEN - 1));
  requires \valid(verify_data_out + (0 .. TLS13_FINISHED_LEN - 1));
  requires msg_len == TLS13_FINISHED_MSG_LEN ==>
    \separated(msg + (0 .. TLS13_FINISHED_MSG_LEN - 1),
               verify_data_out + (0 .. TLS13_FINISHED_LEN - 1));
  terminates \true;
  exits \false;
  assigns verify_data_out[0 .. TLS13_FINISHED_LEN - 1];
  ensures \result == TLS13_OK || \result == TLS13_ERR_DECODE;
  ensures \result == TLS13_OK <==>
    (msg_len == TLS13_FINISHED_MSG_LEN &&
     msg[0] == TLS13_HS_FINISHED &&
     Tls13Be24{Pre}(msg + 1) == TLS13_FINISHED_LEN);
  ensures \result == TLS13_OK ==>
    (\forall integer i; 0 <= i < TLS13_FINISHED_LEN ==>
      verify_data_out[i] == \at(msg[4 + i], Pre));
*/
int tls13_decode_finished(const uint8_t *msg,
                          uint32_t msg_len,
                          uint8_t verify_data_out[TLS13_FINISHED_LEN]);

/* ============================================================================
 * 8. KeyUpdate (5 bytes)
 * ============================================================================ */

/*@
  requires \valid(out + (0 .. TLS13_KEY_UPDATE_MSG_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. TLS13_KEY_UPDATE_MSG_LEN - 1];
  ensures \result == TLS13_OK || \result == TLS13_ERR_INVALID_ARG;
  ensures request_update >= 2U ==> \result == TLS13_ERR_INVALID_ARG;
  ensures request_update < 2U ==>
    (\result == TLS13_OK &&
     out[0] == TLS13_HS_KEY_UPDATE &&
     out[1] == 0U && out[2] == 0U && out[3] == 1U &&
     out[4] == request_update);
*/
int tls13_encode_key_update(uint8_t request_update,
                            uint8_t out[TLS13_KEY_UPDATE_MSG_LEN]);

/*@
  requires msg_len == TLS13_KEY_UPDATE_MSG_LEN ==>
    \valid_read(msg + (0 .. TLS13_KEY_UPDATE_MSG_LEN - 1));
  requires \valid(request_update_out);
  requires msg_len == TLS13_KEY_UPDATE_MSG_LEN ==>
    \separated(msg + (0 .. TLS13_KEY_UPDATE_MSG_LEN - 1), request_update_out);
  terminates \true;
  exits \false;
  assigns *request_update_out;
  ensures \result == TLS13_OK || \result == TLS13_ERR_DECODE;
  ensures (msg_len == TLS13_KEY_UPDATE_MSG_LEN && msg[4] >= 2U) ==>
    \result == TLS13_ERR_DECODE;
  ensures \result == TLS13_OK <==>
    (msg_len == TLS13_KEY_UPDATE_MSG_LEN &&
     msg[0] == TLS13_HS_KEY_UPDATE &&
     msg[1] == 0U && msg[2] == 0U && msg[3] == 1U &&
     msg[4] <= 1U);
  ensures \result == TLS13_OK ==>
    (*request_update_out == \at(msg[4], Pre) && *request_update_out <= 1U);
  ensures \result == TLS13_ERR_DECODE ==> *request_update_out == 0U;
*/
int tls13_decode_key_update(const uint8_t *msg,
                            uint32_t msg_len,
                            uint8_t *request_update_out);

/* ============================================================================
 * 9. Alert (2 bytes)
 * ============================================================================ */

/*@
  requires \valid(out + (0 .. TLS13_ALERT_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. TLS13_ALERT_LEN - 1];
  ensures out[0] == level && out[1] == description;
*/
void tls13_encode_alert(uint8_t level,
                        uint8_t description,
                        uint8_t out[TLS13_ALERT_LEN]);

/*@
  requires buf_len == TLS13_ALERT_LEN ==>
    \valid_read(buf + (0 .. TLS13_ALERT_LEN - 1));
  requires \valid(level_out);
  requires \valid(desc_out);
  requires \separated(level_out, desc_out);
  requires buf_len == TLS13_ALERT_LEN ==>
    \separated(buf + (0 .. TLS13_ALERT_LEN - 1), level_out, desc_out);
  terminates \true;
  exits \false;
  assigns *level_out, *desc_out;
  ensures \result == TLS13_OK || \result == TLS13_ERR_DECODE;
  ensures \result == TLS13_OK <==>
    (buf_len == TLS13_ALERT_LEN &&
     (buf[0] == TLS13_ALERT_WARNING || buf[0] == TLS13_ALERT_FATAL));
  ensures \result == TLS13_OK ==>
    (*level_out == \at(buf[0], Pre) &&
     (*level_out == TLS13_ALERT_WARNING || *level_out == TLS13_ALERT_FATAL) &&
     *desc_out == \at(buf[1], Pre));
  ensures \result == TLS13_ERR_DECODE ==>
    (*level_out == 0U && *desc_out == 0U);
*/
int tls13_decode_alert(const uint8_t *buf,
                       uint32_t buf_len,
                       uint8_t *level_out,
                       uint8_t *desc_out);

#endif /* TLS13_WIRE_SPEC_H */
