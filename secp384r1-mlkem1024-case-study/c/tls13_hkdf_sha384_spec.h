/*
 * tls13_hkdf_sha384_spec.h -- Closed, zero-axiom ACSL specification and
 * verified C99 API for Layer 3: RFC 8446 Section 7.1 / 7.3 TLS 1.3
 * HKDF-SHA-384 key schedule (TLS_AES_256_GCM_SHA384, 0x1302) wired to
 * RFC 10024 SecP384r1MLKEM1024.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero axioms, zero nested C comments inside ACSL.
 */
#ifndef TLS13_HKDF_SHA384_SPEC_H
#define TLS13_HKDF_SHA384_SPEC_H

#include "secp384r1_mlkem1024_spec.h"
#include "hmac_hkdf_spec.h"

/*@
  // RFC 8446 Section 7.1 "tls13 " 6-byte ASCII label prefix
  logic uint8_t Tls13LabelPrefixByte(integer i) =
    (uint8_t)(
      (i == 0) ? 0x74 :
      ((i == 1) ? 0x6C :
      ((i == 2) ? 0x73 :
      ((i == 3) ? 0x31 :
      ((i == 4) ? 0x33 :
      ((i == 5) ? 0x20 : 0x00))))));

  // Closed balanced lookup for SHA-384("") = 38b060a751ac9638...898b95b
  logic uint8_t Tls13EmptySha384Byte(integer i) =
    (i < 0 || i >= 48) ? (uint8_t)0x00 :
      (uint8_t)(i < 24 ?
        (i < 12 ?
          (i < 6 ?
            (i < 3 ?
              (i < 1 ? 0x38 : (i < 2 ? 0xB0 : 0x60))
            : (i < 4 ? 0xA7 : (i < 5 ? 0x51 : 0xAC)))
          : (i < 9 ?
              (i < 7 ? 0x96 : (i < 8 ? 0x38 : 0x4C))
            : (i < 10 ? 0xD9 : (i < 11 ? 0x32 : 0x7E))))
        : (i < 18 ?
            (i < 15 ?
              (i < 13 ? 0xB1 : (i < 14 ? 0xB1 : 0xE3))
            : (i < 16 ? 0x6A : (i < 17 ? 0x21 : 0xFD)))
          : (i < 21 ?
              (i < 19 ? 0xB7 : (i < 20 ? 0x11 : 0x14))
            : (i < 22 ? 0xBE : (i < 23 ? 0x07 : 0x43)))))
      : (i < 36 ?
          (i < 30 ?
            (i < 27 ?
              (i < 25 ? 0x4C : (i < 26 ? 0x0C : 0xC7))
            : (i < 28 ? 0xBF : (i < 29 ? 0x63 : 0xF6)))
          : (i < 33 ?
              (i < 31 ? 0xE1 : (i < 32 ? 0xDA : 0x27))
            : (i < 34 ? 0x4E : (i < 35 ? 0xDE : 0xBF))))
        : (i < 42 ?
            (i < 39 ?
              (i < 37 ? 0xE7 : (i < 38 ? 0x6F : 0x65))
            : (i < 40 ? 0xFB : (i < 41 ? 0xD5 : 0x1A)))
          : (i < 45 ?
              (i < 43 ? 0xD2 : (i < 44 ? 0xF1 : 0x48))
            : (i < 46 ? 0x98 : (i < 47 ? 0xB9 : 0x5B))))));
*/

/*@
  requires idx < TLS13_SHA384_HASH_LEN;
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == Tls13EmptySha384Byte(idx);
*/
uint8_t tls13_empty_sha384_const(uint32_t idx);

/*@
  requires (label_len > 0 && label_len <= TLS13_MAX_LABEL_LEN) ==>
    \valid_read(label + (0 .. label_len - 1));
  requires (ctx_len > 0 && ctx_len <= TLS13_MAX_CONTEXT_LEN) ==>
    \valid_read(ctx + (0 .. ctx_len - 1));
  requires \valid(out + (0 .. TLS13_HKDF_LABEL_MAX_BYTES - 1));
  requires \valid(out_len);
  requires \separated(out + (0 .. TLS13_HKDF_LABEL_MAX_BYTES - 1), out_len);
  requires (label_len > 0 && label_len <= TLS13_MAX_LABEL_LEN) ==>
    \separated(label + (0 .. label_len - 1),
               out + (0 .. TLS13_HKDF_LABEL_MAX_BYTES - 1),
               out_len);
  requires (ctx_len > 0 && ctx_len <= TLS13_MAX_CONTEXT_LEN) ==>
    \separated(ctx + (0 .. ctx_len - 1),
               out + (0 .. TLS13_HKDF_LABEL_MAX_BYTES - 1),
               out_len);
  terminates \true;
  exits \false;
  assigns out[0 .. TLS13_HKDF_LABEL_MAX_BYTES - 1], *out_len;
  ensures (label_len > TLS13_MAX_LABEL_LEN || ctx_len > TLS13_MAX_CONTEXT_LEN) ==>
    (\result == -1 && *out_len == 0);
  ensures (label_len <= TLS13_MAX_LABEL_LEN && ctx_len <= TLS13_MAX_CONTEXT_LEN) ==>
    (\result == 0 &&
     *out_len == 10 + label_len + ctx_len &&
     *out_len <= TLS13_HKDF_LABEL_MAX_BYTES &&
     out[0] == (uint8_t)(length >> 8) &&
     out[1] == (uint8_t)(length & 0xFFU) &&
     out[2] == (uint8_t)(6 + label_len) &&
     (\forall integer i; 0 <= i < 6 ==> out[3 + i] == Tls13LabelPrefixByte(i)) &&
     (\forall integer i; 0 <= i < label_len ==> out[9 + i] == label[i]) &&
     out[9 + label_len] == (uint8_t)ctx_len &&
     (\forall integer i; 0 <= i < ctx_len ==> out[10 + label_len + i] == ctx[i]));
*/
int tls13_build_hkdf_label(uint16_t length,
                           const uint8_t *label,
                           uint32_t label_len,
                           const uint8_t *ctx,
                           uint32_t ctx_len,
                           uint8_t out[520],
                           uint32_t *out_len);

/*@
  requires \valid_read(secret + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires (label_len > 0 && label_len <= TLS13_MAX_LABEL_LEN) ==>
    \valid_read(label + (0 .. label_len - 1));
  requires (ctx_len > 0 && ctx_len <= TLS13_MAX_CONTEXT_LEN) ==>
    \valid_read(ctx + (0 .. ctx_len - 1));
  requires (out_len > 0 && out_len <= HKDF_MAX_OKM_LEN) ==>
    \valid(out + (0 .. out_len - 1));
  requires (out_len > 0 && out_len <= HKDF_MAX_OKM_LEN) ==>
    \separated(secret + (0 .. TLS13_SHA384_HASH_LEN - 1),
               out + (0 .. out_len - 1));
  requires (label_len > 0 && label_len <= TLS13_MAX_LABEL_LEN &&
            out_len > 0 && out_len <= HKDF_MAX_OKM_LEN) ==>
    \separated(label + (0 .. label_len - 1), out + (0 .. out_len - 1));
  requires (ctx_len > 0 && ctx_len <= TLS13_MAX_CONTEXT_LEN &&
            out_len > 0 && out_len <= HKDF_MAX_OKM_LEN) ==>
    \separated(ctx + (0 .. ctx_len - 1), out + (0 .. out_len - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. ((out_len > 0 && out_len <= HKDF_MAX_OKM_LEN) ? (integer)out_len - 1 : -1)];
  ensures (label_len > TLS13_MAX_LABEL_LEN ||
           ctx_len > TLS13_MAX_CONTEXT_LEN ||
           out_len > HKDF_MAX_OKM_LEN) ==> \result == -1;
  ensures (label_len <= TLS13_MAX_LABEL_LEN &&
           ctx_len <= TLS13_MAX_CONTEXT_LEN &&
           out_len <= HKDF_MAX_OKM_LEN) ==> \result == 0;
*/
int tls13_hkdf_expand_label(const uint8_t secret[48],
                            const uint8_t *label,
                            uint32_t label_len,
                            const uint8_t *ctx,
                            uint32_t ctx_len,
                            uint8_t *out,
                            uint32_t out_len);

/*@
  requires \valid_read(secret + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires (label_len > 0 && label_len <= TLS13_MAX_LABEL_LEN) ==>
    \valid_read(label + (0 .. label_len - 1));
  requires \valid_read(transcript_hash + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \valid(out + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \separated(secret + (0 .. TLS13_SHA384_HASH_LEN - 1),
                      out + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \separated(transcript_hash + (0 .. TLS13_SHA384_HASH_LEN - 1),
                      out + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires (label_len > 0 && label_len <= TLS13_MAX_LABEL_LEN) ==>
    \separated(label + (0 .. label_len - 1),
               out + (0 .. TLS13_SHA384_HASH_LEN - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. TLS13_SHA384_HASH_LEN - 1];
  ensures label_len > TLS13_MAX_LABEL_LEN ==> \result == -1;
  ensures label_len <= TLS13_MAX_LABEL_LEN ==> \result == 0;
*/
int tls13_derive_secret(const uint8_t secret[48],
                        const uint8_t *label,
                        uint32_t label_len,
                        const uint8_t transcript_hash[48],
                        uint8_t out[48]);

/*@
  requires \valid_read(traffic_secret + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \valid(out);
  requires \separated(traffic_secret + (0 .. TLS13_SHA384_HASH_LEN - 1), out);
  terminates \true;
  exits \false;
  assigns *out;
  ensures \result == 0;
*/
int tls13_derive_traffic_keys(const uint8_t traffic_secret[48],
                              tls13_traffic_keys_t *out);

/*@
  requires psk_len <= HKDF_MAX_IKM_LEN;
  requires psk_len > 0 ==> \valid_read(psk + (0 .. psk_len - 1));
  requires \valid_read(hybrid_ss + (0 .. HYBRID_SS_BYTES - 1));
  requires \valid_read(ch_sh_hash + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \valid(out);
  requires psk_len > 0 ==> \separated(psk + (0 .. psk_len - 1), out);
  requires \separated(hybrid_ss + (0 .. HYBRID_SS_BYTES - 1), out);
  requires \separated(ch_sh_hash + (0 .. TLS13_SHA384_HASH_LEN - 1), out);
  terminates \true;
  exits \false;
  assigns *out;
  ensures \result == 0;
*/
int tls13_derive_handshake_keys(const uint8_t *psk,
                                uint32_t psk_len,
                                const uint8_t hybrid_ss[80],
                                const uint8_t ch_sh_hash[48],
                                tls13_handshake_keys_t *out);

/*@
  requires \valid_read(handshake_secret + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \valid_read(sf_hash + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \valid(out);
  requires \separated(handshake_secret + (0 .. TLS13_SHA384_HASH_LEN - 1), out);
  requires \separated(sf_hash + (0 .. TLS13_SHA384_HASH_LEN - 1), out);
  terminates \true;
  exits \false;
  assigns *out;
  ensures \result == 0;
*/
int tls13_derive_app_keys(const uint8_t handshake_secret[48],
                          const uint8_t sf_hash[48],
                          tls13_app_keys_t *out);

/*@
  requires \valid_read(server_ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid_read(mlkem_m + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid_read(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  requires psk_len <= HKDF_MAX_IKM_LEN;
  requires psk_len > 0 ==> \valid_read(psk + (0 .. psk_len - 1));
  requires \valid_read(ch_sh_hash + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \valid(server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1));
  requires \valid(hs_out);
  requires \separated(server_ec_sk + (0 .. P384_SCALAR_BYTES - 1),
                      server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      hs_out);
  requires \separated(mlkem_m + (0 .. MLKEM_SEED_BYTES - 1),
                      server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      hs_out);
  requires \separated(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1),
                      server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      hs_out);
  requires psk_len > 0 ==>
    \separated(psk + (0 .. psk_len - 1),
               server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
               hs_out);
  requires \separated(ch_sh_hash + (0 .. TLS13_SHA384_HASH_LEN - 1),
                      server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      hs_out);
  terminates \true;
  exits \false;
  assigns server_share[0 .. HYBRID_SERVER_SHARE_BYTES - 1], *hs_out;
  ensures \result == 0 || \result == -1;
  ensures !Bytes48ValidScalar{Pre}(server_ec_sk) ==> \result == -1;
  ensures !HybridClientShareValid{Pre}(client_share) ==> \result == -1;
*/
int secp384r1_mlkem1024_tls13_server_derive(
    const uint8_t server_ec_sk[48],
    const uint8_t mlkem_m[32],
    const uint8_t client_share[1665],
    const uint8_t *psk,
    uint32_t psk_len,
    const uint8_t ch_sh_hash[48],
    uint8_t server_share[1665],
    tls13_handshake_keys_t *hs_out);

/*@
  requires \valid_read(client_ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid_read(mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  requires \valid_read(server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1));
  requires psk_len <= HKDF_MAX_IKM_LEN;
  requires psk_len > 0 ==> \valid_read(psk + (0 .. psk_len - 1));
  requires \valid_read(ch_sh_hash + (0 .. TLS13_SHA384_HASH_LEN - 1));
  requires \valid(hs_out);
  requires \separated(client_ec_sk + (0 .. P384_SCALAR_BYTES - 1), hs_out);
  requires \separated(mlkem_dk + (0 .. MLKEM_DK_BYTES - 1), hs_out);
  requires \separated(server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1), hs_out);
  requires psk_len > 0 ==> \separated(psk + (0 .. psk_len - 1), hs_out);
  requires \separated(ch_sh_hash + (0 .. TLS13_SHA384_HASH_LEN - 1), hs_out);
  terminates \true;
  exits \false;
  assigns *hs_out;
  ensures \result == 0 || \result == -1;
  ensures !Bytes48ValidScalar{Pre}(client_ec_sk) ==> \result == -1;
  ensures !UncompressedPointValid{Pre}(server_share) ==> \result == -1;
*/
int secp384r1_mlkem1024_tls13_client_derive(
    const uint8_t client_ec_sk[48],
    const uint8_t mlkem_dk[3168],
    const uint8_t server_share[1665],
    const uint8_t *psk,
    uint32_t psk_len,
    const uint8_t ch_sh_hash[48],
    tls13_handshake_keys_t *hs_out);

#endif /* TLS13_HKDF_SHA384_SPEC_H */
