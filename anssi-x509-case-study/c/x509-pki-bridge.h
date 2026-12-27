/*
 * x509-pki-bridge.h -- Formally verified ISO C99 P-384 / SHA-384 PKI
 * cryptographic bridge between ANSSI x509-parser contexts and the verified
 * NIST P-384 ECDSA and FIPS 180-4 SHA-384 C99 libraries.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero ACSL axioms.
 */
#ifndef __X509_PKI_BRIDGE_H__
#define __X509_PKI_BRIDGE_H__

#include <stddef.h>

#include "x509-cert-parser.h"
#include "x509-crl-parser.h"
#include "p384_ecdsa_spec.h"
#include "sha384_spec.h"

/*@
  // Closed big-endian unsigned integer value of byte slice b[0 .. n - 1]
  logic integer x509_be_val{L}(u8 *b, integer n) =
    (n <= 0) ? 0 : x509_be_val{L}(b, n - 1) * 256 + b[n - 1];
*/

/*@
  requires (in != \null) ==> \valid_read(in + (0 .. 47));
  requires (out != \null) ==> \valid(out);
  requires \separated(in + (0 .. 47), out);
  terminates \true;
  exits \false;
  assigns *out;
  ensures \result <= 0;
  ensures (in == \null || out == \null) ==> \result < 0;
  ensures (\result == 0) ==> fe_valid(*out);
  ensures (\result == 0) ==> fe_val(*out) == x509_be_val(in, 48);
  ensures (\result == 0) ==> 0 <= x509_be_val(in, 48) < P384_MOD;
*/
int x509_p384_parse_canonical_fe(const u8 in[48], p384_fe_t *out);

/*@
  requires (der != \null && der_len > 0) ==> \valid_read(der + (0 .. der_len - 1));
  requires (out_sc != \null) ==> \valid(out_sc);
  requires (out_be48 != \null) ==> \valid(out_be48 + (0 .. 47));
  requires \separated(der + (0 .. der_len - 1), out_sc, out_be48 + (0 .. 47));
  terminates \true;
  exits \false;
  assigns *out_sc, out_be48[0 .. 47];
  ensures \result <= 0;
  ensures (der == \null || out_sc == \null || out_be48 == \null) ==> \result < 0;
  ensures (off > der_len || len > der_len - off || len == 0 || len > 49) ==> \result < 0;
  ensures (\result == 0) ==> (off <= der_len && 1 <= len <= 49 && len <= der_len - off);
  ensures (\result == 0 && len == 49) ==>
            (der[off] == 0 && (der[off + 1] & 0x80) != 0);
  ensures (\result == 0 && len > 1 && der[off] == 0) ==>
            ((der[off + 1] & 0x80) != 0);
  ensures (\result == 0 && !(len > 1 && der[off] == 0)) ==>
            ((der[off] & 0x80) == 0);
  ensures (\result == 0) ==> sc_valid(*out_sc);
  ensures (\result == 0) ==> 0 < sc_val(*out_sc) < N384_MOD;
  ensures (\result == 0) ==> sc_val(*out_sc) == x509_be_val(out_be48, 48);
  ensures (\result == 0) ==> 0 < x509_be_val(out_be48, 48) < N384_MOD;
*/
int x509_p384_parse_der_int_to_sc(const u8 *der, u32 der_len, u32 off, u32 len,
                                  p384_sc_t *out_sc, u8 out_be48[48]);

/*@
  requires (der != \null && der_len > 0) ==> \valid_read(der + (0 .. der_len - 1));
  requires (ctx != \null) ==> \valid_read(ctx);
  requires (out_Q != \null) ==> \valid(out_Q);
  requires \separated(der + (0 .. der_len - 1), ctx, out_Q);
  terminates \true;
  exits \false;
  assigns *out_Q;
  ensures \result <= 0;
  ensures (der == \null || ctx == \null || out_Q == \null || der_len < 97) ==> \result < 0;
  ensures (\result == 0) ==> ctx->spki_alg == SPKI_ALG_ECPUBKEY;
  ensures (\result == 0) ==> ctx->spki_alg_params.ecpubkey.curve == CURVE_SECP384R1;
  ensures (\result == 0) ==> ctx->spki_alg_params.ecpubkey.curve_order_bit_len == 384;
  ensures (\result == 0) ==> ctx->spki_alg_params.ecpubkey.compression == 0x04;
  ensures (\result == 0) ==> ctx->spki_alg_params.ecpubkey.ecc_raw_x_len == 48;
  ensures (\result == 0) ==> ctx->spki_alg_params.ecpubkey.ecc_raw_y_len == 48;
  ensures (\result == 0) ==>
            (ctx->spki_pub_key_start < ctx->spki_alg_params.ecpubkey.ecc_raw_x_off &&
             ctx->spki_alg_params.ecpubkey.ecc_raw_y_off ==
               ctx->spki_alg_params.ecpubkey.ecc_raw_x_off + 48 &&
             ctx->spki_alg_params.ecpubkey.ecc_raw_y_off + 48 <= der_len &&
             ctx->spki_alg_params.ecpubkey.ecc_raw_y_off + 48 ==
               ctx->spki_pub_key_start + ctx->spki_pub_key_len &&
             der[ctx->spki_alg_params.ecpubkey.ecc_raw_x_off - 1] == 0x04);
  ensures (\result == 0) ==> pt_valid(*out_Q);
  ensures (\result == 0) ==>
            fe_val(out_Q->x) ==
              x509_be_val(der + ctx->spki_alg_params.ecpubkey.ecc_raw_x_off, 48);
  ensures (\result == 0) ==>
            fe_val(out_Q->y) ==
              x509_be_val(der + ctx->spki_alg_params.ecpubkey.ecc_raw_y_off, 48);
  ensures (\result == 0) ==> fe_val(out_Q->z) == 1;
  ensures (\result == 0) ==> EC_IsPointAffine(fe_val(out_Q->x), fe_val(out_Q->y));
*/
int x509_p384_extract_spki_point(const u8 *der, u32 der_len,
                                 const cert_parsing_ctx *ctx,
                                 p384_point_t *out_Q);

/*@
  requires (der != \null && der_len > 0) ==> \valid_read(der + (0 .. der_len - 1));
  requires (Q != \null) ==> (\valid_read(Q) && pt_valid(*Q));
  requires (out_digest != \null) ==> \valid(out_digest + (0 .. 47));
  requires (out_r_be48 != \null) ==> \valid(out_r_be48 + (0 .. 47));
  requires (out_s_be48 != \null) ==> \valid(out_s_be48 + (0 .. 47));
  requires \separated(der + (0 .. der_len - 1), Q,
                      out_digest + (0 .. 47),
                      out_r_be48 + (0 .. 47),
                      out_s_be48 + (0 .. 47));
  terminates \true;
  exits \false;
  assigns out_digest[0 .. 47], out_r_be48[0 .. 47], out_s_be48[0 .. 47];
  ensures \result <= 0;
  ensures (der == \null || Q == \null || out_digest == \null ||
           out_r_be48 == \null || out_s_be48 == \null) ==> \result < 0;
  ensures (tbs_start > der_len || tbs_len == 0 || tbs_len > der_len - tbs_start ||
           tbs_len > SHA384_MAX_MSG_LEN) ==> \result < 0;
  ensures (\result == 0) ==>
            (tbs_start <= der_len && 0 < tbs_len <= der_len - tbs_start &&
             tbs_len <= SHA384_MAX_MSG_LEN);
  ensures (\result == 0) ==> 0 < x509_be_val(out_r_be48, 48) < N384_MOD;
  ensures (\result == 0) ==> 0 < x509_be_val(out_s_be48, 48) < N384_MOD;
  ensures (\result == 0) ==>
            ECDSA_Verify(x509_be_val(out_digest, 48),
                         x509_be_val(out_r_be48, 48),
                         x509_be_val(out_s_be48, 48),
                         fe_val(Q->x), fe_val(Q->y), fe_val(Q->z));
*/
int x509_p384_verify_tbs_sig(const u8 *der, u32 der_len,
                             u32 tbs_start, u32 tbs_len,
                             u32 r_off, u32 r_len,
                             u32 s_off, u32 s_len,
                             const p384_point_t *Q,
                             u8 out_digest[48],
                             u8 out_r_be48[48],
                             u8 out_s_be48[48]);

/*@
  requires (der != \null && der_len > 0) ==> \valid_read(der + (0 .. der_len - 1));
  requires (ctx != \null) ==> \valid_read(ctx);
  requires (issuer_Q != \null) ==> (\valid_read(issuer_Q) && pt_valid(*issuer_Q));
  requires (out_digest != \null) ==> \valid(out_digest + (0 .. 47));
  requires (out_r_be48 != \null) ==> \valid(out_r_be48 + (0 .. 47));
  requires (out_s_be48 != \null) ==> \valid(out_s_be48 + (0 .. 47));
  requires \separated(der + (0 .. der_len - 1), ctx, issuer_Q,
                      out_digest + (0 .. 47),
                      out_r_be48 + (0 .. 47),
                      out_s_be48 + (0 .. 47));
  terminates \true;
  exits \false;
  assigns out_digest[0 .. 47], out_r_be48[0 .. 47], out_s_be48[0 .. 47];
  ensures \result <= 0;
  ensures (der == \null || ctx == \null || issuer_Q == \null ||
           out_digest == \null || out_r_be48 == \null || out_s_be48 == \null) ==> \result < 0;
  ensures (\result == 0) ==> ctx->sig_alg == SIG_ALG_ECDSA;
  ensures (\result == 0) ==> ctx->hash_alg == HASH_ALG_SHA384;
  ensures (\result == 0) ==> 0 < x509_be_val(out_r_be48, 48) < N384_MOD;
  ensures (\result == 0) ==> 0 < x509_be_val(out_s_be48, 48) < N384_MOD;
  ensures (\result == 0) ==>
            ECDSA_Verify(x509_be_val(out_digest, 48),
                         x509_be_val(out_r_be48, 48),
                         x509_be_val(out_s_be48, 48),
                         fe_val(issuer_Q->x), fe_val(issuer_Q->y), fe_val(issuer_Q->z));
*/
int x509_p384_verify_cert_sig(const u8 *der, u32 der_len,
                              const cert_parsing_ctx *ctx,
                              const p384_point_t *issuer_Q,
                              u8 out_digest[48],
                              u8 out_r_be48[48],
                              u8 out_s_be48[48]);

/*@
  requires (der != \null && der_len > 0) ==> \valid_read(der + (0 .. der_len - 1));
  requires (ctx != \null) ==> \valid_read(ctx);
  requires (issuer_Q != \null) ==> (\valid_read(issuer_Q) && pt_valid(*issuer_Q));
  requires (out_digest != \null) ==> \valid(out_digest + (0 .. 47));
  requires (out_r_be48 != \null) ==> \valid(out_r_be48 + (0 .. 47));
  requires (out_s_be48 != \null) ==> \valid(out_s_be48 + (0 .. 47));
  requires \separated(der + (0 .. der_len - 1), ctx, issuer_Q,
                      out_digest + (0 .. 47),
                      out_r_be48 + (0 .. 47),
                      out_s_be48 + (0 .. 47));
  terminates \true;
  exits \false;
  assigns out_digest[0 .. 47], out_r_be48[0 .. 47], out_s_be48[0 .. 47];
  ensures \result <= 0;
  ensures (der == \null || ctx == \null || issuer_Q == \null ||
           out_digest == \null || out_r_be48 == \null || out_s_be48 == \null) ==> \result < 0;
  ensures (\result == 0) ==> ctx->sig_alg == SIG_ALG_ECDSA;
  ensures (\result == 0) ==> ctx->hash_alg == HASH_ALG_SHA384;
  ensures (\result == 0) ==> 0 < x509_be_val(out_r_be48, 48) < N384_MOD;
  ensures (\result == 0) ==> 0 < x509_be_val(out_s_be48, 48) < N384_MOD;
  ensures (\result == 0) ==>
            ECDSA_Verify(x509_be_val(out_digest, 48),
                         x509_be_val(out_r_be48, 48),
                         x509_be_val(out_s_be48, 48),
                         fe_val(issuer_Q->x), fe_val(issuer_Q->y), fe_val(issuer_Q->z));
*/
int x509_p384_verify_crl_sig(const u8 *der, u32 der_len,
                             const crl_parsing_ctx *ctx,
                             const p384_point_t *issuer_Q,
                             u8 out_digest[48],
                             u8 out_r_be48[48],
                             u8 out_s_be48[48]);

#endif /* __X509_PKI_BRIDGE_H__ */
