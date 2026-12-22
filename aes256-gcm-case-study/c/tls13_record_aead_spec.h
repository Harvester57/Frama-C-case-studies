/*
 * tls13_record_aead_spec.h -- Closed, zero-axiom ACSL specification and
 * verified ISO C99 API for Layer 4: IETF RFC 8446 Section 5.2 / 5.3 / 5.4
 * TLS 1.3 record protection (TLS_AES_256_GCM_SHA384, 0x1302).
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero axioms, zero nested C comments inside ACSL blocks.
 */
#ifndef TLS13_RECORD_AEAD_SPEC_H
#define TLS13_RECORD_AEAD_SPEC_H

#include "aes256_gcm_spec.h"

/*@
  // RFC 8446 Section 5.3 per-record nonce byte: iv XOR (0^32 || be64(seq))
  logic uint8_t TLS13_NonceByte{L}(uint8_t *iv, uint64_t seq, integer idx) =
    (idx < 0 || idx >= GCM_IV96_BYTES) ? (uint8_t)0 :
    (idx < 4)   ? iv[idx] :
    (idx == 4)  ? (uint8_t)(iv[4]  ^ (uint8_t)((seq >> 56U) & 0xFFULL)) :
    (idx == 5)  ? (uint8_t)(iv[5]  ^ (uint8_t)((seq >> 48U) & 0xFFULL)) :
    (idx == 6)  ? (uint8_t)(iv[6]  ^ (uint8_t)((seq >> 40U) & 0xFFULL)) :
    (idx == 7)  ? (uint8_t)(iv[7]  ^ (uint8_t)((seq >> 32U) & 0xFFULL)) :
    (idx == 8)  ? (uint8_t)(iv[8]  ^ (uint8_t)((seq >> 24U) & 0xFFULL)) :
    (idx == 9)  ? (uint8_t)(iv[9]  ^ (uint8_t)((seq >> 16U) & 0xFFULL)) :
    (idx == 10) ? (uint8_t)(iv[10] ^ (uint8_t)((seq >>  8U) & 0xFFULL)) :
                  (uint8_t)(iv[11] ^ (uint8_t)( seq         & 0xFFULL));

  // GCM J0 block for 96-bit TLS 1.3 nonce: nonce[0..11] || 0x00000001
  logic aes256_block_t TLS13_NonceJ0Block{L}(uint8_t *iv, uint64_t seq) =
    { AES256_SPEC_BLOCK \with
      .c0 = { AES256_SPEC_WORD \with
        .b0 = TLS13_NonceByte{L}(iv, seq, 0),  .b1 = TLS13_NonceByte{L}(iv, seq, 1),
        .b2 = TLS13_NonceByte{L}(iv, seq, 2),  .b3 = TLS13_NonceByte{L}(iv, seq, 3)  },
      .c1 = { AES256_SPEC_WORD \with
        .b0 = TLS13_NonceByte{L}(iv, seq, 4),  .b1 = TLS13_NonceByte{L}(iv, seq, 5),
        .b2 = TLS13_NonceByte{L}(iv, seq, 6),  .b3 = TLS13_NonceByte{L}(iv, seq, 7)  },
      .c2 = { AES256_SPEC_WORD \with
        .b0 = TLS13_NonceByte{L}(iv, seq, 8),  .b1 = TLS13_NonceByte{L}(iv, seq, 9),
        .b2 = TLS13_NonceByte{L}(iv, seq, 10), .b3 = TLS13_NonceByte{L}(iv, seq, 11) },
      .c3 = { AES256_SPEC_WORD \with
        .b0 = (uint8_t)0, .b1 = (uint8_t)0, .b2 = (uint8_t)0, .b3 = (uint8_t)1 } };

  // RFC 8446 Section 5.2 5-byte TLSCiphertext additional data validity
  predicate TLS13_AadValid{L}(uint8_t *aad, integer enc_len) =
    aad[0] == TLS13_CONTENT_TYPE_APPDATA &&
    aad[1] == TLS13_LEGACY_VER_HI &&
    aad[2] == TLS13_LEGACY_VER_LO &&
    aad[3] == (uint8_t)((enc_len >> 8) & 0xFF) &&
    aad[4] == (uint8_t)(enc_len & 0xFF);

  // RFC 8446 Section 5.4 TLSInnerPlaintext byte at index i: content || content_type || 0^pad
  logic uint8_t TLS13_InnerByte{L}(uint8_t *content, integer content_len,
                                   uint8_t content_type, integer i) =
    (i < content_len)  ? content[i] :
    (i == content_len) ? content_type :
                         (uint8_t)0;

  // Decrypted TLSInnerPlaintext byte at index i under AES-256-GCM GCTR
  logic uint8_t TLS13_DecryptedInnerByte{L}(uint8_t *key, uint8_t *iv, uint64_t seq,
                                            uint8_t *enc_in, integer i) =
    \let k_val  = AES256_KeyFromBytes{L}(key);
    \let j0_blk = TLS13_NonceJ0Block{L}(iv, seq);
    GCM_GctrByteKey{L}(k_val, GCM_Inc32Block(j0_blk), enc_in, i);

  // Expected AES-256-GCM authentication tag byte at index i for a TLS 1.3 record
  logic uint8_t TLS13_TagByte{L_key, L_rec}(
      uint8_t *key, uint8_t *iv, uint64_t seq,
      uint8_t *aad, uint8_t *ct, integer inner_len, integer i) =
    GCM_TagByteFromJ0{L_key, L_rec, L_rec}(
      key, TLS13_NonceJ0Block{L_key}(iv, seq),
      aad, TLS13_RECORD_AAD_BYTES, ct, inner_len, i);
*/

/*@
  requires \valid_read(iv + (0 .. GCM_IV96_BYTES - 1));
  requires \valid(nonce + (0 .. GCM_IV96_BYTES - 1));
  requires \separated(iv + (0 .. GCM_IV96_BYTES - 1),
                      nonce + (0 .. GCM_IV96_BYTES - 1));
  terminates \true;
  exits \false;
  assigns nonce[0 .. GCM_IV96_BYTES - 1];
  ensures nonce[0]  == iv[0];
  ensures nonce[1]  == iv[1];
  ensures nonce[2]  == iv[2];
  ensures nonce[3]  == iv[3];
  ensures nonce[4]  == (uint8_t)(iv[4]  ^ (uint8_t)((seq >> 56U) & 0xFFULL));
  ensures nonce[5]  == (uint8_t)(iv[5]  ^ (uint8_t)((seq >> 48U) & 0xFFULL));
  ensures nonce[6]  == (uint8_t)(iv[6]  ^ (uint8_t)((seq >> 40U) & 0xFFULL));
  ensures nonce[7]  == (uint8_t)(iv[7]  ^ (uint8_t)((seq >> 32U) & 0xFFULL));
  ensures nonce[8]  == (uint8_t)(iv[8]  ^ (uint8_t)((seq >> 24U) & 0xFFULL));
  ensures nonce[9]  == (uint8_t)(iv[9]  ^ (uint8_t)((seq >> 16U) & 0xFFULL));
  ensures nonce[10] == (uint8_t)(iv[10] ^ (uint8_t)((seq >>  8U) & 0xFFULL));
  ensures nonce[11] == (uint8_t)(iv[11] ^ (uint8_t)( seq         & 0xFFULL));
  ensures nonce[0]  == TLS13_NonceByte{Pre}(iv, seq, 0)  &&
          nonce[1]  == TLS13_NonceByte{Pre}(iv, seq, 1)  &&
          nonce[2]  == TLS13_NonceByte{Pre}(iv, seq, 2)  &&
          nonce[3]  == TLS13_NonceByte{Pre}(iv, seq, 3)  &&
          nonce[4]  == TLS13_NonceByte{Pre}(iv, seq, 4)  &&
          nonce[5]  == TLS13_NonceByte{Pre}(iv, seq, 5)  &&
          nonce[6]  == TLS13_NonceByte{Pre}(iv, seq, 6)  &&
          nonce[7]  == TLS13_NonceByte{Pre}(iv, seq, 7)  &&
          nonce[8]  == TLS13_NonceByte{Pre}(iv, seq, 8)  &&
          nonce[9]  == TLS13_NonceByte{Pre}(iv, seq, 9)  &&
          nonce[10] == TLS13_NonceByte{Pre}(iv, seq, 10) &&
          nonce[11] == TLS13_NonceByte{Pre}(iv, seq, 11);
  ensures \forall integer i; 0 <= i < GCM_IV96_BYTES ==>
    nonce[i] == TLS13_NonceByte{Pre}(iv, seq, i);
*/
void tls13_build_record_nonce(const uint8_t iv[12],
                              uint64_t seq,
                              uint8_t nonce[12]);

/*@
  requires \valid(aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  terminates \true;
  exits \false;
  assigns aad[0 .. TLS13_RECORD_AAD_BYTES - 1];
  ensures aad[0] == TLS13_CONTENT_TYPE_APPDATA;
  ensures aad[1] == TLS13_LEGACY_VER_HI;
  ensures aad[2] == TLS13_LEGACY_VER_LO;
  ensures aad[3] == (uint8_t)(enc_len >> 8);
  ensures aad[4] == (uint8_t)(enc_len & 0xFFU);
*/
void tls13_build_record_aad(uint16_t enc_len, uint8_t aad[5]);

/*@
  requires \valid(ctx);
  requires (content_len > 0 && content_len <= TLS13_MAX_PLAINTEXT_BYTES) ==>
    \valid_read(content + (0 .. content_len - 1));
  requires \valid(aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires \valid(enc_len_out);
  requires (content_len <= TLS13_MAX_PLAINTEXT_BYTES &&
            pad_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES - 1 - content_len) ==>
    \valid(enc_out + (0 .. content_len + pad_len + GCM_TAG_BYTES));
  requires \separated(ctx,
                      aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1),
                      enc_len_out);
  requires (content_len > 0 && content_len <= TLS13_MAX_PLAINTEXT_BYTES) ==>
    \separated(content + (0 .. content_len - 1),
               ctx,
               aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1),
               enc_len_out);
  requires (content_len <= TLS13_MAX_PLAINTEXT_BYTES &&
            pad_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES - 1 - content_len) ==>
    \separated(enc_out + (0 .. content_len + pad_len + GCM_TAG_BYTES),
               ctx,
               aad_out + (0 .. TLS13_RECORD_AAD_BYTES - 1),
               enc_len_out);
  requires (content_len > 0 && content_len <= TLS13_MAX_PLAINTEXT_BYTES &&
            pad_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES - 1 - content_len) ==>
    \separated(content + (0 .. content_len - 1),
               enc_out + (0 .. content_len + pad_len + GCM_TAG_BYTES));
  terminates \true;
  exits \false;
  assigns ctx->seq,
          aad_out[0 .. TLS13_RECORD_AAD_BYTES - 1],
          *enc_len_out,
          enc_out[0 .. ((content_len <= TLS13_MAX_PLAINTEXT_BYTES &&
                         pad_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES - 1 - content_len)
                        ? (integer)(content_len + pad_len + GCM_TAG_BYTES) : -1)];
  ensures \result == 0 || \result == -1;
  ensures (\old(ctx->seq) == UINT64_MAX ||
           content_type == 0 ||
           content_len > TLS13_MAX_PLAINTEXT_BYTES ||
           pad_len > TLS13_MAX_INNER_PLAINTEXT_BYTES - 1 - content_len) ==>
    (\result == -1 &&
     ctx->seq == \old(ctx->seq) &&
     *enc_len_out == 0 &&
     (\forall integer i; 0 <= i < TLS13_RECORD_AAD_BYTES ==> aad_out[i] == 0));
  ensures (\old(ctx->seq) < UINT64_MAX &&
           content_type != 0 &&
           content_len <= TLS13_MAX_PLAINTEXT_BYTES &&
           pad_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES - 1 - content_len) ==>
    (\let inner_len = content_len + 1 + pad_len;
     \let enc_len   = inner_len + GCM_TAG_BYTES;
     \result == 0 &&
     ctx->seq == \old(ctx->seq) + 1 &&
     *enc_len_out == enc_len &&
     enc_len <= TLS13_MAX_CIPHERTEXT_BYTES &&
     TLS13_AadValid{Here}(aad_out, enc_len));
  ensures (\old(ctx->seq) < UINT64_MAX &&
           content_type != 0 &&
           content_len <= TLS13_MAX_PLAINTEXT_BYTES &&
           pad_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES - 1 - content_len) ==>
    (\let inner_len = content_len + 1 + pad_len;
     \let k_val  = AES256_KeyFromBytes{Pre}(&ctx->key[0]);
     \let j0_blk = TLS13_NonceJ0Block{Pre}(&ctx->iv[0], \old(ctx->seq));
     \forall integer i; 0 <= i < inner_len ==>
       enc_out[i] == (uint8_t)(
         TLS13_InnerByte{Pre}(content, content_len, content_type, i) ^
         AES256_BlockByte(
           AES256_Encrypt(GCM_Add32Block(GCM_Inc32Block(j0_blk), i / 16), k_val),
           i % 16)));
  ensures (\old(ctx->seq) < UINT64_MAX &&
           content_type != 0 &&
           content_len <= TLS13_MAX_PLAINTEXT_BYTES &&
           pad_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES - 1 - content_len) ==>
    (\let inner_len = content_len + 1 + pad_len;
     \forall integer i; 0 <= i < GCM_TAG_BYTES ==>
       enc_out[inner_len + i] ==
         TLS13_TagByte{Pre, Here}(&ctx->key[0], &ctx->iv[0], \old(ctx->seq),
                                  aad_out, enc_out, inner_len, i));
*/
int tls13_record_protect(tls13_aead_ctx_t *ctx,
                         const uint8_t *content,
                         uint32_t content_len,
                         uint8_t content_type,
                         uint32_t pad_len,
                         uint8_t aad_out[5],
                         uint8_t *enc_out,
                         uint32_t *enc_len_out);

/*@
  requires \valid(ctx);
  requires \valid_read(aad + (0 .. TLS13_RECORD_AAD_BYTES - 1));
  requires (enc_len >= GCM_TAG_BYTES + 1 &&
            enc_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES + GCM_TAG_BYTES) ==>
    \valid_read(enc_in + (0 .. enc_len - 1));
  requires (enc_len >= GCM_TAG_BYTES + 1 &&
            enc_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES + GCM_TAG_BYTES) ==>
    \valid(content_out + (0 .. enc_len - GCM_TAG_BYTES - 1));
  requires \valid(content_len_out);
  requires \valid(content_type_out);
  requires \separated(ctx,
                      aad + (0 .. TLS13_RECORD_AAD_BYTES - 1),
                      content_len_out,
                      content_type_out);
  requires (enc_len >= GCM_TAG_BYTES + 1 &&
            enc_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES + GCM_TAG_BYTES) ==>
    \separated(enc_in + (0 .. enc_len - 1),
               ctx,
               content_out + (0 .. enc_len - GCM_TAG_BYTES - 1),
               content_len_out,
               content_type_out);
  requires (enc_len >= GCM_TAG_BYTES + 1 &&
            enc_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES + GCM_TAG_BYTES) ==>
    \separated(content_out + (0 .. enc_len - GCM_TAG_BYTES - 1),
               ctx,
               aad + (0 .. TLS13_RECORD_AAD_BYTES - 1),
               content_len_out,
               content_type_out);
  terminates \true;
  exits \false;
  assigns ctx->seq,
          content_out[0 .. ((enc_len >= GCM_TAG_BYTES + 1 &&
                             enc_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES + GCM_TAG_BYTES)
                            ? (integer)(enc_len - GCM_TAG_BYTES - 1) : -1)],
          *content_len_out,
          *content_type_out;
  ensures \result == 0 || \result == -1;
  ensures (\old(ctx->seq) == UINT64_MAX ||
           enc_len < GCM_TAG_BYTES + 1 ||
           enc_len > TLS13_MAX_INNER_PLAINTEXT_BYTES + GCM_TAG_BYTES) ==> \result == -1;
  ensures \result == -1 ==>
    (ctx->seq == \old(ctx->seq) &&
     *content_len_out == 0 &&
     *content_type_out == 0);
  ensures (\result == -1 &&
           enc_len >= GCM_TAG_BYTES + 1 &&
           enc_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES + GCM_TAG_BYTES) ==>
    (\forall integer i; 0 <= i < enc_len - GCM_TAG_BYTES ==> content_out[i] == 0);
  ensures (\old(ctx->seq) < UINT64_MAX &&
           enc_len >= GCM_TAG_BYTES + 1 &&
           enc_len <= TLS13_MAX_INNER_PLAINTEXT_BYTES + GCM_TAG_BYTES) ==>
    (\let inner_len = enc_len - GCM_TAG_BYTES;
     (\result == 0 <==>
       (TLS13_AadValid{Pre}(aad, enc_len) &&
        (\forall integer i; 0 <= i < GCM_TAG_BYTES ==>
          \at(enc_in[inner_len + i], Pre) ==
            TLS13_TagByte{Pre, Pre}(&ctx->key[0], &ctx->iv[0], \old(ctx->seq),
                                    aad, enc_in, inner_len, i)) &&
        (\exists integer k; 0 <= k < inner_len &&
          TLS13_DecryptedInnerByte{Pre}(&ctx->key[0], &ctx->iv[0], \old(ctx->seq),
                                        enc_in, k) != 0))));
  ensures \result == 0 ==>
    (\let inner_len = enc_len - GCM_TAG_BYTES;
     ctx->seq == \old(ctx->seq) + 1 &&
     *content_type_out != 0 &&
     *content_len_out < inner_len &&
     *content_len_out <= TLS13_MAX_PLAINTEXT_BYTES);
  ensures \result == 0 ==>
    (\let inner_len = enc_len - GCM_TAG_BYTES;
     *content_type_out ==
       TLS13_DecryptedInnerByte{Pre}(&ctx->key[0], &ctx->iv[0], \old(ctx->seq),
                                     enc_in, *content_len_out) &&
     (\forall integer k; *content_len_out < k < inner_len ==>
       TLS13_DecryptedInnerByte{Pre}(&ctx->key[0], &ctx->iv[0], \old(ctx->seq),
                                     enc_in, k) == 0));
  ensures \result == 0 ==>
    (\let inner_len = enc_len - GCM_TAG_BYTES;
     (\forall integer k; 0 <= k < *content_len_out ==>
       content_out[k] ==
         TLS13_DecryptedInnerByte{Pre}(&ctx->key[0], &ctx->iv[0], \old(ctx->seq),
                                       enc_in, k)) &&
     (\forall integer k; *content_len_out <= k < inner_len ==>
       content_out[k] == 0));
*/
int tls13_record_unprotect(tls13_aead_ctx_t *ctx,
                           const uint8_t aad[5],
                           const uint8_t *enc_in,
                           uint32_t enc_len,
                           uint8_t *content_out,
                           uint32_t *content_len_out,
                           uint8_t *content_type_out);

#endif /* TLS13_RECORD_AEAD_SPEC_H */
