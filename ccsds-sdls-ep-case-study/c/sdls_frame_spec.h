/*
 * sdls_frame_spec.h -- Closed, axiom-free ACSL specification and verified ISO
 * C99 API for Layer 2: CCSDS 232.0-B-4 TC Primary Header codec and CCSDS
 * 355.0-B-2 TC / TM ApplySecurity & ProcessSecurity with AES-256-GCM,
 * primary-header AAD bitmasks (ABM), CRC-16-CCITT FECF, strict underflow &
 * secondary-header bounds, and fail-closed anti-replay protection.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero bitfields, zero ACSL axioms, zero nested C comments inside ACSL blocks.
 */
#ifndef SDLS_FRAME_SPEC_H
#define SDLS_FRAME_SPEC_H

#include "sdls_sa_spec.h"

/* Maximum plaintext payload capacities for TC and TM protected frames */
#define SDLS_TC_MAX_PT_BYTES \
  (SDLS_TC_MAX_FRAME_BYTES - SDLS_TC_AAD_BYTES)
#define SDLS_TM_MAX_PT_BYTES \
  (SDLS_TM_FRAME_BYTES - SDLS_TM_HDR_BYTES - SDLS_SEC_HDR_BYTES - SDLS_TM_FECF_BYTES)

/*@
  // CCSDS 232.0-B-4 TC Primary Header field bounds (both Type-D and Type-C)
  predicate SdlsTcHdrEncodable(sdls_tc_hdr_t h) =
    h.tfvn == 0 &&
    h.bypass <= 1 &&
    h.ctrl_cmd <= 1 &&
    h.spare == 0 &&
    h.scid <= 0x3FF &&
    h.vcid <= 63 &&
    h.frame_len <= 0x3FF;

  // SDLS-eligible TC Primary Header (Type-D data frame: ctrl_cmd == 0)
  predicate SdlsTcHdrValid(sdls_tc_hdr_t h) =
    SdlsTcHdrEncodable(h) &&
    h.ctrl_cmd == 0;

  // Big-endian wire bytes 0..3 of a CCSDS 232.0-B-4 TC Primary Header
  logic uint8_t SdlsTcHdrByte0(sdls_tc_hdr_t h) =
    (uint8_t)(((integer)h.tfvn * 64) +
              ((integer)h.bypass * 32) +
              ((integer)h.ctrl_cmd * 16) +
              ((integer)h.spare * 4) +
              ((integer)h.scid / 256));

  logic uint8_t SdlsTcHdrByte1(sdls_tc_hdr_t h) =
    (uint8_t)((integer)h.scid % 256);

  logic uint8_t SdlsTcHdrByte2(sdls_tc_hdr_t h) =
    (uint8_t)(((integer)h.vcid * 4) + ((integer)h.frame_len / 256));

  logic uint8_t SdlsTcHdrByte3(sdls_tc_hdr_t h) =
    (uint8_t)((integer)h.frame_len % 256);

  // SP 800-38D J0 block for 96-bit SDLS nonce: iv_prefix[0..7] || BE32(arsn) || 0x00000001
  logic aes256_block_t SdlsNonceJ0Block{L}(uint8_t *iv_prefix, uint32_t arsn) =
    { AES256_SPEC_BLOCK \with
      .c0 = { AES256_SPEC_WORD \with
        .b0 = iv_prefix[0], .b1 = iv_prefix[1],
        .b2 = iv_prefix[2], .b3 = iv_prefix[3] },
      .c1 = { AES256_SPEC_WORD \with
        .b0 = iv_prefix[4], .b1 = iv_prefix[5],
        .b2 = iv_prefix[6], .b3 = iv_prefix[7] },
      .c2 = { AES256_SPEC_WORD \with
        .b0 = (uint8_t)((arsn >> 24U) & 0xFFU),
        .b1 = (uint8_t)((arsn >> 16U) & 0xFFU),
        .b2 = (uint8_t)((arsn >>  8U) & 0xFFU),
        .b3 = (uint8_t)( arsn         & 0xFFU) },
      .c3 = { AES256_SPEC_WORD \with
        .b0 = (uint8_t)0, .b1 = (uint8_t)0,
        .b2 = (uint8_t)0, .b3 = (uint8_t)1 } };

  // Expected AES-256-GCM tag byte for a TC frame (TC ABM is all 0xFF)
  logic uint8_t SdlsTcTagByte{L_key, L_iv, L_frame}(
      uint8_t *key, uint8_t *iv_prefix, uint32_t arsn,
      uint8_t *frame, integer aad_len,
      uint8_t *ct, integer ct_len, integer i) =
    GCM_TagByteFromJ0{L_key, L_frame, L_frame}(
      key, SdlsNonceJ0Block{L_iv}(iv_prefix, arsn),
      frame, aad_len, ct, ct_len, i);

  // TM primary-header ABM-masked byte with zero padding for GHASH
  logic uint8_t SdlsTmAadByte{L}(uint8_t *frame, integer len, integer off) =
    (off >= len) ? (uint8_t)0 :
    (off == 0)   ? (uint8_t)(frame[0] & SDLS_TM_ABM_B0) :
    (off == 1)   ? (uint8_t)(frame[1] & SDLS_TM_ABM_B1) :
    (off == 2)   ? (uint8_t)(frame[2] & SDLS_TM_ABM_B2) :
    (off == 3)   ? (uint8_t)(frame[3] & SDLS_TM_ABM_B3) :
    (off == 4)   ? (uint8_t)(frame[4] & SDLS_TM_ABM_B4) :
    (off == 5)   ? (uint8_t)(frame[5] & SDLS_TM_ABM_B5) :
                   frame[off];

  logic uint64_t SdlsTmAadU64BE{L}(uint8_t *frame, integer len, integer off) =
    (uint64_t)(
      ((integer)SdlsTmAadByte{L}(frame, len, off + 0) * 72057594037927936) +
      ((integer)SdlsTmAadByte{L}(frame, len, off + 1) * 281474976710656)   +
      ((integer)SdlsTmAadByte{L}(frame, len, off + 2) * 1099511627776)     +
      ((integer)SdlsTmAadByte{L}(frame, len, off + 3) * 4294967296)        +
      ((integer)SdlsTmAadByte{L}(frame, len, off + 4) * 16777216)          +
      ((integer)SdlsTmAadByte{L}(frame, len, off + 5) * 65536)             +
      ((integer)SdlsTmAadByte{L}(frame, len, off + 6) * 256)               +
       (integer)SdlsTmAadByte{L}(frame, len, off + 7));

  logic gf128_t SdlsTmGhashAbsorb{L}(gf128_t h, gf128_t y, uint8_t *frame,
                                     integer len, integer nblocks) =
    (nblocks <= 0) ? y :
      \let prev = SdlsTmGhashAbsorb{L}(h, y, frame, len, nblocks - 1);
      \let off  = (nblocks - 1) * 16;
      \let bhi  = SdlsTmAadU64BE{L}(frame, len, off);
      \let blo  = SdlsTmAadU64BE{L}(frame, len, off + 8);
      \let x    = { prev \with .hi = (uint64_t)(prev.hi ^ bhi),
                               .lo = (uint64_t)(prev.lo ^ blo) };
      GF128_Mul(x, h);

  // Expected AES-256-GCM tag byte for a TM frame under TM ABM bitmask
  logic uint8_t SdlsTmTagByte{L_key, L_iv, L_frame}(
      uint8_t *key, uint8_t *iv_prefix, uint32_t arsn,
      uint8_t *frame, integer aad_len,
      uint8_t *ct, integer ct_len, integer i) =
    \let k_val = AES256_KeyFromBytes{L_key}(key);
    \let h_gf  = GCM_HashSubkey{L_key}(key);
    \let j0    = SdlsNonceJ0Block{L_iv}(iv_prefix, arsn);
    \let y0    = GF128_Zero(h_gf);
    \let y1    = SdlsTmGhashAbsorb{L_frame}(h_gf, y0, frame, aad_len, GHASH_NumBlocks(aad_len));
    \let y2    = GHASH_Absorb{L_frame}(h_gf, y1, ct, ct_len, GHASH_NumBlocks(ct_len));
    \let s_gf  = GHASH_AbsorbLenBlock(h_gf, y2, aad_len, ct_len);
    (uint8_t)(GF128_Byte(s_gf, i) ^ AES256_BlockByte(AES256_Encrypt(j0, k_val), i));

  // Closed cryptographic authenticity + decryption postcondition for TC frames
  predicate SdlsTcCryptoOk{L_key, L_iv, L_frame, L_pt}(
      uint8_t svc, uint8_t *key, uint8_t *iv_prefix, uint32_t rx_arsn,
      uint8_t *sec_frame, integer pt_len, uint8_t *pt_out) =
    ((svc == SDLS_SVC_CLEAR || svc == SDLS_SVC_AUTH) ==>
      (\forall integer i; 0 <= i < pt_len ==>
        \at(pt_out[i], L_pt) == \at(sec_frame[SDLS_TC_AAD_BYTES + i], L_frame))) &&
    ((svc == SDLS_SVC_ENC || svc == SDLS_SVC_AEAD) ==>
      (\let k_val = AES256_KeyFromBytes{L_key}(key);
       \let j0    = SdlsNonceJ0Block{L_iv}(iv_prefix, rx_arsn);
       \forall integer i; 0 <= i < pt_len ==>
         \at(pt_out[i], L_pt) == GCM_GctrByteKey{L_frame}(k_val, GCM_Inc32Block(j0),
                                                          sec_frame + SDLS_TC_AAD_BYTES, i))) &&
    (svc == SDLS_SVC_AUTH ==>
      (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
        \at(sec_frame[SDLS_TC_AAD_BYTES + pt_len + i], L_frame) ==
          SdlsTcTagByte{L_key, L_iv, L_frame}(key, iv_prefix, rx_arsn,
                                              sec_frame, SDLS_TC_AAD_BYTES + pt_len,
                                              (uint8_t *)\null, 0, i))) &&
    (svc == SDLS_SVC_AEAD ==>
      (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
        \at(sec_frame[SDLS_TC_AAD_BYTES + pt_len + i], L_frame) ==
          SdlsTcTagByte{L_key, L_iv, L_frame}(key, iv_prefix, rx_arsn,
                                              sec_frame, SDLS_TC_AAD_BYTES,
                                              sec_frame + SDLS_TC_AAD_BYTES, pt_len, i)));

  // Closed cryptographic authenticity + decryption postcondition for TM frames
  predicate SdlsTmCryptoOk{L_key, L_iv, L_frame, L_pt}(
      uint8_t svc, uint8_t *key, uint8_t *iv_prefix, uint32_t rx_arsn,
      uint8_t *frame, integer data_off, integer mac_off, uint8_t *pt_out) =
    ((svc == SDLS_SVC_CLEAR || svc == SDLS_SVC_AUTH) ==>
      (\forall integer i; 0 <= i < mac_off - data_off ==>
        \at(pt_out[i], L_pt) == \at(frame[data_off + i], L_frame))) &&
    ((svc == SDLS_SVC_ENC || svc == SDLS_SVC_AEAD) ==>
      (\let k_val = AES256_KeyFromBytes{L_key}(key);
       \let j0    = SdlsNonceJ0Block{L_iv}(iv_prefix, rx_arsn);
       \forall integer i; 0 <= i < mac_off - data_off ==>
         \at(pt_out[i], L_pt) == GCM_GctrByteKey{L_frame}(k_val, GCM_Inc32Block(j0),
                                                          frame + data_off, i))) &&
    (svc == SDLS_SVC_AUTH ==>
      (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
        \at(frame[mac_off + i], L_frame) ==
          SdlsTmTagByte{L_key, L_iv, L_frame}(key, iv_prefix, rx_arsn,
                                              frame, mac_off,
                                              (uint8_t *)\null, 0, i))) &&
    (svc == SDLS_SVC_AEAD ==>
      (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
        \at(frame[mac_off + i], L_frame) ==
          SdlsTmTagByte{L_key, L_iv, L_frame}(key, iv_prefix, rx_arsn,
                                              frame, data_off,
                                              frame + data_off, mac_off - data_off, i)));
*/

/* ============================================================================
 * Public Verified C99 API Contracts (Layer 2)
 * ============================================================================ */

/*@
  requires (buf_len >= SDLS_TC_HDR_BYTES && buf_len <= SDLS_TC_MAX_FRAME_BYTES) ==>
    \valid_read(buf + (0 .. SDLS_TC_HDR_BYTES - 1));
  requires \valid(hdr);
  requires (buf_len >= SDLS_TC_HDR_BYTES && buf_len <= SDLS_TC_MAX_FRAME_BYTES) ==>
    \separated(buf + (0 .. SDLS_TC_HDR_BYTES - 1), hdr);
  terminates \true;
  exits \false;
  assigns *hdr;
  ensures buf_len < SDLS_TC_HDR_BYTES ==> \result == SDLS_ERR_FRAME_TOO_SHORT;
  ensures buf_len > SDLS_TC_MAX_FRAME_BYTES ==> \result == SDLS_ERR_FRAME_TOO_LONG;
  ensures \result == SDLS_OK ==>
    (SDLS_TC_HDR_BYTES <= buf_len <= SDLS_TC_MAX_FRAME_BYTES &&
     SdlsTcHdrValid(*hdr) &&
     (integer)hdr->frame_len + 1 == (integer)buf_len &&
     SdlsTcHdrByte0(*hdr) == buf[0] &&
     SdlsTcHdrByte1(*hdr) == buf[1] &&
     SdlsTcHdrByte2(*hdr) == buf[2] &&
     SdlsTcHdrByte3(*hdr) == buf[3] &&
     hdr->frame_seq_num == buf[4]);
*/
int32_t sdls_tc_parse_hdr(const uint8_t *buf,
                          uint32_t buf_len,
                          sdls_tc_hdr_t *hdr);

/*@
  requires \valid_read(hdr);
  requires \valid(out + (0 .. SDLS_TC_HDR_BYTES - 1));
  requires \separated(hdr, out + (0 .. SDLS_TC_HDR_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. SDLS_TC_HDR_BYTES - 1];
  ensures !SdlsTcHdrEncodable(*hdr) ==> \result == SDLS_ERR_INVALID_HEADER;
  ensures SdlsTcHdrEncodable(*hdr) ==>
    (\result == SDLS_OK &&
     out[0] == SdlsTcHdrByte0(*hdr) &&
     out[0] < 64 &&
     out[1] == SdlsTcHdrByte1(*hdr) &&
     out[2] == SdlsTcHdrByte2(*hdr) &&
     out[3] == SdlsTcHdrByte3(*hdr) &&
     out[4] == hdr->frame_seq_num);
*/
int32_t sdls_tc_encode_hdr(const sdls_tc_hdr_t *hdr,
                           uint8_t out[SDLS_TC_HDR_BYTES]);

/*@
  requires \valid(ctx);
  requires (plain_len >= SDLS_TC_HDR_BYTES && plain_len <= SDLS_TC_MAX_FRAME_BYTES) ==>
    \valid_read(plain_frame + (0 .. plain_len - 1));
  requires \valid(sec_out + (0 .. SDLS_TC_MAX_FRAME_BYTES - 1));
  requires \valid(sec_len_out);
  requires \separated(ctx,
                      sec_out + (0 .. SDLS_TC_MAX_FRAME_BYTES - 1),
                      sec_len_out);
  requires (plain_len >= SDLS_TC_HDR_BYTES && plain_len <= SDLS_TC_MAX_FRAME_BYTES) ==>
    \separated(plain_frame + (0 .. plain_len - 1),
               ctx,
               sec_out + (0 .. SDLS_TC_MAX_FRAME_BYTES - 1),
               sec_len_out);
  requires SdlsCtxValid(ctx);
  terminates \true;
  exits \false;
  assigns ctx->sas[0 .. SDLS_MAX_SAS - 1].arsn,
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag,
          sec_out[0 .. SDLS_TC_MAX_FRAME_BYTES - 1],
          *sec_len_out;
  ensures SdlsCtxValid(ctx);
  ensures plain_len < SDLS_TC_HDR_BYTES ==> \result == SDLS_ERR_FRAME_TOO_SHORT;
  ensures plain_len > SDLS_TC_MAX_FRAME_BYTES ==> \result == SDLS_ERR_FRAME_TOO_LONG;
  ensures \result != SDLS_OK ==>
    (*sec_len_out == 0 &&
     (\forall integer i; 0 <= i < SDLS_MAX_SAS ==>
       ctx->sas[i].arsn == \old(ctx->sas[i].arsn)));
  ensures \result == SDLS_OK ==>
    (SDLS_TC_AAD_BYTES <= *sec_len_out <= SDLS_TC_MAX_FRAME_BYTES &&
     (sec_out[0] >> 6) == 0 &&
     (\exists integer s;
       0 <= s < SDLS_MAX_SAS &&
       \old(ctx->sas[s].sa_state) == SA_OPERATIONAL &&
       \old(ctx->sas[s].arsn) < 4294967295 &&
       ctx->sas[s].arsn == \old(ctx->sas[s].arsn) + 1 &&
       (\forall integer i; 0 <= i < SDLS_MAX_SAS && i != s ==>
         ctx->sas[i].arsn == \old(ctx->sas[i].arsn)) &&
       sec_out[5]  == (uint8_t)(s / 256) &&
       sec_out[6]  == (uint8_t)(s % 256) &&
       sec_out[7]  == (uint8_t)((ctx->sas[s].arsn >> 24U) & 0xFFU) &&
       sec_out[8]  == (uint8_t)((ctx->sas[s].arsn >> 16U) & 0xFFU) &&
       sec_out[9]  == (uint8_t)((ctx->sas[s].arsn >>  8U) & 0xFFU) &&
       sec_out[10] == (uint8_t)( ctx->sas[s].arsn         & 0xFFU)));
*/
int32_t sdls_tc_apply_security(sdls_ctx_t *ctx,
                               const uint8_t *plain_frame,
                               uint32_t plain_len,
                               uint8_t *sec_out,
                               uint32_t *sec_len_out);

/*@
  requires \valid(ctx);
  requires (sec_len >= SDLS_TC_HDR_BYTES && sec_len <= SDLS_TC_MAX_FRAME_BYTES) ==>
    \valid_read(sec_frame + (0 .. sec_len - 1));
  requires \valid(hdr_out);
  requires \valid(spi_out);
  requires \valid(pt_out + (0 .. SDLS_TC_MAX_PT_BYTES - 1));
  requires \valid(pt_len_out);
  requires \separated(ctx,
                      hdr_out,
                      spi_out,
                      pt_out + (0 .. SDLS_TC_MAX_PT_BYTES - 1),
                      pt_len_out);
  requires (sec_len >= SDLS_TC_HDR_BYTES && sec_len <= SDLS_TC_MAX_FRAME_BYTES) ==>
    \separated(sec_frame + (0 .. sec_len - 1),
               ctx,
               hdr_out,
               spi_out,
               pt_out + (0 .. SDLS_TC_MAX_PT_BYTES - 1),
               pt_len_out);
  requires SdlsCtxValid(ctx);
  terminates \true;
  exits \false;
  assigns ctx->sas[0 .. SDLS_MAX_SAS - 1].arsn,
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag,
          *hdr_out,
          *spi_out,
          pt_out[0 .. SDLS_TC_MAX_PT_BYTES - 1],
          *pt_len_out;
  ensures SdlsCtxValid(ctx);
  ensures sec_len < SDLS_TC_HDR_BYTES ==> \result == SDLS_ERR_FRAME_TOO_SHORT;
  ensures sec_len > SDLS_TC_MAX_FRAME_BYTES ==> \result == SDLS_ERR_FRAME_TOO_LONG;
  ensures (SDLS_TC_HDR_BYTES <= sec_len < SDLS_TC_AAD_BYTES) ==> \result != SDLS_OK;
  ensures \result != SDLS_OK ==> *pt_len_out == 0;
  ensures \result != SDLS_OK ==> *spi_out == 0;
  ensures \result != SDLS_OK ==>
    (\forall integer i; 0 <= i < SDLS_TC_MAX_PT_BYTES ==> pt_out[i] == 0);
  ensures \result != SDLS_OK ==>
    (\forall integer i; 0 <= i < SDLS_MAX_SAS ==>
       ctx->sas[i].arsn == \old(ctx->sas[i].arsn));
  ensures \result == SDLS_OK ==>
    (\let s = *spi_out;
     \let svc = \at(ctx->sas[s].service_type, Pre);
     \let ekid = \at(ctx->sas[s].ekid, Pre);
     \let pt_len = *pt_len_out;
     \let rx_arsn = ctx->sas[s].arsn;
     s < SDLS_MAX_SAS &&
     \at(ctx->sas[s].sa_state, Pre) == SA_OPERATIONAL &&
     SdlsTcHdrValid(*hdr_out) &&
     \at(ctx->sas[s].gvcid.dir, Pre) == SDLS_DIR_TC &&
     \at(ctx->sas[s].gvcid.tfvn, Pre) == hdr_out->tfvn &&
     \at(ctx->sas[s].gvcid.scid, Pre) == hdr_out->scid &&
     \at(ctx->sas[s].gvcid.vcid, Pre) == hdr_out->vcid &&
     (svc != SDLS_SVC_CLEAR ==>
       (\at(ctx->keys[ekid].key_type, Pre) == KEY_TYPE_SESSION &&
        \at(ctx->keys[ekid].key_state, Pre) == KEY_ACTIVE)) &&
     sec_len >= SDLS_TC_AAD_BYTES + SdlsTagLen(svc) &&
     pt_len == sec_len - SDLS_TC_AAD_BYTES - SdlsTagLen(svc) &&
     pt_len <= SDLS_TC_MAX_PT_BYTES &&
     SdlsArsnInWindow(\at(ctx->sas[s].arsn, Pre),
                      rx_arsn,
                      \at(ctx->sas[s].arsnw, Pre)));
  ensures \result == SDLS_OK ==>
    (\let s = *spi_out;
     \let svc = \at(ctx->sas[s].service_type, Pre);
     \let pt_len = *pt_len_out;
     (svc == SDLS_SVC_CLEAR || svc == SDLS_SVC_AUTH) ==>
       (\forall integer i; 0 <= i < pt_len ==>
         pt_out[i] == \at(sec_frame[SDLS_TC_AAD_BYTES + i], Pre)));
  ensures \result == SDLS_OK ==>
    (\let s = *spi_out;
     \let svc = \at(ctx->sas[s].service_type, Pre);
     \let ekid = \at(ctx->sas[s].ekid, Pre);
     \let pt_len = *pt_len_out;
     \let rx_arsn = ctx->sas[s].arsn;
     (svc == SDLS_SVC_ENC || svc == SDLS_SVC_AEAD) ==>
       (\let k_val = AES256_KeyFromBytes{Pre}(&ctx->keys[ekid].key[0]);
        \let j0    = SdlsNonceJ0Block{Pre}(&ctx->sas[s].iv_prefix[0], rx_arsn);
        \forall integer i; 0 <= i < pt_len ==>
          pt_out[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0),
                                            sec_frame + SDLS_TC_AAD_BYTES, i)));
  ensures \result == SDLS_OK ==>
    (\let s = *spi_out;
     \let svc = \at(ctx->sas[s].service_type, Pre);
     \let ekid = \at(ctx->sas[s].ekid, Pre);
     \let pt_len = *pt_len_out;
     \let rx_arsn = ctx->sas[s].arsn;
     svc == SDLS_SVC_AUTH ==>
       (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
         \at(sec_frame[SDLS_TC_AAD_BYTES + pt_len + i], Pre) ==
           SdlsTcTagByte{Pre, Pre, Pre}(&ctx->keys[ekid].key[0], &ctx->sas[s].iv_prefix[0],
                                        rx_arsn, sec_frame, SDLS_TC_AAD_BYTES + pt_len,
                                        (uint8_t *)\null, 0, i)));
  ensures \result == SDLS_OK ==>
    (\let s = *spi_out;
     \let svc = \at(ctx->sas[s].service_type, Pre);
     \let ekid = \at(ctx->sas[s].ekid, Pre);
     \let pt_len = *pt_len_out;
     \let rx_arsn = ctx->sas[s].arsn;
     svc == SDLS_SVC_AEAD ==>
       (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
         \at(sec_frame[SDLS_TC_AAD_BYTES + pt_len + i], Pre) ==
           SdlsTcTagByte{Pre, Pre, Pre}(&ctx->keys[ekid].key[0], &ctx->sas[s].iv_prefix[0],
                                        rx_arsn, sec_frame, SDLS_TC_AAD_BYTES,
                                        sec_frame + SDLS_TC_AAD_BYTES, pt_len, i)));
*/
int32_t sdls_tc_process_security(sdls_ctx_t *ctx,
                                 const uint8_t *sec_frame,
                                 uint32_t sec_len,
                                 sdls_tc_hdr_t *hdr_out,
                                 uint16_t *spi_out,
                                 uint8_t *pt_out,
                                 uint32_t *pt_len_out);

/*@
  requires \valid(ctx);
  requires \valid_read(hdr);
  requires (sec_hdr_len > 0 && sec_hdr_len <= SDLS_TM_SEC_HDR_MAX_BYTES) ==>
    \valid_read(sec_hdr + (0 .. sec_hdr_len - 1));
  requires (payload_len > 0 && payload_len <= SDLS_TM_MAX_PT_BYTES) ==>
    \valid_read(payload + (0 .. payload_len - 1));
  requires \valid(frame_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires \separated(ctx, hdr, frame_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires (sec_hdr_len > 0 && sec_hdr_len <= SDLS_TM_SEC_HDR_MAX_BYTES) ==>
    \separated(sec_hdr + (0 .. sec_hdr_len - 1),
               ctx,
               frame_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires (payload_len > 0 && payload_len <= SDLS_TM_MAX_PT_BYTES) ==>
    \separated(payload + (0 .. payload_len - 1),
               ctx,
               frame_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires SdlsCtxValid(ctx);
  terminates \true;
  exits \false;
  assigns ctx->sas[0 .. SDLS_MAX_SAS - 1].arsn,
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag,
          frame_out[0 .. SDLS_TM_FRAME_BYTES - 1];
  ensures SdlsCtxValid(ctx);
  ensures \result != SDLS_OK ==>
    (\forall integer i; 0 <= i < SDLS_MAX_SAS ==>
      ctx->sas[i].arsn == \old(ctx->sas[i].arsn));
  ensures \result == SDLS_OK ==>
    (CCSDS_LoadU16BE(frame_out[SDLS_TM_FRAME_BYTES - 2],
                     frame_out[SDLS_TM_FRAME_BYTES - 1]) ==
       CCSDS_Crc16Acc(frame_out, SDLS_TM_FRAME_BYTES - 2) &&
     (frame_out[0] >> 6) == 0 &&
     sec_hdr_len <= SDLS_TM_SEC_HDR_MAX_BYTES &&
     (\exists integer s;
       0 <= s < SDLS_MAX_SAS &&
       \old(ctx->sas[s].sa_state) == SA_OPERATIONAL &&
       \old(ctx->sas[s].gvcid.dir) == SDLS_DIR_TM &&
       \old(ctx->sas[s].gvcid.scid) == \old(hdr->scid) &&
       \old(ctx->sas[s].gvcid.vcid) == \old(hdr->vcid) &&
       \old(ctx->sas[s].arsn) < 4294967295 &&
       ctx->sas[s].arsn == \old(ctx->sas[s].arsn) + 1 &&
       (\forall integer i; 0 <= i < SDLS_MAX_SAS && i != s ==>
         ctx->sas[i].arsn == \old(ctx->sas[i].arsn)) &&
       frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len]     == (uint8_t)(s / 256) &&
       frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 1] == (uint8_t)(s % 256) &&
       frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 2] == (uint8_t)((ctx->sas[s].arsn >> 24U) & 0xFFU) &&
       frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 3] == (uint8_t)((ctx->sas[s].arsn >> 16U) & 0xFFU) &&
       frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 4] == (uint8_t)((ctx->sas[s].arsn >>  8U) & 0xFFU) &&
       frame_out[SDLS_TM_HDR_BYTES + sec_hdr_len + 5] == (uint8_t)( ctx->sas[s].arsn         & 0xFFU)));
*/
int32_t sdls_tm_apply_security(sdls_ctx_t *ctx,
                               const ccsds_tm_hdr_t *hdr,
                               const uint8_t *sec_hdr,
                               uint32_t sec_hdr_len,
                               const uint8_t *payload,
                               uint32_t payload_len,
                               uint8_t frame_out[SDLS_TM_FRAME_BYTES]);

/*@
  requires \valid(ctx);
  requires frame_len >= SDLS_TM_HDR_BYTES ==>
    \valid_read(frame + (0 .. ((frame_len <= SDLS_TM_FRAME_BYTES)
                               ? (integer)frame_len - 1
                               : (integer)SDLS_TM_HDR_BYTES)));
  requires \valid(hdr_out);
  requires \valid(spi_out);
  requires \valid(pt_out + (0 .. SDLS_TM_MAX_PT_BYTES - 1));
  requires \valid(pt_len_out);
  requires \separated(ctx,
                      hdr_out,
                      spi_out,
                      pt_out + (0 .. SDLS_TM_MAX_PT_BYTES - 1),
                      pt_len_out);
  requires frame_len >= SDLS_TM_HDR_BYTES ==>
    \separated(frame + (0 .. ((frame_len <= SDLS_TM_FRAME_BYTES)
                              ? (integer)frame_len - 1
                              : (integer)SDLS_TM_HDR_BYTES)),
               ctx,
               hdr_out,
               spi_out,
               pt_out + (0 .. SDLS_TM_MAX_PT_BYTES - 1),
               pt_len_out);
  requires SdlsCtxValid(ctx);
  terminates \true;
  exits \false;
  assigns ctx->sas[0 .. SDLS_MAX_SAS - 1].arsn,
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag,
          *hdr_out,
          *spi_out,
          pt_out[0 .. SDLS_TM_MAX_PT_BYTES - 1],
          *pt_len_out;
  ensures SdlsCtxValid(ctx);
  ensures frame_len < SDLS_TM_HDR_BYTES ==> \result == SDLS_ERR_FRAME_TOO_SHORT;
  ensures frame_len != SDLS_TM_FRAME_BYTES ==> \result != SDLS_OK;
  ensures \result != SDLS_OK ==> *pt_len_out == 0;
  ensures \result != SDLS_OK ==> *spi_out == 0;
  ensures \result != SDLS_OK ==>
    (\forall integer i; 0 <= i < SDLS_TM_MAX_PT_BYTES ==> pt_out[i] == 0);
  ensures \result != SDLS_OK ==>
    (\forall integer i; 0 <= i < SDLS_MAX_SAS ==>
       ctx->sas[i].arsn == \old(ctx->sas[i].arsn));
  ensures \result == SDLS_OK ==>
    (\let s = *spi_out;
     \let svc = \at(ctx->sas[s].service_type, Pre);
     \let ekid = \at(ctx->sas[s].ekid, Pre);
     \let rx_arsn = ctx->sas[s].arsn;
     \let sh_len = (hdr_out->sec_hdr_flag == 0)
                     ? 0
                     : (((integer)\at(frame[SDLS_TM_HDR_BYTES], Pre) & 0x3F) + 1);
     \let data_off = SDLS_TM_HDR_BYTES + sh_len + SDLS_SEC_HDR_BYTES;
     \let mac_off = SDLS_TM_FRAME_BYTES - SDLS_TM_FECF_BYTES - SdlsTagLen(svc);
     \let pt_len = *pt_len_out;
     frame_len == SDLS_TM_FRAME_BYTES &&
     CCSDS_LoadU16BE(\at(frame[SDLS_TM_FRAME_BYTES - 2], Pre),
                     \at(frame[SDLS_TM_FRAME_BYTES - 1], Pre)) ==
       \at(CCSDS_Crc16Acc(frame, SDLS_TM_FRAME_BYTES - 2), Pre) &&
     s < SDLS_MAX_SAS &&
     \at(ctx->sas[s].sa_state, Pre) == SA_OPERATIONAL &&
     CCSDS_TmHdrValid(*hdr_out) &&
     \at(ctx->sas[s].gvcid.dir, Pre) == SDLS_DIR_TM &&
     \at(ctx->sas[s].gvcid.tfvn, Pre) == hdr_out->tf_version &&
     \at(ctx->sas[s].gvcid.scid, Pre) == hdr_out->scid &&
     \at(ctx->sas[s].gvcid.vcid, Pre) == hdr_out->vcid &&
     (svc != SDLS_SVC_CLEAR ==>
       (\at(ctx->keys[ekid].key_type, Pre) == KEY_TYPE_SESSION &&
        \at(ctx->keys[ekid].key_state, Pre) == KEY_ACTIVE)) &&
     pt_len == mac_off - data_off &&
     pt_len <= SDLS_TM_MAX_PT_BYTES &&
     SdlsArsnInWindow(\at(ctx->sas[s].arsn, Pre),
                      rx_arsn,
                      \at(ctx->sas[s].arsnw, Pre)));
  ensures \result == SDLS_OK ==>
    (\let s = *spi_out;
     \let svc = \at(ctx->sas[s].service_type, Pre);
     \let sh_len = (hdr_out->sec_hdr_flag == 0)
                     ? 0
                     : (((integer)\at(frame[SDLS_TM_HDR_BYTES], Pre) & 0x3F) + 1);
     \let data_off = SDLS_TM_HDR_BYTES + sh_len + SDLS_SEC_HDR_BYTES;
     \let mac_off = SDLS_TM_FRAME_BYTES - SDLS_TM_FECF_BYTES - SdlsTagLen(svc);
     (svc == SDLS_SVC_CLEAR || svc == SDLS_SVC_AUTH) ==>
       (\forall integer i; 0 <= i < mac_off - data_off ==>
         pt_out[i] == \at(frame[data_off + i], Pre)));
  ensures \result == SDLS_OK ==>
    (\let s = *spi_out;
     \let svc = \at(ctx->sas[s].service_type, Pre);
     \let ekid = \at(ctx->sas[s].ekid, Pre);
     \let rx_arsn = ctx->sas[s].arsn;
     \let sh_len = (hdr_out->sec_hdr_flag == 0)
                     ? 0
                     : (((integer)\at(frame[SDLS_TM_HDR_BYTES], Pre) & 0x3F) + 1);
     \let data_off = SDLS_TM_HDR_BYTES + sh_len + SDLS_SEC_HDR_BYTES;
     \let mac_off = SDLS_TM_FRAME_BYTES - SDLS_TM_FECF_BYTES - SdlsTagLen(svc);
     (svc == SDLS_SVC_ENC || svc == SDLS_SVC_AEAD) ==>
       (\let k_val = AES256_KeyFromBytes{Pre}(&ctx->keys[ekid].key[0]);
        \let j0    = SdlsNonceJ0Block{Pre}(&ctx->sas[s].iv_prefix[0], rx_arsn);
        \forall integer i; 0 <= i < mac_off - data_off ==>
          pt_out[i] == GCM_GctrByteKey{Pre}(k_val, GCM_Inc32Block(j0),
                                            frame + data_off, i)));
  ensures \result == SDLS_OK ==>
    (\let s = *spi_out;
     \let svc = \at(ctx->sas[s].service_type, Pre);
     \let ekid = \at(ctx->sas[s].ekid, Pre);
     \let rx_arsn = ctx->sas[s].arsn;
     \let mac_off = SDLS_TM_FRAME_BYTES - SDLS_TM_FECF_BYTES - SdlsTagLen(svc);
     svc == SDLS_SVC_AUTH ==>
       (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
         \at(frame[mac_off + i], Pre) ==
           SdlsTmTagByte{Pre, Pre, Pre}(&ctx->keys[ekid].key[0], &ctx->sas[s].iv_prefix[0],
                                        rx_arsn, frame, mac_off,
                                        (uint8_t *)\null, 0, i)));
  ensures \result == SDLS_OK ==>
    (\let s = *spi_out;
     \let svc = \at(ctx->sas[s].service_type, Pre);
     \let ekid = \at(ctx->sas[s].ekid, Pre);
     \let rx_arsn = ctx->sas[s].arsn;
     \let sh_len = (hdr_out->sec_hdr_flag == 0)
                     ? 0
                     : (((integer)\at(frame[SDLS_TM_HDR_BYTES], Pre) & 0x3F) + 1);
     \let data_off = SDLS_TM_HDR_BYTES + sh_len + SDLS_SEC_HDR_BYTES;
     \let mac_off = SDLS_TM_FRAME_BYTES - SDLS_TM_FECF_BYTES - SdlsTagLen(svc);
     svc == SDLS_SVC_AEAD ==>
       (\forall integer i; 0 <= i < SDLS_GCM_TAG_BYTES ==>
         \at(frame[mac_off + i], Pre) ==
           SdlsTmTagByte{Pre, Pre, Pre}(&ctx->keys[ekid].key[0], &ctx->sas[s].iv_prefix[0],
                                        rx_arsn, frame, data_off,
                                        frame + data_off, mac_off - data_off, i)));
*/
int32_t sdls_tm_process_security(sdls_ctx_t *ctx,
                                 const uint8_t *frame,
                                 uint32_t frame_len,
                                 ccsds_tm_hdr_t *hdr_out,
                                 uint16_t *spi_out,
                                 uint8_t *pt_out,
                                 uint32_t *pt_len_out);

#endif /* SDLS_FRAME_SPEC_H */
