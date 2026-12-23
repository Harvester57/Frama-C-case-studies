/*
 * sdls_link.c -- Verified clean-room ISO C99 implementation of Layer 4:
 * End-to-End Protected Spacecraft Telemetry Link composing CCSDS 133.0-B-2
 * Space Packet Protocol, CCSDS 355.0-B-2 SDLS TM ApplySecurity/ProcessSecurity
 * (AES-256-GCM + CRC-16 FECF), and CCSDS 131.0-B-5 RS(255,223) Dual-Basis +
 * Section 10 PRNG + ASM CADU TX/RX.
 *
 * Pure ISO C99: no 128-bit extensions, zero dynamic allocation, zero pointer casts,
 * zero bitfields, zero signed-shift UB.
 */
#include "sdls_link_spec.h"

/* ============================================================================
 * Modular Context-Preserving Helpers (Single-Havoc WP Framing)
 * ============================================================================ */

/*@
  requires tm_pt_len <= SDLS_TM_FRAME_BYTES;
  requires spp_payload_len > 0;
  requires CCSDS_SPP_HDR_BYTES + spp_payload_len <= tm_pt_len;
  requires \valid_read(spp_hdr_buf + (0 .. CCSDS_SPP_HDR_BYTES - 1));
  requires \valid_read(spp_payload + (0 .. spp_payload_len - 1));
  requires \valid(tm_payload + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires \separated(tm_payload + (0 .. SDLS_TM_FRAME_BYTES - 1),
                      spp_hdr_buf + (0 .. CCSDS_SPP_HDR_BYTES - 1),
                      spp_payload + (0 .. spp_payload_len - 1));
  terminates \true;
  exits \false;
  assigns tm_payload[0 .. SDLS_TM_FRAME_BYTES - 1];
*/
static void link_fill_tm_payload_raw(const uint8_t spp_hdr_buf[CCSDS_SPP_HDR_BYTES],
                                     const uint8_t *spp_payload,
                                     uint32_t spp_payload_len,
                                     uint32_t tm_pt_len,
                                     uint8_t tm_payload[SDLS_TM_FRAME_BYTES]) {
  uint32_t i;
  (void)tm_pt_len;
  /*@
    loop invariant 0 <= i <= SDLS_TM_FRAME_BYTES;
    loop assigns i, tm_payload[0 .. SDLS_TM_FRAME_BYTES - 1];
    loop variant SDLS_TM_FRAME_BYTES - i;
  */
  for (i = 0U; i < SDLS_TM_FRAME_BYTES; i++) {
    tm_payload[i] = 0U;
  }
  /*@
    loop invariant 0 <= i <= CCSDS_SPP_HDR_BYTES;
    loop assigns i, tm_payload[0 .. CCSDS_SPP_HDR_BYTES - 1];
    loop variant CCSDS_SPP_HDR_BYTES - i;
  */
  for (i = 0U; i < CCSDS_SPP_HDR_BYTES; i++) {
    tm_payload[i] = spp_hdr_buf[i];
  }
  /*@
    loop invariant 0 <= i <= spp_payload_len;
    loop assigns i, tm_payload[CCSDS_SPP_HDR_BYTES .. SDLS_TM_FRAME_BYTES - 1];
    loop variant spp_payload_len - i;
  */
  for (i = 0U; i < spp_payload_len; i++) {
    tm_payload[CCSDS_SPP_HDR_BYTES + i] = spp_payload[i];
  }
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid_read(spp_hdr);
  requires spp_payload_len > 0 ==> \valid_read(spp_payload + (0 .. spp_payload_len - 1));
  requires tm_pt_len <= SDLS_TM_FRAME_BYTES;
  requires \valid(tm_payload + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires \separated(ctx, spp_hdr, tm_payload + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires spp_payload_len > 0 ==>
    \separated(spp_payload + (0 .. spp_payload_len - 1),
               ctx,
               tm_payload + (0 .. SDLS_TM_FRAME_BYTES - 1));
  terminates \true;
  exits \false;
  assigns tm_payload[0 .. SDLS_TM_FRAME_BYTES - 1];
  ensures SdlsCtxValid(ctx);
  ensures \result == SDLS_OK || \result == SDLS_ERR_INVALID_HEADER ||
          \result == SDLS_ERR_FRAME_LEN_MISMATCH || \result == SDLS_ERR_FRAME_TOO_LONG;
*/
static int32_t link_build_spp_tm_payload(const sdls_ctx_t *ctx,
                                         const ccsds_spp_hdr_t *spp_hdr,
                                         const uint8_t *spp_payload,
                                         uint32_t spp_payload_len,
                                         uint32_t tm_pt_len,
                                         uint8_t tm_payload[SDLS_TM_FRAME_BYTES]) {
  uint8_t spp_hdr_buf[CCSDS_SPP_HDR_BYTES];
  int32_t spp_rc;
  uint32_t i;

  (void)ctx;

  /*@
    loop invariant 0 <= i <= CCSDS_SPP_HDR_BYTES;
    loop assigns i, spp_hdr_buf[0 .. CCSDS_SPP_HDR_BYTES - 1];
    loop variant CCSDS_SPP_HDR_BYTES - i;
  */
  for (i = 0U; i < CCSDS_SPP_HDR_BYTES; i++) {
    spp_hdr_buf[i] = 0U;
  }

  spp_rc = ccsds_spp_encode_header(spp_hdr, spp_hdr_buf);
  if (spp_rc != 0) {
    /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
    /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
    /*@ assert SdlsUniqueActiveGvcid(ctx); */
    /*@ assert SdlsSaKeysValid(ctx); */
    /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
    /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
    return SDLS_ERR_INVALID_HEADER;
  }
  if (spp_payload_len == 0U || spp_payload_len != (uint32_t)spp_hdr->data_len + 1U) {
    /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
    /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
    /*@ assert SdlsUniqueActiveGvcid(ctx); */
    /*@ assert SdlsSaKeysValid(ctx); */
    /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
    /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
    return SDLS_ERR_FRAME_LEN_MISMATCH;
  }
  if (CCSDS_SPP_HDR_BYTES + spp_payload_len > tm_pt_len) {
    /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
    /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
    /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
    /*@ assert SdlsUniqueActiveGvcid(ctx); */
    /*@ assert SdlsSaKeysValid(ctx); */
    /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
    /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
    return SDLS_ERR_FRAME_TOO_LONG;
  }

  link_fill_tm_payload_raw(spp_hdr_buf, spp_payload, spp_payload_len, tm_pt_len, tm_payload);
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  return SDLS_OK;
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires len > 0;
  requires \valid(buf + (0 .. len - 1));
  requires \separated(ctx, buf + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns buf[0 .. len - 1];
  ensures SdlsCtxValid(ctx);
  ensures \forall integer i; 0 <= i < len ==> buf[i] == 0;
*/
static void link_zero_buf(const sdls_ctx_t *ctx, uint8_t *buf, uint32_t len) {
  (void)ctx;
  aes256_secure_zero(buf, len);
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
        (\let e = ctx->sas[k].ekid;
         0 <= e < SDLS_MAX_KEYS &&
         e == \at(ctx->sas[k].ekid, Pre) &&
         ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
         ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires len <= SDLS_TM_FRAME_BYTES;
  requires len > 0 ==> \valid_read(src + (0 .. len - 1));
  requires len > 0 ==> \valid(dst + (0 .. len - 1));
  requires len > 0 ==> \separated(src + (0 .. len - 1), dst + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns dst[0 .. (len > 0 ? (integer)len - 1 : -1)];
  ensures \forall integer i; 0 <= i < len ==> dst[i] == \old(src[i]);
*/
static void link_copy_raw(uint8_t *dst, const uint8_t *src, uint32_t len) {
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

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires 1 <= len <= SDLS_TM_FRAME_BYTES;
  requires \valid_read(src + (0 .. len - 1));
  requires \valid(dst + (0 .. len - 1));
  requires \separated(ctx, src + (0 .. len - 1), dst + (0 .. len - 1));
  terminates \true;
  exits \false;
  assigns dst[0 .. len - 1];
  ensures SdlsCtxValid(ctx);
  ensures \forall integer i; 0 <= i < len ==> dst[i] == \old(src[i]);
*/
static void link_copy_buf(const sdls_ctx_t *ctx,
                          uint8_t *dst,
                          const uint8_t *src,
                          uint32_t len) {
  (void)ctx;
  link_copy_raw(dst, src, len);
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
        (\let e = ctx->sas[k].ekid;
         0 <= e < SDLS_MAX_KEYS &&
         e == \at(ctx->sas[k].ekid, Pre) &&
         ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
         ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid_read(tm_frame + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires \valid(cadu_out + (0 .. SDLS_LINK_CADU_BYTES - 1));
  requires \separated(ctx,
                      tm_frame + (0 .. SDLS_TM_FRAME_BYTES - 1),
                      cadu_out + (0 .. SDLS_LINK_CADU_BYTES - 1));
  terminates \true;
  exits \false;
  assigns cadu_out[0 .. SDLS_LINK_CADU_BYTES - 1];
  ensures SdlsCtxValid(ctx);
  ensures \result == 0 || \result == -1;
  ensures \result == 0 ==> CCSDS_AsmMatch(cadu_out);
*/
static int32_t link_cadu_tx_i1(const sdls_ctx_t *ctx,
                               const uint8_t tm_frame[SDLS_TM_FRAME_BYTES],
                               uint8_t cadu_out[SDLS_LINK_CADU_BYTES]) {
  int32_t rc;
  (void)ctx;
  rc = ccsds_cadu_tx_packet(tm_frame, 1U, 1U, 1U, cadu_out);
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  return rc;
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid_read(cadu_in + (0 .. SDLS_LINK_CADU_BYTES - 1));
  requires \valid(tm_frame + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires \separated(ctx,
                      cadu_in + (0 .. SDLS_LINK_CADU_BYTES - 1),
                      tm_frame + (0 .. SDLS_TM_FRAME_BYTES - 1));
  terminates \true;
  exits \false;
  assigns tm_frame[0 .. SDLS_TM_FRAME_BYTES - 1];
  ensures SdlsCtxValid(ctx);
  ensures \result == -1 || (0 <= \result <= CCSDS_RS_T);
*/
static int32_t link_cadu_rx_i1(const sdls_ctx_t *ctx,
                               const uint8_t cadu_in[SDLS_LINK_CADU_BYTES],
                               uint8_t tm_frame[SDLS_TM_FRAME_BYTES]) {
  int32_t rc;
  (void)ctx;
  rc = ccsds_cadu_rx_packet(cadu_in, 1U, 1U, 1U, tm_frame);
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  return rc;
}

/*@
  requires \valid_read(src_hdr);
  requires CCSDS_SppHdrValid(*src_hdr);
  requires \valid(dst_hdr);
  requires \valid(len_out);
  requires \separated(src_hdr, dst_hdr, len_out);
  terminates \true;
  exits \false;
  assigns *dst_hdr, *len_out;
  ensures CCSDS_SppHdrValid(*dst_hdr);
  ensures *dst_hdr == \old(*src_hdr);
  ensures *len_out == pkt_len;
*/
static void link_copy_spp_raw(const ccsds_spp_hdr_t *src_hdr,
                              uint32_t pkt_len,
                              ccsds_spp_hdr_t *dst_hdr,
                              uint32_t *len_out) {
  *dst_hdr = *src_hdr;
  *len_out = pkt_len;
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid_read(src_hdr);
  requires CCSDS_SppHdrValid(*src_hdr);
  requires \valid(dst_hdr);
  requires \valid(len_out);
  requires \separated(ctx, src_hdr, dst_hdr, len_out);
  terminates \true;
  exits \false;
  assigns *dst_hdr, *len_out;
  ensures SdlsCtxValid(ctx);
  ensures CCSDS_SppHdrValid(*dst_hdr);
  ensures *dst_hdr == \old(*src_hdr);
  ensures *len_out == pkt_len;
*/
static void link_commit_spp_out(const sdls_ctx_t *ctx,
                                const ccsds_spp_hdr_t *src_hdr,
                                uint32_t pkt_len,
                                ccsds_spp_hdr_t *dst_hdr,
                                uint32_t *len_out) {
  (void)ctx;
  link_copy_spp_raw(src_hdr, pkt_len, dst_hdr, len_out);
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
        (\let e = ctx->sas[k].ekid;
         0 <= e < SDLS_MAX_KEYS &&
         e == \at(ctx->sas[k].ekid, Pre) &&
         ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
         ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires \valid_read(src_hdr);
  requires \valid(dst_hdr);
  requires \valid(spi_out);
  requires \separated(src_hdr, dst_hdr, spi_out);
  terminates \true;
  exits \false;
  assigns *dst_hdr, *spi_out;
  ensures *dst_hdr == \old(*src_hdr);
  ensures *spi_out == spi_val;
*/
static void link_copy_tm_raw(const ccsds_tm_hdr_t *src_hdr,
                             uint16_t spi_val,
                             ccsds_tm_hdr_t *dst_hdr,
                             uint16_t *spi_out) {
  *dst_hdr = *src_hdr;
  *spi_out = spi_val;
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid_read(src_hdr);
  requires \valid_read(spp_hdr_keep);
  requires CCSDS_SppHdrValid(*spp_hdr_keep);
  requires \valid(dst_hdr);
  requires \valid(spi_out);
  requires \separated(ctx, src_hdr, spp_hdr_keep, dst_hdr, spi_out);
  terminates \true;
  exits \false;
  assigns *dst_hdr, *spi_out;
  ensures SdlsCtxValid(ctx);
  ensures CCSDS_SppHdrValid(*spp_hdr_keep);
  ensures *spp_hdr_keep == \old(*spp_hdr_keep);
  ensures *dst_hdr == \old(*src_hdr);
  ensures *spi_out == spi_val;
*/
static void link_commit_tm_out(const sdls_ctx_t *ctx,
                               const ccsds_tm_hdr_t *src_hdr,
                               uint16_t spi_val,
                               const ccsds_spp_hdr_t *spp_hdr_keep,
                               ccsds_tm_hdr_t *dst_hdr,
                               uint16_t *spi_out) {
  (void)ctx;
  (void)spp_hdr_keep;
  link_copy_tm_raw(src_hdr, spi_val, dst_hdr, spi_out);
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==>
        (\let e = ctx->sas[k].ekid;
         0 <= e < SDLS_MAX_KEYS &&
         e == \at(ctx->sas[k].ekid, Pre) &&
         ctx->keys[e].key_type == \at(ctx->keys[e].key_type, Pre) &&
         ctx->keys[e].key_state == \at(ctx->keys[e].key_state, Pre)); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires tm_pt_len <= SDLS_TM_MAX_PT_BYTES;
  requires \valid_read(tm_pt + (0 .. SDLS_TM_MAX_PT_BYTES - 1));
  requires \valid(spp_hdr_out);
  requires \valid(spp_payload_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires \valid(spp_payload_len_out);
  requires \separated(ctx,
                      tm_pt + (0 .. SDLS_TM_MAX_PT_BYTES - 1),
                      spp_hdr_out,
                      spp_payload_out + (0 .. SDLS_TM_FRAME_BYTES - 1),
                      spp_payload_len_out);
  terminates \true;
  exits \false;
  assigns *spp_hdr_out,
          spp_payload_out[0 .. SDLS_TM_FRAME_BYTES - 1],
          *spp_payload_len_out;
  ensures SdlsCtxValid(ctx);
  ensures *spp_payload_len_out <= SDLS_LINK_MAX_SPP_PAYLOAD;
  ensures \result != SDLS_OK ==> (
    *spp_payload_len_out == 0 &&
    (\forall integer i; 0 <= i < SDLS_TM_FRAME_BYTES ==> spp_payload_out[i] == 0)
  );
  ensures \result == SDLS_OK ==> (
    CCSDS_SppHdrValid(*spp_hdr_out) &&
    *spp_payload_len_out == (integer)spp_hdr_out->data_len + 1
  );
*/
static int32_t link_extract_spp(const sdls_ctx_t *ctx,
                                const uint8_t tm_pt[SDLS_TM_MAX_PT_BYTES],
                                uint32_t tm_pt_len,
                                ccsds_spp_hdr_t *spp_hdr_out,
                                uint8_t *spp_payload_out,
                                uint32_t *spp_payload_len_out) {
  ccsds_spp_hdr_t tmp_hdr;
  int32_t spp_rc;
  uint32_t pkt_payload_len;

  *spp_payload_len_out = 0U;
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsCtxValid(ctx); */

  if (tm_pt_len < CCSDS_SPP_HDR_BYTES) {
    link_zero_buf(ctx, spp_payload_out, SDLS_TM_FRAME_BYTES);
    return SDLS_ERR_FRAME_TOO_SHORT;
  }

  spp_rc = ccsds_spp_decode_header(tm_pt, &tmp_hdr);
  /*@ assert SdlsSasNonArsnUnchanged{Pre, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{Pre, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
  if (spp_rc != 0) {
    link_zero_buf(ctx, spp_payload_out, SDLS_TM_FRAME_BYTES);
    return SDLS_ERR_INVALID_HEADER;
  }

  pkt_payload_len = (uint32_t)tmp_hdr.data_len + 1U;
  if (CCSDS_SPP_HDR_BYTES + pkt_payload_len > tm_pt_len) {
    link_zero_buf(ctx, spp_payload_out, SDLS_TM_FRAME_BYTES);
    return SDLS_ERR_FRAME_LEN_MISMATCH;
  }

  link_copy_buf(ctx, spp_payload_out, tm_pt + CCSDS_SPP_HDR_BYTES, pkt_payload_len);
  link_commit_spp_out(ctx, &tmp_hdr, pkt_payload_len, spp_hdr_out, spp_payload_len_out);
  return SDLS_OK;
}

/* ============================================================================
 * Public Verified C99 Functions (Layer 4)
 * ============================================================================ */

int32_t sdls_link_tx_packet(sdls_ctx_t *ctx,
                            const ccsds_tm_hdr_t *tm_hdr,
                            const ccsds_spp_hdr_t *spp_hdr,
                            const uint8_t *spp_payload,
                            uint32_t spp_payload_len,
                            uint8_t cadu_out[CCSDS_ASM_BYTES + CCSDS_RS_N]) {
  sdls_gvcid_t gvcid;
  uint8_t tm_payload[SDLS_TM_FRAME_BYTES];
  uint8_t tm_frame[SDLS_TM_FRAME_BYTES];
  int32_t spi_rc;
  int32_t prep_rc;
  int32_t sdls_rc;
  int32_t cadu_rc;
  uint8_t svc;
  uint32_t tag_len;
  uint32_t tm_pt_len;

  if (tm_hdr->tf_version != 0U || tm_hdr->scid > 0x03FFU || tm_hdr->vcid > 7U) {
    return SDLS_ERR_INVALID_HEADER;
  }
  if (tm_hdr->sec_hdr_flag != 0U) {
    return SDLS_ERR_BAD_SEC_HDR;
  }

  gvcid.dir = SDLS_DIR_TM;
  gvcid.tfvn = tm_hdr->tf_version;
  gvcid.scid = tm_hdr->scid;
  gvcid.vcid = tm_hdr->vcid;

  spi_rc = sdls_sa_find_active_gvcid(ctx, &gvcid);
  if (spi_rc < 0) {
    sdls_ctx_log_event(ctx, SDLS_EID_SPI_INVALID, 0U, SDLS_ERR_SA_NOT_FOUND, 0U);
    return SDLS_ERR_SA_NOT_FOUND;
  }

  svc = ctx->sas[(uint32_t)spi_rc].service_type;
  tag_len = (svc == SDLS_SVC_AEAD || svc == SDLS_SVC_AUTH) ? SDLS_GCM_TAG_BYTES : 0U;
  tm_pt_len = SDLS_TM_FRAME_BYTES - SDLS_TM_HDR_BYTES - SDLS_SEC_HDR_BYTES - tag_len - SDLS_TM_FECF_BYTES;

  prep_rc = link_build_spp_tm_payload(ctx, spp_hdr, spp_payload, spp_payload_len, tm_pt_len, tm_payload);
  if (prep_rc != SDLS_OK) {
    return prep_rc;
  }

  link_zero_buf(ctx, tm_frame, SDLS_TM_FRAME_BYTES);

  sdls_rc = sdls_tm_apply_security(ctx,
                                   tm_hdr,
                                   NULL,
                                   0U,
                                   tm_payload,
                                   tm_pt_len,
                                   tm_frame);
  link_zero_buf(ctx, tm_payload, SDLS_TM_FRAME_BYTES);
  if (sdls_rc != SDLS_OK) {
    return sdls_rc;
  }

  cadu_rc = link_cadu_tx_i1(ctx, tm_frame, cadu_out);
  if (cadu_rc != 0) {
    return SDLS_ERR_INVALID_ARG;
  }

  return SDLS_OK;
}

/*@
  requires \valid_read(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid(spi_out);
  requires \valid(spp_payload_len_out);
  requires \valid(spp_payload_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires \separated(ctx, spi_out, spp_payload_len_out,
                      spp_payload_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  terminates \true;
  exits \false;
  assigns *spi_out, *spp_payload_len_out, spp_payload_out[0 .. SDLS_TM_FRAME_BYTES - 1];
  ensures SdlsCtxValid(ctx);
  ensures *spi_out == 0;
  ensures *spp_payload_len_out == 0;
  ensures \forall integer i; 0 <= i < SDLS_TM_FRAME_BYTES ==> spp_payload_out[i] == 0;
*/
static void link_fail_rx_outs(const sdls_ctx_t *ctx,
                              uint16_t *spi_out,
                              uint32_t *spp_payload_len_out,
                              uint8_t *spp_payload_out) {
  link_zero_buf(ctx, spp_payload_out, SDLS_TM_FRAME_BYTES);
  /*@ ghost BeforeFailScalars: ; */
  *spi_out = 0U;
  *spp_payload_len_out = 0U;
  /*@ assert SdlsSasNonArsnUnchanged{BeforeFailScalars, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{BeforeFailScalars, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */
}

int32_t sdls_link_rx_packet(sdls_ctx_t *ctx,
                            const uint8_t cadu_in[CCSDS_ASM_BYTES + CCSDS_RS_N],
                            ccsds_tm_hdr_t *tm_hdr_out,
                            uint16_t *spi_out,
                            ccsds_spp_hdr_t *spp_hdr_out,
                            uint8_t *spp_payload_out,
                            uint32_t *spp_payload_len_out,
                            int32_t *rs_errors_out) {
  uint8_t tm_frame[SDLS_TM_FRAME_BYTES];
  uint8_t tm_pt[SDLS_TM_MAX_PT_BYTES];
  ccsds_tm_hdr_t tmp_tm_hdr;
  uint16_t tmp_spi = 0U;
  uint32_t tm_pt_len = 0U;
  int32_t rs_rc;
  int32_t sdls_rc;
  int32_t spp_rc;

  link_zero_buf(ctx, spp_payload_out, SDLS_TM_FRAME_BYTES);
  link_zero_buf(ctx, tm_frame, SDLS_TM_FRAME_BYTES);
  link_zero_buf(ctx, tm_pt, SDLS_TM_MAX_PT_BYTES);

  /*@ ghost BeforeInitOuts: ; */
  *spi_out = 0U;
  *spp_payload_len_out = 0U;
  *rs_errors_out = -1;
  /*@ assert SdlsSasNonArsnUnchanged{BeforeInitOuts, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{BeforeInitOuts, Here}(ctx); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_SAS ==> SdlsSaSlotValid(ctx, k); */
  /*@ assert \forall integer k; 0 <= k < SDLS_MAX_KEYS ==> SdlsKeySlotValid(ctx, k); */
  /*@ assert SdlsUniqueActiveGvcid(ctx); */
  /*@ assert SdlsSaKeysValid(ctx); */
  /*@ assert SdlsSaNoReservedKeyvPrefix(ctx); */
  /*@ assert SdlsUniqueKeyIvPrefix(ctx); */

  rs_rc = link_cadu_rx_i1(ctx, cadu_in, tm_frame);
  if (rs_rc < 0) {
    link_fail_rx_outs(ctx, spi_out, spp_payload_len_out, spp_payload_out);
    return SDLS_ERR_RS_DECODE;
  }
  /*@ ghost BeforeRsErrOut: ; */
  *rs_errors_out = rs_rc;
  /*@ assert SdlsSasNonArsnUnchanged{BeforeRsErrOut, Here}(ctx); */
  /*@ assert SdlsKeyMetaUnchanged{BeforeRsErrOut, Here}(ctx); */
  /*@ assert SdlsCtxValid(ctx); */

  sdls_rc = sdls_tm_process_security(ctx,
                                     tm_frame,
                                     SDLS_TM_FRAME_BYTES,
                                     &tmp_tm_hdr,
                                     &tmp_spi,
                                     tm_pt,
                                     &tm_pt_len);
  /*@ assert 0 <= *rs_errors_out <= CCSDS_RS_T; */
  if (sdls_rc != SDLS_OK) {
    link_zero_buf(ctx, tm_pt, SDLS_TM_MAX_PT_BYTES);
    link_fail_rx_outs(ctx, spi_out, spp_payload_len_out, spp_payload_out);
    return sdls_rc;
  }

  spp_rc = link_extract_spp(ctx, tm_pt, tm_pt_len, spp_hdr_out, spp_payload_out, spp_payload_len_out);
  /*@ assert 0 <= *rs_errors_out <= CCSDS_RS_T; */
  /*@ assert tmp_spi < SDLS_MAX_SAS; */
  link_zero_buf(ctx, tm_pt, SDLS_TM_MAX_PT_BYTES);
  /*@ assert 0 <= *rs_errors_out <= CCSDS_RS_T; */
  /*@ assert tmp_spi < SDLS_MAX_SAS; */
  if (spp_rc != SDLS_OK) {
    link_fail_rx_outs(ctx, spi_out, spp_payload_len_out, spp_payload_out);
    return spp_rc;
  }

  /*@ assert CCSDS_SppHdrValid(*spp_hdr_out); */
  /*@ assert *spp_payload_len_out == (integer)spp_hdr_out->data_len + 1; */
  link_commit_tm_out(ctx, &tmp_tm_hdr, tmp_spi, spp_hdr_out, tm_hdr_out, spi_out);
  /*@ assert 0 <= *rs_errors_out <= CCSDS_RS_T; */
  /*@ assert *spi_out < SDLS_MAX_SAS; */
  /*@ assert CCSDS_SppHdrValid(*spp_hdr_out); */
  /*@ assert *spp_payload_len_out == (integer)spp_hdr_out->data_len + 1; */
  return SDLS_OK;
}
