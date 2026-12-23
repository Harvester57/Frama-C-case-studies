/*
 * sdls_link_spec.h -- Closed ACSL specification and verified
 * ISO C99 API for Layer 4: End-to-End Protected Spacecraft Telemetry Link
 * composing CCSDS 133.0-B-2 Space Packet Protocol, CCSDS 355.0-B-2 SDLS
 * TM ApplySecurity/ProcessSecurity (AES-256-GCM + CRC-16 FECF), and
 * CCSDS 131.0-B-5 RS(255,223) Dual-Basis + Section 10 PRNG + ASM CADU.
 *
 * Pure ISO C99: no 128-bit extensions, zero dynamic allocation, zero pointer casts,
 * no ACSL axioms, zero struct literals in ACSL, zero nested C comments
 * inside ACSL blocks.
 */
#ifndef SDLS_LINK_SPEC_H
#define SDLS_LINK_SPEC_H

#include "sdls_frame_spec.h"

/* Maximum Space Packet user data capacity inside a 223-byte TM frame
 * (CLEAR/ENC: 209B TM payload - 6B SPP header = 203B; AEAD/AUTH: 193 - 6 = 187B). */
#define SDLS_LINK_CADU_BYTES       (CCSDS_ASM_BYTES + CCSDS_RS_N)
#define SDLS_LINK_MAX_SPP_PAYLOAD  (SDLS_TM_FRAME_BYTES - SDLS_TM_HDR_BYTES - SDLS_SEC_HDR_BYTES - SDLS_TM_FECF_BYTES - CCSDS_SPP_HDR_BYTES)

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid_read(tm_hdr);
  requires \valid_read(spp_hdr);
  requires spp_payload_len > 0 ==> \valid_read(spp_payload + (0 .. spp_payload_len - 1));
  requires \valid(cadu_out + (0 .. SDLS_LINK_CADU_BYTES - 1));
  requires \separated(ctx, tm_hdr, spp_hdr, cadu_out + (0 .. SDLS_LINK_CADU_BYTES - 1));
  requires spp_payload_len > 0 ==>
    \separated(spp_payload + (0 .. spp_payload_len - 1),
               ctx,
               cadu_out + (0 .. SDLS_LINK_CADU_BYTES - 1));
  terminates \true;
  exits \false;
  assigns ctx->sas[0 .. SDLS_MAX_SAS - 1].arsn,
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag,
          cadu_out[0 .. SDLS_LINK_CADU_BYTES - 1];
  ensures SdlsCtxValid(ctx);
  ensures \result == SDLS_OK ==> CCSDS_AsmMatch(cadu_out);
*/
int32_t sdls_link_tx_packet(sdls_ctx_t *ctx,
                            const ccsds_tm_hdr_t *tm_hdr,
                            const ccsds_spp_hdr_t *spp_hdr,
                            const uint8_t *spp_payload,
                            uint32_t spp_payload_len,
                            uint8_t cadu_out[CCSDS_ASM_BYTES + CCSDS_RS_N]);

/*@
  requires \valid(ctx);
  requires SdlsCtxValid(ctx);
  requires \valid_read(cadu_in + (0 .. SDLS_LINK_CADU_BYTES - 1));
  requires \valid(tm_hdr_out);
  requires \valid(spi_out);
  requires \valid(spp_hdr_out);
  requires \valid(spp_payload_out + (0 .. SDLS_TM_FRAME_BYTES - 1));
  requires \valid(spp_payload_len_out);
  requires \valid(rs_errors_out);
  requires \separated(ctx,
                      cadu_in + (0 .. SDLS_LINK_CADU_BYTES - 1),
                      tm_hdr_out,
                      spi_out,
                      spp_hdr_out,
                      spp_payload_out + (0 .. SDLS_TM_FRAME_BYTES - 1),
                      spp_payload_len_out,
                      rs_errors_out);
  terminates \true;
  exits \false;
  assigns ctx->sas[0 .. SDLS_MAX_SAS - 1].arsn,
          ctx->log[0 .. SDLS_MAX_LOG_ENTRIES - 1],
          ctx->log_count,
          ctx->total_events,
          ctx->alarm_flag,
          *tm_hdr_out,
          *spi_out,
          *spp_hdr_out,
          spp_payload_out[0 .. SDLS_TM_FRAME_BYTES - 1],
          *spp_payload_len_out,
          *rs_errors_out;
  ensures SdlsCtxValid(ctx);
  ensures *spp_payload_len_out <= SDLS_LINK_MAX_SPP_PAYLOAD;
  ensures \result != SDLS_OK ==> (
    *spi_out == 0 &&
    *spp_payload_len_out == 0 &&
    (\forall integer i; 0 <= i < SDLS_TM_FRAME_BYTES ==> spp_payload_out[i] == 0)
  );
  ensures \result == SDLS_OK ==> (
    0 <= *rs_errors_out <= CCSDS_RS_T &&
    *spi_out < SDLS_MAX_SAS &&
    CCSDS_SppHdrValid(*spp_hdr_out) &&
    *spp_payload_len_out == (integer)spp_hdr_out->data_len + 1
  );
*/
int32_t sdls_link_rx_packet(sdls_ctx_t *ctx,
                            const uint8_t cadu_in[CCSDS_ASM_BYTES + CCSDS_RS_N],
                            ccsds_tm_hdr_t *tm_hdr_out,
                            uint16_t *spi_out,
                            ccsds_spp_hdr_t *spp_hdr_out,
                            uint8_t *spp_payload_out,
                            uint32_t *spp_payload_len_out,
                            int32_t *rs_errors_out);

#endif /* SDLS_LINK_SPEC_H */
