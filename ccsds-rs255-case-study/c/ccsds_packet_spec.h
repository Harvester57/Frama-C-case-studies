/*
 * ccsds_packet_spec.h -- Closed, zero-axiom ACSL specification and verified
 * ISO C99 API for Layer 4: CCSDS 133.0-B-2 Space Packet Primary Header,
 * CCSDS 132.0-B-3 TM Transfer Frame pack/unpack (I=1..5), and CCSDS 131.0-B-5
 * CADU TX/RX pipeline.
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero ACSL axioms, zero nested C comments inside ACSL blocks.
 */
#ifndef CCSDS_PACKET_SPEC_H
#define CCSDS_PACKET_SPEC_H

#include "ccsds_rs255_spec.h"
#include "ccsds_sync_crc_spec.h"

/*@
  // CCSDS 133.0-B-2 Space Packet Primary Header validity (Version 1 => version == 0)
  predicate CCSDS_SppHdrValid(ccsds_spp_hdr_t h) =
    h.version == 0 &&
    h.type <= 1 &&
    h.sec_hdr_flag <= 1 &&
    h.apid <= 0x07FF &&
    h.seq_flags <= 3 &&
    h.seq_count <= 0x3FFF;

  logic integer CCSDS_SppWord0(ccsds_spp_hdr_t h) =
    (integer)h.version * 8192 +
    (integer)h.type * 4096 +
    (integer)h.sec_hdr_flag * 2048 +
    (integer)h.apid;

  logic integer CCSDS_SppWord1(ccsds_spp_hdr_t h) =
    (integer)h.seq_flags * 16384 +
    (integer)h.seq_count;

  // CCSDS 132.0-B-3 TM Transfer Frame Primary Header validity (Version 1 => tf_version == 0)
  predicate CCSDS_TmHdrValid(ccsds_tm_hdr_t h) =
    h.tf_version == 0 &&
    h.scid <= 0x03FF &&
    h.vcid <= 7 &&
    h.ocf_flag <= 1 &&
    h.sec_hdr_flag <= 1 &&
    h.sync_flag <= 1 &&
    h.pkt_order_flag <= 1 &&
    h.seg_len_id <= 3 &&
    h.fhp <= 0x07FF;

  logic integer CCSDS_TmWord0(ccsds_tm_hdr_t h) =
    (integer)h.tf_version * 16384 +
    (integer)h.scid * 16 +
    (integer)h.vcid * 2 +
    (integer)h.ocf_flag;

  logic integer CCSDS_TmWord2(ccsds_tm_hdr_t h) =
    (integer)h.sec_hdr_flag * 32768 +
    (integer)h.sync_flag * 16384 +
    (integer)h.pkt_order_flag * 8192 +
    (integer)h.seg_len_id * 2048 +
    (integer)h.fhp;
*/

/* ============================================================================
 * Public Verified C99 API Contracts
 * ============================================================================ */

/*@
  requires \valid_read(hdr);
  requires \valid(out + (0 .. CCSDS_SPP_HDR_BYTES - 1));
  requires \separated(hdr, out + (0 .. CCSDS_SPP_HDR_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. CCSDS_SPP_HDR_BYTES - 1];
  ensures \result == 0 || \result == -1;
  ensures !CCSDS_SppHdrValid(*hdr) ==> \result == -1;
  ensures CCSDS_SppHdrValid(*hdr) ==> \result == 0;
  ensures \result == 0 ==> (
    out[0] == CCSDS_SppWord0(*hdr) / 256 &&
    out[1] == CCSDS_SppWord0(*hdr) % 256 &&
    out[2] == CCSDS_SppWord1(*hdr) / 256 &&
    out[3] == CCSDS_SppWord1(*hdr) % 256 &&
    out[4] == hdr->data_len / 256 &&
    out[5] == hdr->data_len % 256
  );
*/
int32_t ccsds_spp_encode_header(const ccsds_spp_hdr_t *hdr,
                                uint8_t out[CCSDS_SPP_HDR_BYTES]);

/*@
  requires \valid_read(in + (0 .. CCSDS_SPP_HDR_BYTES - 1));
  requires \valid(hdr);
  requires \separated(in + (0 .. CCSDS_SPP_HDR_BYTES - 1), hdr);
  terminates \true;
  exits \false;
  assigns *hdr;
  ensures \result == 0 || \result == -1;
  ensures (in[0] >> 5) != 0 ==> \result == -1;
  ensures (in[0] >> 5) == 0 ==> \result == 0;
  ensures \result == 0 ==> hdr->version == 0;
  ensures \result == 0 ==> CCSDS_SppHdrValid(*hdr);
  ensures \result == 0 ==> (
    hdr->type == (((integer)CCSDS_LoadU16BE(in[0], in[1]) / 4096) % 2) &&
    hdr->sec_hdr_flag == (((integer)CCSDS_LoadU16BE(in[0], in[1]) / 2048) % 2) &&
    hdr->apid == ((integer)CCSDS_LoadU16BE(in[0], in[1]) % 2048) &&
    hdr->seq_flags == (((integer)CCSDS_LoadU16BE(in[2], in[3]) / 16384) % 4) &&
    hdr->seq_count == ((integer)CCSDS_LoadU16BE(in[2], in[3]) % 16384) &&
    hdr->data_len == CCSDS_LoadU16BE(in[4], in[5])
  );
*/
int32_t ccsds_spp_decode_header(const uint8_t in[CCSDS_SPP_HDR_BYTES],
                                ccsds_spp_hdr_t *hdr);

/*@
  requires \valid_read(hdr);
  requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
    \valid_read(data + (0 .. (integer)interleave * CCSDS_TM_FRAME_BYTES - CCSDS_TM_HDR_BYTES - CCSDS_TM_FECF_BYTES - 1));
  requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
    \valid(frame + (0 .. (integer)interleave * CCSDS_TM_FRAME_BYTES - 1));
  requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
    \separated(hdr, frame + (0 .. (integer)interleave * CCSDS_TM_FRAME_BYTES - 1));
  requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
    \separated(data + (0 .. (integer)interleave * CCSDS_TM_FRAME_BYTES - CCSDS_TM_HDR_BYTES - CCSDS_TM_FECF_BYTES - 1),
               frame + (0 .. (integer)interleave * CCSDS_TM_FRAME_BYTES - 1));
  terminates \true;
  exits \false;
  assigns frame[0 .. ((1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE)
                      ? ((integer)interleave * CCSDS_TM_FRAME_BYTES - 1) : -1)];
  ensures \result == 0 || \result == -1;
  ensures (interleave == 0 || interleave > CCSDS_RS_MAX_INTERLEAVE || !CCSDS_TmHdrValid(\old(*hdr))) ==> \result == -1;
  ensures (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE && CCSDS_TmHdrValid(\old(*hdr))) ==> \result == 0;
  ensures \result == 0 ==> (
    frame[0] == CCSDS_TmWord0(\old(*hdr)) / 256 &&
    frame[1] == CCSDS_TmWord0(\old(*hdr)) % 256 &&
    frame[2] == \old(hdr->mc_frame_cnt) &&
    frame[3] == \old(hdr->vc_frame_cnt) &&
    frame[4] == CCSDS_TmWord2(\old(*hdr)) / 256 &&
    frame[5] == CCSDS_TmWord2(\old(*hdr)) % 256
  );
  ensures \result == 0 ==>
    (\forall integer i; 0 <= i < (integer)interleave * CCSDS_TM_FRAME_BYTES - CCSDS_TM_HDR_BYTES - CCSDS_TM_FECF_BYTES ==>
      frame[CCSDS_TM_HDR_BYTES + i] == \old(data[i]));
  ensures \result == 0 ==>
    CCSDS_LoadU16BE(frame[(integer)interleave * CCSDS_TM_FRAME_BYTES - 2],
                    frame[(integer)interleave * CCSDS_TM_FRAME_BYTES - 1]) ==
      CCSDS_Crc16Acc(frame, (integer)interleave * CCSDS_TM_FRAME_BYTES - 2);
*/
int32_t ccsds_tm_frame_pack_interleaved(const ccsds_tm_hdr_t *hdr,
                                        const uint8_t *data,
                                        uint8_t interleave,
                                        uint8_t *frame);

/*@
  requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
    \valid_read(frame + (0 .. (integer)interleave * CCSDS_TM_FRAME_BYTES - 1));
  requires \valid(hdr);
  requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
    \valid(data + (0 .. (integer)interleave * CCSDS_TM_FRAME_BYTES - CCSDS_TM_HDR_BYTES - CCSDS_TM_FECF_BYTES - 1));
  requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
    \separated(frame + (0 .. (integer)interleave * CCSDS_TM_FRAME_BYTES - 1), hdr,
               data + (0 .. (integer)interleave * CCSDS_TM_FRAME_BYTES - CCSDS_TM_HDR_BYTES - CCSDS_TM_FECF_BYTES - 1));
  terminates \true;
  exits \false;
  assigns *hdr, data[0 .. ((1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE)
                           ? ((integer)interleave * CCSDS_TM_FRAME_BYTES - CCSDS_TM_HDR_BYTES - CCSDS_TM_FECF_BYTES - 1) : -1)];
  ensures \result == 0 || \result == -1;
  ensures (interleave == 0 || interleave > CCSDS_RS_MAX_INTERLEAVE) ==> \result == -1;
  ensures (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE &&
           \at(CCSDS_Crc16Acc(frame, (integer)interleave * CCSDS_TM_FRAME_BYTES - 2), Pre) !=
             CCSDS_LoadU16BE(\old(frame[(integer)interleave * CCSDS_TM_FRAME_BYTES - 2]),
                             \old(frame[(integer)interleave * CCSDS_TM_FRAME_BYTES - 1]))) ==> \result == -1;
  ensures (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE && (\old(frame[0]) >> 6) != 0) ==> \result == -1;
  ensures (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE &&
           \at(CCSDS_Crc16Acc(frame, (integer)interleave * CCSDS_TM_FRAME_BYTES - 2), Pre) ==
             CCSDS_LoadU16BE(\old(frame[(integer)interleave * CCSDS_TM_FRAME_BYTES - 2]),
                             \old(frame[(integer)interleave * CCSDS_TM_FRAME_BYTES - 1])) &&
           (\old(frame[0]) >> 6) == 0) ==> \result == 0;
  ensures \result == 0 ==> hdr->tf_version == 0;
  ensures \result == 0 ==> CCSDS_TmHdrValid(*hdr);
  ensures \result == 0 ==> hdr->scid == (((integer)CCSDS_LoadU16BE(\old(frame[0]), \old(frame[1])) / 16) % 1024);
  ensures \result == 0 ==> hdr->vcid == (((integer)CCSDS_LoadU16BE(\old(frame[0]), \old(frame[1])) / 2) % 8);
  ensures \result == 0 ==> hdr->ocf_flag == ((integer)CCSDS_LoadU16BE(\old(frame[0]), \old(frame[1])) % 2);
  ensures \result == 0 ==> hdr->mc_frame_cnt == \old(frame[2]);
  ensures \result == 0 ==> hdr->vc_frame_cnt == \old(frame[3]);
  ensures \result == 0 ==> hdr->sec_hdr_flag == (((integer)CCSDS_LoadU16BE(\old(frame[4]), \old(frame[5])) / 32768) % 2);
  ensures \result == 0 ==> hdr->sync_flag == (((integer)CCSDS_LoadU16BE(\old(frame[4]), \old(frame[5])) / 16384) % 2);
  ensures \result == 0 ==> hdr->pkt_order_flag == (((integer)CCSDS_LoadU16BE(\old(frame[4]), \old(frame[5])) / 8192) % 2);
  ensures \result == 0 ==> hdr->seg_len_id == (((integer)CCSDS_LoadU16BE(\old(frame[4]), \old(frame[5])) / 2048) % 4);
  ensures \result == 0 ==> hdr->fhp == ((integer)CCSDS_LoadU16BE(\old(frame[4]), \old(frame[5])) % 2048);
  ensures \result == 0 ==>
    (\forall integer i; 0 <= i < (integer)interleave * CCSDS_TM_FRAME_BYTES - CCSDS_TM_HDR_BYTES - CCSDS_TM_FECF_BYTES ==>
      data[i] == \old(frame[CCSDS_TM_HDR_BYTES + i]));
*/
int32_t ccsds_tm_frame_unpack_interleaved(const uint8_t *frame,
                                          uint8_t interleave,
                                          ccsds_tm_hdr_t *hdr,
                                          uint8_t *data);

/*@
  requires \valid_read(hdr);
  requires \valid_read(data + (0 .. CCSDS_TM_DATA_BYTES - 1));
  requires \valid(frame + (0 .. CCSDS_TM_FRAME_BYTES - 1));
  requires \separated(hdr, frame + (0 .. CCSDS_TM_FRAME_BYTES - 1));
  requires \separated(data + (0 .. CCSDS_TM_DATA_BYTES - 1),
                      frame + (0 .. CCSDS_TM_FRAME_BYTES - 1));
  terminates \true;
  exits \false;
  assigns frame[0 .. CCSDS_TM_FRAME_BYTES - 1];
  ensures \result == 0 || \result == -1;
  ensures !CCSDS_TmHdrValid(\old(*hdr)) ==> \result == -1;
  ensures CCSDS_TmHdrValid(\old(*hdr)) ==> \result == 0;
  ensures \result == 0 ==> (
    frame[0] == CCSDS_TmWord0(\old(*hdr)) / 256 &&
    frame[1] == CCSDS_TmWord0(\old(*hdr)) % 256 &&
    frame[2] == \old(hdr->mc_frame_cnt) &&
    frame[3] == \old(hdr->vc_frame_cnt) &&
    frame[4] == CCSDS_TmWord2(\old(*hdr)) / 256 &&
    frame[5] == CCSDS_TmWord2(\old(*hdr)) % 256
  );
  ensures \result == 0 ==>
    (\forall integer i; 0 <= i < CCSDS_TM_DATA_BYTES ==>
      frame[CCSDS_TM_HDR_BYTES + i] == \old(data[i]));
  ensures \result == 0 ==>
    CCSDS_LoadU16BE(frame[CCSDS_TM_FRAME_BYTES - 2], frame[CCSDS_TM_FRAME_BYTES - 1]) ==
      CCSDS_Crc16Acc(frame, CCSDS_TM_FRAME_BYTES - 2);
*/
int32_t ccsds_tm_frame_pack(const ccsds_tm_hdr_t *hdr,
                            const uint8_t data[CCSDS_TM_DATA_BYTES],
                            uint8_t frame[CCSDS_TM_FRAME_BYTES]);

/*@
  requires \valid_read(frame + (0 .. CCSDS_TM_FRAME_BYTES - 1));
  requires \valid(hdr);
  requires \valid(data + (0 .. CCSDS_TM_DATA_BYTES - 1));
  requires \separated(frame + (0 .. CCSDS_TM_FRAME_BYTES - 1), hdr,
                      data + (0 .. CCSDS_TM_DATA_BYTES - 1));
  terminates \true;
  exits \false;
  assigns *hdr, data[0 .. CCSDS_TM_DATA_BYTES - 1];
  ensures \result == 0 || \result == -1;
  ensures \at(CCSDS_Crc16Acc(frame, CCSDS_TM_FRAME_BYTES - 2), Pre) !=
            CCSDS_LoadU16BE(\old(frame[CCSDS_TM_FRAME_BYTES - 2]),
                            \old(frame[CCSDS_TM_FRAME_BYTES - 1])) ==> \result == -1;
  ensures (\old(frame[0]) >> 6) != 0 ==> \result == -1;
  ensures (\at(CCSDS_Crc16Acc(frame, CCSDS_TM_FRAME_BYTES - 2), Pre) ==
             CCSDS_LoadU16BE(\old(frame[CCSDS_TM_FRAME_BYTES - 2]),
                             \old(frame[CCSDS_TM_FRAME_BYTES - 1])) &&
           (\old(frame[0]) >> 6) == 0) ==> \result == 0;
  ensures \result == 0 ==> hdr->tf_version == 0;
  ensures \result == 0 ==> CCSDS_TmHdrValid(*hdr);
  ensures \result == 0 ==> hdr->scid == (((integer)CCSDS_LoadU16BE(\old(frame[0]), \old(frame[1])) / 16) % 1024);
  ensures \result == 0 ==> hdr->vcid == (((integer)CCSDS_LoadU16BE(\old(frame[0]), \old(frame[1])) / 2) % 8);
  ensures \result == 0 ==> hdr->ocf_flag == ((integer)CCSDS_LoadU16BE(\old(frame[0]), \old(frame[1])) % 2);
  ensures \result == 0 ==> hdr->mc_frame_cnt == \old(frame[2]);
  ensures \result == 0 ==> hdr->vc_frame_cnt == \old(frame[3]);
  ensures \result == 0 ==> hdr->sec_hdr_flag == (((integer)CCSDS_LoadU16BE(\old(frame[4]), \old(frame[5])) / 32768) % 2);
  ensures \result == 0 ==> hdr->sync_flag == (((integer)CCSDS_LoadU16BE(\old(frame[4]), \old(frame[5])) / 16384) % 2);
  ensures \result == 0 ==> hdr->pkt_order_flag == (((integer)CCSDS_LoadU16BE(\old(frame[4]), \old(frame[5])) / 8192) % 2);
  ensures \result == 0 ==> hdr->seg_len_id == (((integer)CCSDS_LoadU16BE(\old(frame[4]), \old(frame[5])) / 2048) % 4);
  ensures \result == 0 ==> hdr->fhp == ((integer)CCSDS_LoadU16BE(\old(frame[4]), \old(frame[5])) % 2048);
  ensures \result == 0 ==>
    (\forall integer i; 0 <= i < CCSDS_TM_DATA_BYTES ==>
      data[i] == \old(frame[CCSDS_TM_HDR_BYTES + i]));
*/
int32_t ccsds_tm_frame_unpack(const uint8_t frame[CCSDS_TM_FRAME_BYTES],
                              ccsds_tm_hdr_t *hdr,
                              uint8_t data[CCSDS_TM_DATA_BYTES]);

/*@
  requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
    \valid_read(frames + (0 .. (integer)interleave * CCSDS_TM_FRAME_BYTES - 1));
  requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
    \valid(cadu_out + (0 .. CCSDS_ASM_BYTES + (integer)interleave * CCSDS_RS_N - 1));
  requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
    \separated(frames + (0 .. (integer)interleave * CCSDS_TM_FRAME_BYTES - 1),
               cadu_out + (0 .. CCSDS_ASM_BYTES + (integer)interleave * CCSDS_RS_N - 1));
  terminates \true;
  exits \false;
  assigns cadu_out[0 .. ((1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE)
                         ? (CCSDS_ASM_BYTES + (integer)interleave * CCSDS_RS_N - 1) : -1)];
  ensures \result == 0 || \result == -1;
  ensures (interleave == 0 || interleave > CCSDS_RS_MAX_INTERLEAVE) ==> \result == -1;
  ensures (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==> \result == 0;
  ensures \result == 0 ==> CCSDS_AsmMatch(cadu_out);
  ensures (\result == 0 && randomize == 0) ==>
    (\forall integer k; 0 <= k < (integer)interleave * CCSDS_RS_N ==>
      cadu_out[CCSDS_ASM_BYTES + k] ==
        CCSDS_RsInterleaveByte(frames, interleave, dual_basis, k));
  ensures (\result == 0 && randomize != 0) ==>
    (\forall integer k; 0 <= k < (integer)interleave * CCSDS_RS_N ==>
      cadu_out[CCSDS_ASM_BYTES + k] ==
        (uint8_t)(CCSDS_RsInterleaveByte(frames, interleave, dual_basis, k) ^
                  CCSDS_PrngSeqByte(k)));
*/
int32_t ccsds_cadu_tx_packet(const uint8_t *frames,
                             uint8_t interleave,
                             uint8_t dual_basis,
                             uint8_t randomize,
                             uint8_t *cadu_out);

/*@
  requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
    \valid_read(cadu_in + (0 .. CCSDS_ASM_BYTES + (integer)interleave * CCSDS_RS_N - 1));
  requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
    \valid(frames_out + (0 .. (integer)interleave * CCSDS_TM_FRAME_BYTES - 1));
  requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
    \separated(cadu_in + (0 .. CCSDS_ASM_BYTES + (integer)interleave * CCSDS_RS_N - 1),
               frames_out + (0 .. (integer)interleave * CCSDS_TM_FRAME_BYTES - 1));
  terminates \true;
  exits \false;
  assigns frames_out[0 .. ((1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE)
                           ? ((integer)interleave * CCSDS_TM_FRAME_BYTES - 1) : -1)];
  ensures \result == -1 || (0 <= \result <= (integer)interleave * CCSDS_RS_T);
  ensures (interleave == 0 || interleave > CCSDS_RS_MAX_INTERLEAVE) ==> \result == -1;
  ensures (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE && !CCSDS_AsmMatch(cadu_in)) ==>
    \result == -1;
  ensures (\result == -1 && 1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
    (\forall integer k; 0 <= k < (integer)interleave * CCSDS_TM_FRAME_BYTES ==>
      frames_out[k] == \old(frames_out[k]));
  ensures \result >= 0 ==> (
    CCSDS_Crc16Acc(frames_out, (integer)interleave * CCSDS_TM_FRAME_BYTES - 2) ==
      CCSDS_LoadU16BE(frames_out[(integer)interleave * CCSDS_TM_FRAME_BYTES - 2],
                      frames_out[(integer)interleave * CCSDS_TM_FRAME_BYTES - 1]) &&
    (frames_out[0] >> 6) == 0
  );
*/
int32_t ccsds_cadu_rx_packet(const uint8_t *cadu_in,
                             uint8_t interleave,
                             uint8_t dual_basis,
                             uint8_t randomize,
                             uint8_t *frames_out);

#endif /* CCSDS_PACKET_SPEC_H */
