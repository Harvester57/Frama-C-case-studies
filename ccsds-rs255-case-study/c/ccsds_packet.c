/*
 * ccsds_packet.c -- Verified ISO C99 implementation of Layer 4:
 * CCSDS 133.0-B-2 Space Packet Primary Header encode/decode,
 * CCSDS 132.0-B-3 TM Transfer Frame pack/unpack with CRC-16 FECF (I=1..5), and
 * CCSDS 131.0-B-5 CADU TX/RX pipeline (ASM + PRNG + RS(255,223) I=1..5).
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero signed-shift UB.
 */
#include "ccsds_packet_spec.h"

int32_t ccsds_spp_encode_header(const ccsds_spp_hdr_t *hdr,
                                uint8_t out[CCSDS_SPP_HDR_BYTES]) {
  uint32_t word0;
  uint32_t word1;
  uint32_t word2;

  if (hdr->version != 0U ||
      hdr->type > 1U ||
      hdr->sec_hdr_flag > 1U ||
      hdr->apid > 0x07FFU ||
      hdr->seq_flags > 3U ||
      hdr->seq_count > 0x3FFFU) {
    return -1;
  }

  word0 = (uint32_t)hdr->version * 8192U +
          (uint32_t)hdr->type * 4096U +
          (uint32_t)hdr->sec_hdr_flag * 2048U +
          (uint32_t)hdr->apid;
  word1 = (uint32_t)hdr->seq_flags * 16384U +
          (uint32_t)hdr->seq_count;
  word2 = (uint32_t)hdr->data_len;

  out[0] = (uint8_t)(word0 / 256U);
  out[1] = (uint8_t)(word0 % 256U);
  out[2] = (uint8_t)(word1 / 256U);
  out[3] = (uint8_t)(word1 % 256U);
  out[4] = (uint8_t)(word2 / 256U);
  out[5] = (uint8_t)(word2 % 256U);
  return 0;
}

int32_t ccsds_spp_decode_header(const uint8_t in[CCSDS_SPP_HDR_BYTES],
                                ccsds_spp_hdr_t *hdr) {
  uint32_t ver = (uint32_t)in[0] >> 5U;
  uint32_t word0;
  uint32_t word1;
  uint16_t word2;

  if (ver != 0U) {
    return -1;
  }

  word0 = (uint32_t)in[0] * 256U + (uint32_t)in[1];
  word1 = (uint32_t)in[2] * 256U + (uint32_t)in[3];
  word2 = (uint16_t)((uint32_t)in[4] * 256U + (uint32_t)in[5]);

  hdr->version = 0U;
  hdr->type = (uint8_t)((word0 / 4096U) % 2U);
  hdr->sec_hdr_flag = (uint8_t)((word0 / 2048U) % 2U);
  hdr->apid = (uint16_t)(word0 % 2048U);
  hdr->seq_flags = (uint8_t)((word1 / 16384U) % 4U);
  hdr->seq_count = (uint16_t)(word1 % 16384U);
  hdr->data_len = word2;
  return 0;
}

/*@
  requires \valid_read(hdr);
  requires CCSDS_TmHdrValid(*hdr);
  requires \valid(frame + (0 .. CCSDS_TM_HDR_BYTES - 1));
  requires \separated(hdr, frame + (0 .. CCSDS_TM_HDR_BYTES - 1));
  terminates \true;
  exits \false;
  assigns frame[0 .. CCSDS_TM_HDR_BYTES - 1];
  ensures frame[0] == CCSDS_TmWord0(\old(*hdr)) / 256;
  ensures frame[1] == CCSDS_TmWord0(\old(*hdr)) % 256;
  ensures frame[2] == \old(hdr->mc_frame_cnt);
  ensures frame[3] == \old(hdr->vc_frame_cnt);
  ensures frame[4] == CCSDS_TmWord2(\old(*hdr)) / 256;
  ensures frame[5] == CCSDS_TmWord2(\old(*hdr)) % 256;
*/
static void ccsds_tm_write_hdr(const ccsds_tm_hdr_t *hdr,
                               uint8_t frame[CCSDS_TM_HDR_BYTES]) {
  uint32_t word0 = (uint32_t)hdr->tf_version * 16384U +
                   (uint32_t)hdr->scid * 16U +
                   (uint32_t)hdr->vcid * 2U +
                   (uint32_t)hdr->ocf_flag;
  uint32_t word2 = (uint32_t)hdr->sec_hdr_flag * 32768U +
                   (uint32_t)hdr->sync_flag * 16384U +
                   (uint32_t)hdr->pkt_order_flag * 8192U +
                   (uint32_t)hdr->seg_len_id * 2048U +
                   (uint32_t)hdr->fhp;

  frame[0] = (uint8_t)(word0 / 256U);
  frame[1] = (uint8_t)(word0 % 256U);
  frame[2] = hdr->mc_frame_cnt;
  frame[3] = hdr->vc_frame_cnt;
  frame[4] = (uint8_t)(word2 / 256U);
  frame[5] = (uint8_t)(word2 % 256U);
}

int32_t ccsds_tm_frame_pack_interleaved(const ccsds_tm_hdr_t *hdr,
                                        const uint8_t *data,
                                        uint8_t interleave,
                                        uint8_t *frame) {
  uint16_t fecf;
  size_t frame_len;
  size_t data_len;
  size_t body_len;
  size_t i;

  if (interleave < 1U || interleave > CCSDS_RS_MAX_INTERLEAVE) {
    return -1;
  }

  if (hdr->tf_version != 0U ||
      hdr->scid > 0x03FFU ||
      hdr->vcid > 7U ||
      hdr->ocf_flag > 1U ||
      hdr->sec_hdr_flag > 1U ||
      hdr->sync_flag > 1U ||
      hdr->pkt_order_flag > 1U ||
      hdr->seg_len_id > 3U ||
      hdr->fhp > 0x07FFU) {
    return -1;
  }

  frame_len = (size_t)interleave * (size_t)CCSDS_TM_FRAME_BYTES;
  body_len = frame_len - (size_t)CCSDS_TM_FECF_BYTES;
  data_len = body_len - (size_t)CCSDS_TM_HDR_BYTES;

  ccsds_tm_write_hdr(hdr, frame);

  /*@
    loop invariant 0 <= i <= data_len;
    loop invariant \forall integer k; 0 <= k < i ==>
      frame[CCSDS_TM_HDR_BYTES + k] == \at(data[k], Pre);
    loop assigns i, frame[CCSDS_TM_HDR_BYTES .. (integer)body_len - 1];
    loop variant data_len - i;
  */
  for (i = 0U; i < data_len; i++) {
    frame[CCSDS_TM_HDR_BYTES + i] = data[i];
  }

  fecf = ccsds_crc16_ccitt(frame, body_len);
  /*@ ghost BeforeFecf: ; */
  frame[body_len] = (uint8_t)(fecf / 256U);
  frame[body_len + 1U] = (uint8_t)(fecf % 256U);
  /*@ ghost
    size_t gi;
    /@
      loop invariant 0 <= gi <= body_len;
      loop invariant CCSDS_Crc16Acc{Here}(frame, gi) == CCSDS_Crc16Acc{BeforeFecf}(frame, gi);
      loop assigns gi;
      loop variant body_len - gi;
    @/
    for (gi = 0U; gi < body_len; gi++) {
    }
  */
  return 0;
}

int32_t ccsds_tm_frame_unpack_interleaved(const uint8_t *frame,
                                          uint8_t interleave,
                                          ccsds_tm_hdr_t *hdr,
                                          uint8_t *data) {
  uint32_t tf_ver;
  uint32_t word0;
  uint32_t word2;
  uint8_t mc;
  uint8_t vc;
  size_t frame_len;
  size_t data_len;
  size_t i;

  if (interleave < 1U || interleave > CCSDS_RS_MAX_INTERLEAVE) {
    return -1;
  }

  frame_len = (size_t)interleave * (size_t)CCSDS_TM_FRAME_BYTES;
  data_len = frame_len - (size_t)CCSDS_TM_HDR_BYTES - (size_t)CCSDS_TM_FECF_BYTES;

  if (ccsds_crc16_verify(frame, frame_len) != 1) {
    return -1;
  }

  tf_ver = (uint32_t)frame[0] >> 6U;
  if (tf_ver != 0U) {
    return -1;
  }

  word0 = (uint32_t)frame[0] * 256U + (uint32_t)frame[1];
  mc = frame[2];
  vc = frame[3];
  word2 = (uint32_t)frame[4] * 256U + (uint32_t)frame[5];

  /*@
    loop invariant 0 <= i <= data_len;
    loop invariant \forall integer k; 0 <= k < i ==>
      data[k] == \at(frame[CCSDS_TM_HDR_BYTES + k], Pre);
    loop assigns i, data[0 .. (integer)data_len - 1];
    loop variant data_len - i;
  */
  for (i = 0U; i < data_len; i++) {
    data[i] = frame[CCSDS_TM_HDR_BYTES + i];
  }

  hdr->tf_version = 0U;
  hdr->scid = (uint16_t)((word0 / 16U) % 1024U);
  hdr->vcid = (uint8_t)((word0 / 2U) % 8U);
  hdr->ocf_flag = (uint8_t)(word0 % 2U);
  hdr->mc_frame_cnt = mc;
  hdr->vc_frame_cnt = vc;
  hdr->sec_hdr_flag = (uint8_t)((word2 / 32768U) % 2U);
  hdr->sync_flag = (uint8_t)((word2 / 16384U) % 2U);
  hdr->pkt_order_flag = (uint8_t)((word2 / 8192U) % 2U);
  hdr->seg_len_id = (uint8_t)((word2 / 2048U) % 4U);
  hdr->fhp = (uint16_t)(word2 % 2048U);

  return 0;
}

int32_t ccsds_tm_frame_pack(const ccsds_tm_hdr_t *hdr,
                            const uint8_t data[CCSDS_TM_DATA_BYTES],
                            uint8_t frame[CCSDS_TM_FRAME_BYTES]) {
  return ccsds_tm_frame_pack_interleaved(hdr, data, 1U, frame);
}

int32_t ccsds_tm_frame_unpack(const uint8_t frame[CCSDS_TM_FRAME_BYTES],
                              ccsds_tm_hdr_t *hdr,
                              uint8_t data[CCSDS_TM_DATA_BYTES]) {
  return ccsds_tm_frame_unpack_interleaved(frame, 1U, hdr, data);
}

int32_t ccsds_cadu_tx_packet(const uint8_t *frames,
                             uint8_t interleave,
                             uint8_t dual_basis,
                             uint8_t randomize,
                             uint8_t *cadu_out) {
  size_t cb_len;

  if (interleave < 1U || interleave > CCSDS_RS_MAX_INTERLEAVE) {
    return -1;
  }

  (void)ccsds_rs_interleave_encode(frames, interleave, dual_basis,
                                   cadu_out + CCSDS_ASM_BYTES);

  /*@ ghost AfterEncode: ; */
  cb_len = (size_t)interleave * (size_t)CCSDS_RS_N;
  if (randomize != 0U) {
    ccsds_derandomize(cadu_out + CCSDS_ASM_BYTES, cb_len);
  }

  ccsds_asm_write(cadu_out);

  /*@ ghost
    uint32_t gf;
    /@
      loop invariant 0 <= gf <= interleave;
      loop invariant \forall integer c; 0 <= c < gf ==>
        (\forall integer j; 0 <= j < CCSDS_RS_PARITY ==>
          CCSDS_RsLfsrStridedByte{Here}(frames, interleave, c, dual_basis, CCSDS_RS_K, j) ==
            CCSDS_RsLfsrStridedByte{AfterEncode}(frames, interleave, c, dual_basis, CCSDS_RS_K, j));
      loop assigns gf;
      loop variant interleave - gf;
    @/
    for (gf = 0U; gf < (uint32_t)interleave; gf++) {
      uint32_t gn;
      /@
        loop invariant 0 <= gn <= CCSDS_RS_K;
        loop invariant \forall integer j; 0 <= j < CCSDS_RS_PARITY ==>
          CCSDS_RsLfsrStridedByte{Here}(frames, interleave, gf, dual_basis, gn, j) ==
            CCSDS_RsLfsrStridedByte{AfterEncode}(frames, interleave, gf, dual_basis, gn, j);
        loop assigns gn;
        loop variant CCSDS_RS_K - gn;
      @/
      for (gn = 0U; gn < CCSDS_RS_K; gn++) {
        /@ assert \let fidx = (integer)gn * (integer)interleave + (integer)gf;
             frames[fidx] == \at(frames[fidx], AfterEncode); @/
      }
    }
    /@ assert interleave == 1 || interleave == 2 || interleave == 3 ||
              interleave == 4 || interleave == 5; @/
    /@ assert \forall integer k; 0 <= k < (integer)interleave * CCSDS_RS_K ==>
         frames[k] == \at(frames[k], AfterEncode); @/
    /@ assert \forall integer k;
         (integer)interleave * CCSDS_RS_K <= k < (integer)interleave * CCSDS_RS_N ==>
         0 <= (k / (integer)interleave) - CCSDS_RS_K < CCSDS_RS_PARITY &&
         0 <= k % (integer)interleave < (integer)interleave; @/
    /@ assert \forall integer k; 0 <= k < (integer)interleave * CCSDS_RS_N ==>
         CCSDS_RsInterleaveByte{Here}(frames, interleave, dual_basis, k) ==
           CCSDS_RsInterleaveByte{AfterEncode}(frames, interleave, dual_basis, k); @/
  */

  return 0;
}

int32_t ccsds_cadu_rx_packet(const uint8_t *cadu_in,
                             uint8_t interleave,
                             uint8_t dual_basis,
                             uint8_t randomize,
                             uint8_t *frames_out) {
  uint8_t work[CCSDS_RS_MAX_INTERLEAVE * CCSDS_RS_N];
  uint8_t decoded[CCSDS_RS_MAX_INTERLEAVE * CCSDS_TM_FRAME_BYTES];
  size_t cb_len;
  size_t frames_len;
  size_t i;
  uint32_t tf_ver;
  int32_t err_cnt;

  if (interleave < 1U || interleave > CCSDS_RS_MAX_INTERLEAVE) {
    return -1;
  }

  if (ccsds_asm_check(cadu_in) != 1) {
    return -1;
  }

  cb_len = (size_t)interleave * (size_t)CCSDS_RS_N;
  /*@
    loop invariant 0 <= i <= cb_len;
    loop assigns i, work[0 .. cb_len - 1];
    loop variant cb_len - i;
  */
  for (i = 0U; i < cb_len; i++) {
    work[i] = cadu_in[CCSDS_ASM_BYTES + i];
  }

  if (randomize != 0U) {
    ccsds_derandomize(work, cb_len);
  }

  err_cnt = ccsds_rs_interleave_decode(work, interleave, dual_basis, decoded);
  if (err_cnt < 0) {
    return -1;
  }

  /* CCSDS 132.0-B-3: single (223 * I)-byte TM Transfer Frame with 1 trailing FECF and tf_version == 0 */
  frames_len = (size_t)interleave * (size_t)CCSDS_TM_FRAME_BYTES;
  if (ccsds_crc16_verify(decoded, frames_len) != 1) {
    return -1;
  }

  tf_ver = (uint32_t)(decoded[0] & 0xC0U);
  if (tf_ver != 0U) {
    return -1;
  }

  /*@ ghost BeforeCopy: ; */
  /*@ assert (integer)frames_len == (integer)interleave * CCSDS_TM_FRAME_BYTES; */
  /*@ assert CCSDS_Crc16Acc{BeforeCopy}(&decoded[0], (integer)frames_len - CCSDS_TM_FECF_BYTES) ==
             CCSDS_LoadU16BE(\at(decoded[frames_len - 2], BeforeCopy),
                             \at(decoded[frames_len - 1], BeforeCopy)); */
  /*@ assert (\at(decoded[0], BeforeCopy) & 0xC0) == 0; */
  /*@
    loop invariant 0 <= i <= frames_len;
    loop invariant \forall integer k; 0 <= k < i ==>
      frames_out[k] == \at(decoded[k], BeforeCopy);
    loop assigns i, frames_out[0 .. frames_len - 1];
    loop variant frames_len - i;
  */
  for (i = 0U; i < frames_len; i++) {
    frames_out[i] = decoded[i];
  }

  /*@ ghost
    size_t gk;
    /@
      loop invariant 0 <= gk <= frames_len - CCSDS_TM_FECF_BYTES;
      loop invariant CCSDS_Crc16Acc{Here}(frames_out, gk) ==
        CCSDS_Crc16Acc{BeforeCopy}(&decoded[0], gk);
      loop assigns gk;
      loop variant (frames_len - CCSDS_TM_FECF_BYTES) - gk;
    @/
    for (gk = 0U; gk < frames_len - (size_t)CCSDS_TM_FECF_BYTES; gk++) {
      /@ assert \let idx = (integer)gk; frames_out[idx] == \at(decoded[idx], BeforeCopy); @/
    }
    /@ assert CCSDS_Crc16Acc{Here}(frames_out, (integer)interleave * CCSDS_TM_FRAME_BYTES - 2) ==
              CCSDS_Crc16Acc{BeforeCopy}(&decoded[0], (integer)frames_len - CCSDS_TM_FECF_BYTES); @/
    /@ assert frames_out[(integer)interleave * CCSDS_TM_FRAME_BYTES - 2] ==
              \at(decoded[frames_len - 2], BeforeCopy); @/
    /@ assert frames_out[(integer)interleave * CCSDS_TM_FRAME_BYTES - 1] ==
              \at(decoded[frames_len - 1], BeforeCopy); @/
    /@ assert CCSDS_Crc16Acc{Here}(frames_out, (integer)interleave * CCSDS_TM_FRAME_BYTES - 2) ==
              CCSDS_LoadU16BE(frames_out[(integer)interleave * CCSDS_TM_FRAME_BYTES - 2],
                              frames_out[(integer)interleave * CCSDS_TM_FRAME_BYTES - 1]); @/
    /@ assert frames_out[0] == \at(decoded[0], BeforeCopy); @/
    /@ assert (frames_out[0] & 0xC0) == 0; @/
  */

  return err_cnt;
}
