/*
 * secp384r1_mlkem1024.c -- Pure ISO C99 implementation of Layer 2:
 * RFC 10024 SecP384r1MLKEM1024 Hybrid KEM (IANA group 0x11ED).
 *
 * Verified against closed, zero-axiom ACSL specification in
 * secp384r1_mlkem1024_spec.h.
 */
#include "secp384r1_mlkem1024_spec.h"

/* Copy 48 bytes preserving exact Bytes48BeVal equality for WP */
/*@
  requires \valid_read(src + (0 .. 47));
  requires \valid(dst + (0 .. 47));
  requires \separated(src + (0 .. 47), dst + (0 .. 47));
  terminates \true;
  exits \false;
  assigns dst[0 .. 47];
  ensures \forall integer i; 0 <= i < 48 ==> dst[i] == \old(src[i]);
  ensures Bytes48BeVal(dst) == Bytes48BeVal{Pre}(src);
*/
static void hybrid_copy48(const uint8_t src[48], uint8_t dst[48]) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= 48;
    loop invariant \forall integer k; 0 <= k < i ==> dst[k] == \at(src[k], Pre);
    loop invariant Bytes48BeValPrefix{Here}(dst, i) == Bytes48BeValPrefix{Pre}(src, i);
    loop assigns i, dst[0 .. 47];
    loop variant 48 - i;
  */
  for (i = 0U; i < 48U; i++) {
    dst[i] = src[i];
    /*@ ghost
      uint32_t t = 0U;
      /@
        loop invariant 0 <= t <= i;
        loop invariant Bytes48BeValPrefix{Here}(dst, t) == Bytes48BeValPrefix{Pre}(src, t);
        loop assigns t;
        loop variant i - t;
      @/
      while (t < i) {
        /@ assert \let idx = (integer)t; \at(dst[idx], Here) == \at(src[idx], Pre); @/
        /@ assert \let idx = (integer)t; Bytes48BeValPrefix{Here}(dst, idx + 1) == Bytes48BeValPrefix{Here}(dst, idx) * 256 + \at(dst[idx], Here); @/
        /@ assert \let idx = (integer)t; Bytes48BeValPrefix{Pre}(src, idx + 1) == Bytes48BeValPrefix{Pre}(src, idx) * 256 + \at(src[idx], Pre); @/
        t++;
      }
    */
    /*@ assert \let idx = (integer)i; Bytes48BeValPrefix{Here}(dst, idx) == Bytes48BeValPrefix{Pre}(src, idx); */
    /*@ assert \let idx = (integer)i; Bytes48BeValPrefix{Here}(dst, idx + 1) == Bytes48BeValPrefix{Here}(dst, idx) * 256 + \at(dst[idx], Here); */
    /*@ assert \let idx = (integer)i; Bytes48BeValPrefix{Pre}(src, idx + 1) == Bytes48BeValPrefix{Pre}(src, idx) * 256 + \at(src[idx], Pre); */
  }
}

/* Copy 32 bytes */
/*@
  requires \valid_read(src + (0 .. 31));
  requires \valid(dst + (0 .. 31));
  requires \separated(src + (0 .. 31), dst + (0 .. 31));
  terminates \true;
  exits \false;
  assigns dst[0 .. 31];
  ensures \forall integer i; 0 <= i < 32 ==> dst[i] == src[i];
*/
static void hybrid_copy32(const uint8_t src[32], uint8_t dst[32]) {
  uint32_t i;

  /*@
    loop invariant 0 <= i <= 32;
    loop invariant \forall integer k; 0 <= k < i ==> dst[k] == src[k];
    loop assigns i, dst[0 .. 31];
    loop variant 32 - i;
  */
  for (i = 0U; i < 32U; i++) {
    dst[i] = src[i];
  }
}

int secp384r1_mlkem1024_validate_client_share(const uint8_t client_share[1665]) {
  p384_affine_t pt;
  int16_t poly[MLKEM_N] = { 0 };
  uint32_t p;
  int ek_ok = 0;

  if (p384_uncompressed_decode(client_share, &pt) != 0) {
    return -1;
  }

  /*@
    loop invariant 0 <= p <= MLKEM_K;
    loop invariant ek_ok == 0 || ek_ok == -1;
    loop invariant (ek_ok == 0) <==>
      (\forall integer q; 0 <= q < p ==>
        (\forall integer k; 0 <= k < MLKEM_N ==>
          MlkemDecode12Raw(client_share + P384_UNCOMPRESSED_BYTES + q * MLKEM_POLY_BYTES, k) < MLKEM_Q));
    loop assigns p, ek_ok, poly[0 .. MLKEM_N - 1];
    loop variant MLKEM_K - p;
  */
  for (p = 0U; p < MLKEM_K; p++) {
    if (mlkem_byte_decode_12_strict(
          client_share + P384_UNCOMPRESSED_BYTES + (p * MLKEM_POLY_BYTES),
          poly) != 0) {
      ek_ok = -1;
    }
  }

  if (ek_ok != 0) {
    return -1;
  }
  return 0;
}

int secp384r1_mlkem1024_client_keygen(const uint8_t ec_sk[48],
                                      const uint8_t mlkem_d[32],
                                      const uint8_t mlkem_z[32],
                                      uint8_t client_share[1665],
                                      uint8_t mlkem_dk[3168]) {
  if (p384_ecdh_keygen(ec_sk, client_share) != 0) {
    secure_zero(client_share, HYBRID_CLIENT_SHARE_BYTES);
    secure_zero(mlkem_dk, MLKEM_DK_BYTES);
    return -1;
  }
L_cli_pk:
  if (mlkem1024_keygen_internal(mlkem_d,
                                mlkem_z,
                                client_share + P384_UNCOMPRESSED_BYTES,
                                mlkem_dk) != 0) {
    secure_zero(client_share, HYBRID_CLIENT_SHARE_BYTES);
    secure_zero(mlkem_dk, MLKEM_DK_BYTES);
    return -1;
  }

  /*@ ghost
    int t = 0;
    /@
      loop invariant 0 <= t <= 48;
      loop invariant Bytes48BeValPrefix{Here}(client_share + 1, t) == Bytes48BeValPrefix{L_cli_pk}(client_share + 1, t);
      loop invariant Bytes48BeValPrefix{Here}(client_share + 49, t) == Bytes48BeValPrefix{L_cli_pk}(client_share + 49, t);
      loop assigns t;
      loop variant 48 - t;
    @/
    while (t < 48) {
      /@ assert \let idx = (integer)t; \at((client_share + 1)[idx], Here) == \at((client_share + 1)[idx], L_cli_pk); @/
      /@ assert \let idx = (integer)t; \at((client_share + 49)[idx], Here) == \at((client_share + 49)[idx], L_cli_pk); @/
      /@ assert \let idx = (integer)t; Bytes48BeValPrefix{Here}(client_share + 1, idx + 1) == Bytes48BeValPrefix{Here}(client_share + 1, idx) * 256 + \at((client_share + 1)[idx], Here); @/
      /@ assert \let idx = (integer)t; Bytes48BeValPrefix{L_cli_pk}(client_share + 1, idx + 1) == Bytes48BeValPrefix{L_cli_pk}(client_share + 1, idx) * 256 + \at((client_share + 1)[idx], L_cli_pk); @/
      /@ assert \let idx = (integer)t; Bytes48BeValPrefix{Here}(client_share + 49, idx + 1) == Bytes48BeValPrefix{Here}(client_share + 49, idx) * 256 + \at((client_share + 49)[idx], Here); @/
      /@ assert \let idx = (integer)t; Bytes48BeValPrefix{L_cli_pk}(client_share + 49, idx + 1) == Bytes48BeValPrefix{L_cli_pk}(client_share + 49, idx) * 256 + \at((client_share + 49)[idx], L_cli_pk); @/
      t++;
    }
  */
  return 0;
}

/* Internal helper executing the P-384 + ML-KEM-1024 server steps cleanly
 * separated from the quantified HybridMlkemEkValid client-share check. */
/*@
  requires \valid_read(ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid_read(mlkem_m + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid_read(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  requires \valid(server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1));
  requires \valid(ss_ecdh + (0 .. P384_ECDH_SS_BYTES - 1));
  requires \valid(ss_mlkem + (0 .. MLKEM_SS_BYTES - 1));
  requires \separated(ec_sk + (0 .. P384_SCALAR_BYTES - 1),
                      server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      ss_ecdh + (0 .. P384_ECDH_SS_BYTES - 1),
                      ss_mlkem + (0 .. MLKEM_SS_BYTES - 1));
  requires \separated(mlkem_m + (0 .. MLKEM_SEED_BYTES - 1),
                      server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      ss_ecdh + (0 .. P384_ECDH_SS_BYTES - 1),
                      ss_mlkem + (0 .. MLKEM_SS_BYTES - 1));
  requires \separated(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1),
                      server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      ss_ecdh + (0 .. P384_ECDH_SS_BYTES - 1),
                      ss_mlkem + (0 .. MLKEM_SS_BYTES - 1));
  terminates \true;
  exits \false;
  assigns server_share[0 .. HYBRID_SERVER_SHARE_BYTES - 1],
          ss_ecdh[0 .. P384_ECDH_SS_BYTES - 1],
          ss_mlkem[0 .. MLKEM_SS_BYTES - 1];
  ensures \result == 0 || \result == -1;
  ensures !Bytes48ValidScalar{Pre}(ec_sk) ==> \result == -1;
  ensures \result == 0 ==>
    Bytes48ValidScalar{Pre}(ec_sk) &&
    server_share[0] == P384_UNCOMPRESSED_TAG &&
    Bytes48BeVal(server_share + 1) == P384EcdhPubX(Bytes48BeVal{Pre}(ec_sk)) &&
    Bytes48BeVal(server_share + 49) == P384EcdhPubY(Bytes48BeVal{Pre}(ec_sk)) &&
    Bytes48BeVal(ss_ecdh) ==
      P384EcdhSharedX(Bytes48BeVal{Pre}(ec_sk),
                      Bytes48BeVal{Pre}(client_share + 1),
                      Bytes48BeVal{Pre}(client_share + 49));
*/
static int hybrid_server_kem_steps(const uint8_t ec_sk[48],
                                   const uint8_t mlkem_m[32],
                                   const uint8_t client_share[1665],
                                   uint8_t server_share[1665],
                                   uint8_t ss_ecdh[48],
                                   uint8_t ss_mlkem[32]) {
  if (p384_ecdh_shared_secret(ec_sk, client_share, ss_ecdh) != 0) {
    return -1;
  }
L_step_ecdh:
  if (p384_ecdh_keygen(ec_sk, server_share) != 0) {
    return -1;
  }
L_step_pk:
  /*@ ghost
    int k0 = 0;
    /@
      loop invariant 0 <= k0 <= 48;
      loop invariant Bytes48BeValPrefix{L_step_ecdh}(ec_sk, k0) == Bytes48BeValPrefix{Pre}(ec_sk, k0);
      loop assigns k0;
      loop variant 48 - k0;
    @/
    while (k0 < 48) {
      /@ assert \let idx = (integer)k0; \at(ec_sk[idx], L_step_ecdh) == \at(ec_sk[idx], Pre); @/
      /@ assert \let idx = (integer)k0; Bytes48BeValPrefix{L_step_ecdh}(ec_sk, idx + 1) == Bytes48BeValPrefix{L_step_ecdh}(ec_sk, idx) * 256 + \at(ec_sk[idx], L_step_ecdh); @/
      /@ assert \let idx = (integer)k0; Bytes48BeValPrefix{Pre}(ec_sk, idx + 1) == Bytes48BeValPrefix{Pre}(ec_sk, idx) * 256 + \at(ec_sk[idx], Pre); @/
      k0++;
    }
  */

  if (mlkem1024_encaps_internal(client_share + P384_UNCOMPRESSED_BYTES,
                                mlkem_m,
                                server_share + P384_UNCOMPRESSED_BYTES,
                                ss_mlkem) != 0) {
    return -1;
  }

  /*@ ghost
    int k1 = 0;
    /@
      loop invariant 0 <= k1 <= 48;
      loop invariant Bytes48BeValPrefix{Here}(ss_ecdh, k1) == Bytes48BeValPrefix{L_step_ecdh}(ss_ecdh, k1);
      loop invariant Bytes48BeValPrefix{Here}(server_share + 1, k1) == Bytes48BeValPrefix{L_step_pk}(server_share + 1, k1);
      loop invariant Bytes48BeValPrefix{Here}(server_share + 49, k1) == Bytes48BeValPrefix{L_step_pk}(server_share + 49, k1);
      loop assigns k1;
      loop variant 48 - k1;
    @/
    while (k1 < 48) {
      /@ assert \let idx = (integer)k1; \at(ss_ecdh[idx], Here) == \at(ss_ecdh[idx], L_step_ecdh); @/
      /@ assert \let idx = (integer)k1; \at((server_share + 1)[idx], Here) == \at((server_share + 1)[idx], L_step_pk); @/
      /@ assert \let idx = (integer)k1; \at((server_share + 49)[idx], Here) == \at((server_share + 49)[idx], L_step_pk); @/
      /@ assert \let idx = (integer)k1; Bytes48BeValPrefix{Here}(ss_ecdh, idx + 1) == Bytes48BeValPrefix{Here}(ss_ecdh, idx) * 256 + \at(ss_ecdh[idx], Here); @/
      /@ assert \let idx = (integer)k1; Bytes48BeValPrefix{L_step_ecdh}(ss_ecdh, idx + 1) == Bytes48BeValPrefix{L_step_ecdh}(ss_ecdh, idx) * 256 + \at(ss_ecdh[idx], L_step_ecdh); @/
      /@ assert \let idx = (integer)k1; Bytes48BeValPrefix{Here}(server_share + 1, idx + 1) == Bytes48BeValPrefix{Here}(server_share + 1, idx) * 256 + \at((server_share + 1)[idx], Here); @/
      /@ assert \let idx = (integer)k1; Bytes48BeValPrefix{L_step_pk}(server_share + 1, idx + 1) == Bytes48BeValPrefix{L_step_pk}(server_share + 1, idx) * 256 + \at((server_share + 1)[idx], L_step_pk); @/
      /@ assert \let idx = (integer)k1; Bytes48BeValPrefix{Here}(server_share + 49, idx + 1) == Bytes48BeValPrefix{Here}(server_share + 49, idx) * 256 + \at((server_share + 49)[idx], Here); @/
      /@ assert \let idx = (integer)k1; Bytes48BeValPrefix{L_step_pk}(server_share + 49, idx + 1) == Bytes48BeValPrefix{L_step_pk}(server_share + 49, idx) * 256 + \at((server_share + 49)[idx], L_step_pk); @/
      k1++;
    }
  */
  return 0;
}

int secp384r1_mlkem1024_server_encaps(const uint8_t ec_sk[48],
                                      const uint8_t mlkem_m[32],
                                      const uint8_t client_share[1665],
                                      uint8_t server_share[1665],
                                      uint8_t shared_secret[80]) {
  uint8_t ss_ecdh[P384_ECDH_SS_BYTES];
  uint8_t ss_mlkem[MLKEM_SS_BYTES];

  if (secp384r1_mlkem1024_validate_client_share(client_share) != 0) {
    secure_zero(server_share, HYBRID_SERVER_SHARE_BYTES);
    secure_zero(shared_secret, HYBRID_SS_BYTES);
    return -1;
  }

  if (mlkem1024_check_ek(client_share + P384_UNCOMPRESSED_BYTES) != 0) {
    secure_zero(server_share, HYBRID_SERVER_SHARE_BYTES);
    secure_zero(shared_secret, HYBRID_SS_BYTES);
    return -1;
  }

  if (hybrid_server_kem_steps(ec_sk,
                              mlkem_m,
                              client_share,
                              server_share,
                              ss_ecdh,
                              ss_mlkem) != 0) {
    secure_zero(ss_ecdh, P384_ECDH_SS_BYTES);
    secure_zero(ss_mlkem, MLKEM_SS_BYTES);
    secure_zero(server_share, HYBRID_SERVER_SHARE_BYTES);
    secure_zero(shared_secret, HYBRID_SS_BYTES);
    return -1;
  }
L_srv_steps:
  /* RFC 10024 / SP 800-56Cr2 server combiner: shared_secret = ss_ecdh[48] || ss_mlkem[32] */
  hybrid_copy48(ss_ecdh, shared_secret);
L_srv_copied:
  hybrid_copy32(ss_mlkem, shared_secret + P384_ECDH_SS_BYTES);

  secure_zero(ss_ecdh, P384_ECDH_SS_BYTES);
  secure_zero(ss_mlkem, MLKEM_SS_BYTES);
  /*@ ghost
    int s3 = 0;
    /@
      loop invariant 0 <= s3 <= 48;
      loop invariant Bytes48BeValPrefix{Here}(shared_secret, s3) == Bytes48BeValPrefix{L_srv_copied}(shared_secret, s3);
      loop invariant Bytes48BeValPrefix{Here}(server_share + 1, s3) == Bytes48BeValPrefix{L_srv_steps}(server_share + 1, s3);
      loop invariant Bytes48BeValPrefix{Here}(server_share + 49, s3) == Bytes48BeValPrefix{L_srv_steps}(server_share + 49, s3);
      loop assigns s3;
      loop variant 48 - s3;
    @/
    while (s3 < 48) {
      /@ assert \let idx = (integer)s3; \at(shared_secret[idx], Here) == \at(shared_secret[idx], L_srv_copied); @/
      /@ assert \let idx = (integer)s3; \at((server_share + 1)[idx], Here) == \at((server_share + 1)[idx], L_srv_steps); @/
      /@ assert \let idx = (integer)s3; \at((server_share + 49)[idx], Here) == \at((server_share + 49)[idx], L_srv_steps); @/
      /@ assert \let idx = (integer)s3; Bytes48BeValPrefix{Here}(shared_secret, idx + 1) == Bytes48BeValPrefix{Here}(shared_secret, idx) * 256 + \at(shared_secret[idx], Here); @/
      /@ assert \let idx = (integer)s3; Bytes48BeValPrefix{L_srv_copied}(shared_secret, idx + 1) == Bytes48BeValPrefix{L_srv_copied}(shared_secret, idx) * 256 + \at(shared_secret[idx], L_srv_copied); @/
      /@ assert \let idx = (integer)s3; Bytes48BeValPrefix{Here}(server_share + 1, idx + 1) == Bytes48BeValPrefix{Here}(server_share + 1, idx) * 256 + \at((server_share + 1)[idx], Here); @/
      /@ assert \let idx = (integer)s3; Bytes48BeValPrefix{L_srv_steps}(server_share + 1, idx + 1) == Bytes48BeValPrefix{L_srv_steps}(server_share + 1, idx) * 256 + \at((server_share + 1)[idx], L_srv_steps); @/
      /@ assert \let idx = (integer)s3; Bytes48BeValPrefix{Here}(server_share + 49, idx + 1) == Bytes48BeValPrefix{Here}(server_share + 49, idx) * 256 + \at((server_share + 49)[idx], Here); @/
      /@ assert \let idx = (integer)s3; Bytes48BeValPrefix{L_srv_steps}(server_share + 49, idx + 1) == Bytes48BeValPrefix{L_srv_steps}(server_share + 49, idx) * 256 + \at((server_share + 49)[idx], L_srv_steps); @/
      s3++;
    }
  */
  return 0;
}

int secp384r1_mlkem1024_client_decaps(const uint8_t ec_sk[48],
                                      const uint8_t mlkem_dk[3168],
                                      const uint8_t server_share[1665],
                                      uint8_t shared_secret[80]) {
  uint8_t ss_ecdh[P384_ECDH_SS_BYTES] = { 0U };
  uint8_t ss_mlkem[MLKEM_SS_BYTES] = { 0U };

  if (mlkem1024_check_dk(mlkem_dk) != 0) {
    secure_zero(shared_secret, HYBRID_SS_BYTES);
    return -1;
  }

  if (p384_ecdh_shared_secret(ec_sk, server_share, ss_ecdh) != 0) {
    secure_zero(ss_ecdh, P384_ECDH_SS_BYTES);
    secure_zero(shared_secret, HYBRID_SS_BYTES);
    return -1;
  }
L_cli_ecdh:
  /*@ ghost
    int c0 = 0;
    /@
      loop invariant 0 <= c0 <= 48;
      loop invariant Bytes48BeValPrefix{L_cli_ecdh}(ec_sk, c0) == Bytes48BeValPrefix{Pre}(ec_sk, c0);
      loop invariant Bytes48BeValPrefix{L_cli_ecdh}(server_share + 1, c0) == Bytes48BeValPrefix{Pre}(server_share + 1, c0);
      loop invariant Bytes48BeValPrefix{L_cli_ecdh}(server_share + 49, c0) == Bytes48BeValPrefix{Pre}(server_share + 49, c0);
      loop assigns c0;
      loop variant 48 - c0;
    @/
    while (c0 < 48) {
      /@ assert \let idx = (integer)c0; \at(ec_sk[idx], L_cli_ecdh) == \at(ec_sk[idx], Pre); @/
      /@ assert \let idx = (integer)c0; \at((server_share + 1)[idx], L_cli_ecdh) == \at((server_share + 1)[idx], Pre); @/
      /@ assert \let idx = (integer)c0; \at((server_share + 49)[idx], L_cli_ecdh) == \at((server_share + 49)[idx], Pre); @/
      /@ assert \let idx = (integer)c0; Bytes48BeValPrefix{L_cli_ecdh}(ec_sk, idx + 1) == Bytes48BeValPrefix{L_cli_ecdh}(ec_sk, idx) * 256 + \at(ec_sk[idx], L_cli_ecdh); @/
      /@ assert \let idx = (integer)c0; Bytes48BeValPrefix{Pre}(ec_sk, idx + 1) == Bytes48BeValPrefix{Pre}(ec_sk, idx) * 256 + \at(ec_sk[idx], Pre); @/
      /@ assert \let idx = (integer)c0; Bytes48BeValPrefix{L_cli_ecdh}(server_share + 1, idx + 1) == Bytes48BeValPrefix{L_cli_ecdh}(server_share + 1, idx) * 256 + \at((server_share + 1)[idx], L_cli_ecdh); @/
      /@ assert \let idx = (integer)c0; Bytes48BeValPrefix{Pre}(server_share + 1, idx + 1) == Bytes48BeValPrefix{Pre}(server_share + 1, idx) * 256 + \at((server_share + 1)[idx], Pre); @/
      /@ assert \let idx = (integer)c0; Bytes48BeValPrefix{L_cli_ecdh}(server_share + 49, idx + 1) == Bytes48BeValPrefix{L_cli_ecdh}(server_share + 49, idx) * 256 + \at((server_share + 49)[idx], L_cli_ecdh); @/
      /@ assert \let idx = (integer)c0; Bytes48BeValPrefix{Pre}(server_share + 49, idx + 1) == Bytes48BeValPrefix{Pre}(server_share + 49, idx) * 256 + \at((server_share + 49)[idx], Pre); @/
      c0++;
    }
  */

  if (mlkem1024_decaps_internal(mlkem_dk,
                                server_share + P384_UNCOMPRESSED_BYTES,
                                ss_mlkem) != 0) {
    secure_zero(ss_ecdh, P384_ECDH_SS_BYTES);
    secure_zero(ss_mlkem, MLKEM_SS_BYTES);
    secure_zero(shared_secret, HYBRID_SS_BYTES);
    return -1;
  }

  /*@ ghost
    int c1 = 0;
    /@
      loop invariant 0 <= c1 <= 48;
      loop invariant Bytes48BeValPrefix{Here}(&ss_ecdh[0], c1) == Bytes48BeValPrefix{L_cli_ecdh}(&ss_ecdh[0], c1);
      loop assigns c1;
      loop variant 48 - c1;
    @/
    while (c1 < 48) {
      /@ assert \let idx = (integer)c1; \at(ss_ecdh[idx], Here) == \at(ss_ecdh[idx], L_cli_ecdh); @/
      /@ assert \let idx = (integer)c1; Bytes48BeValPrefix{Here}(&ss_ecdh[0], idx + 1) == Bytes48BeValPrefix{Here}(&ss_ecdh[0], idx) * 256 + \at(ss_ecdh[idx], Here); @/
      /@ assert \let idx = (integer)c1; Bytes48BeValPrefix{L_cli_ecdh}(&ss_ecdh[0], idx + 1) == Bytes48BeValPrefix{L_cli_ecdh}(&ss_ecdh[0], idx) * 256 + \at(ss_ecdh[idx], L_cli_ecdh); @/
      c1++;
    }
  */

  /* RFC 10024 / SP 800-56Cr2 combiner: shared_secret = ss_ecdh[48] || ss_mlkem[32] */
  hybrid_copy48(ss_ecdh, shared_secret);
  hybrid_copy32(ss_mlkem, shared_secret + P384_ECDH_SS_BYTES);
L_cli_copied:
  /*@ ghost
    int c2 = 0;
    /@
      loop invariant 0 <= c2 <= 48;
      loop invariant Bytes48BeValPrefix{L_cli_copied}(shared_secret, c2) == Bytes48BeValPrefix{L_cli_ecdh}(&ss_ecdh[0], c2);
      loop assigns c2;
      loop variant 48 - c2;
    @/
    while (c2 < 48) {
      /@ assert \let idx = (integer)c2; \at(shared_secret[idx], L_cli_copied) == \at(ss_ecdh[idx], L_cli_ecdh); @/
      /@ assert \let idx = (integer)c2; Bytes48BeValPrefix{L_cli_copied}(shared_secret, idx + 1) == Bytes48BeValPrefix{L_cli_copied}(shared_secret, idx) * 256 + \at(shared_secret[idx], L_cli_copied); @/
      /@ assert \let idx = (integer)c2; Bytes48BeValPrefix{L_cli_ecdh}(&ss_ecdh[0], idx + 1) == Bytes48BeValPrefix{L_cli_ecdh}(&ss_ecdh[0], idx) * 256 + \at(ss_ecdh[idx], L_cli_ecdh); @/
      c2++;
    }
  */

  secure_zero(ss_ecdh, P384_ECDH_SS_BYTES);
  secure_zero(ss_mlkem, MLKEM_SS_BYTES);
  /*@ ghost
    int c3 = 0;
    /@
      loop invariant 0 <= c3 <= 48;
      loop invariant Bytes48BeValPrefix{Here}(shared_secret, c3) == Bytes48BeValPrefix{L_cli_copied}(shared_secret, c3);
      loop assigns c3;
      loop variant 48 - c3;
    @/
    while (c3 < 48) {
      /@ assert \let idx = (integer)c3; \at(shared_secret[idx], Here) == \at(shared_secret[idx], L_cli_copied); @/
      /@ assert \let idx = (integer)c3; Bytes48BeValPrefix{Here}(shared_secret, idx + 1) == Bytes48BeValPrefix{Here}(shared_secret, idx) * 256 + \at(shared_secret[idx], Here); @/
      /@ assert \let idx = (integer)c3; Bytes48BeValPrefix{L_cli_copied}(shared_secret, idx + 1) == Bytes48BeValPrefix{L_cli_copied}(shared_secret, idx) * 256 + \at(shared_secret[idx], L_cli_copied); @/
      c3++;
    }
  */
  return 0;
}
