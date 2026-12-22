/*
 * p384_ecdh_spec.h -- Closed, zero-axiom ACSL specification and verified C99
 * API for Layer 1: SEC 1 97-byte uncompressed P-384 codec and constant-time
 * NIST SP 800-56Ar3 P-384 ECDH.
 *
 * Composes read-only sibling headers:
 *   - p384-case-study/c/p384_curve_spec.h
 *   - sha3-kdf-case-study/c/hmac_hkdf_spec.h (for secure_zero)
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero axioms, zero nested C comments inside ACSL.
 */
#ifndef P384_ECDH_SPEC_H
#define P384_ECDH_SPEC_H

#include "secp384r1_mlkem1024_types.h"
#include "p384_curve_spec.h"
#include "hmac_hkdf_spec.h"

/*@
  // Recursive 48-byte big-endian unsigned integer value projection over byte slices
  logic integer Bytes48BeValPrefix{L}(uint8_t *buf, integer k) =
    (k <= 0) ? 0 : Bytes48BeValPrefix{L}(buf, k - 1) * 256 + (integer)buf[k - 1];

  logic integer Bytes48BeVal{L}(uint8_t *buf) =
    Bytes48BeValPrefix{L}(buf, 48);

  // Strict canonical field coordinate guard: 0 <= val(buf) < P384_MOD
  predicate Bytes48LtP{L}(uint8_t *buf) =
    0 <= Bytes48BeVal{L}(buf) < P384_MOD;

  // Strict SP 800-56A private scalar guard: 1 <= val(buf) < N384_MOD
  predicate Bytes48ValidScalar{L}(uint8_t *buf) =
    1 <= Bytes48BeVal{L}(buf) < N384_MOD;

  // SEC 1 Section 2.3.4 uncompressed P-384 public key validity:
  //   pk[0] == 0x04, strict canonical x < p, y < p, and on-curve y^2 == x^3 - 3x + b
  predicate UncompressedPointValid{L}(uint8_t *pk) =
    pk[0] == P384_UNCOMPRESSED_TAG &&
    Bytes48LtP{L}(pk + 1) &&
    Bytes48LtP{L}(pk + 49) &&
    EC_IsPointAffine(Bytes48BeVal{L}(pk + 1), Bytes48BeVal{L}(pk + 49));

  // Constant-time P-384 ECDH public key and shared secret functional projections
  logic integer P384EcdhPubZ(integer d) =
    EC_MultCT(d, P384_GX_VAL, P384_GY_VAL, 1, 2);

  logic integer P384EcdhPubX(integer d) =
    EC_Affinify_x(EC_MultCT(d, P384_GX_VAL, P384_GY_VAL, 1, 0),
                  EC_MultCT(d, P384_GX_VAL, P384_GY_VAL, 1, 1),
                  EC_MultCT(d, P384_GX_VAL, P384_GY_VAL, 1, 2));

  logic integer P384EcdhPubY(integer d) =
    EC_Affinify_y(EC_MultCT(d, P384_GX_VAL, P384_GY_VAL, 1, 0),
                  EC_MultCT(d, P384_GX_VAL, P384_GY_VAL, 1, 1),
                  EC_MultCT(d, P384_GX_VAL, P384_GY_VAL, 1, 2));

  logic integer P384EcdhSharedZ(integer d, integer px, integer py) =
    EC_MultCT(d, px, py, 1, 2);

  logic integer P384EcdhSharedX(integer d, integer px, integer py) =
    EC_Affinify_x(EC_MultCT(d, px, py, 1, 0),
                  EC_MultCT(d, px, py, 1, 1),
                  EC_MultCT(d, px, py, 1, 2));
*/

/*@
  requires \valid_read(b + (0 .. P384_COORD_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (Bytes48LtP(b) ? 1 : 0);
*/
uint32_t p384_bytes48_is_lt_p(const uint8_t b[48]);

/*@
  requires \valid_read(sk + (0 .. P384_SCALAR_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (Bytes48ValidScalar(sk) ? 1 : 0);
*/
uint32_t p384_bytes48_is_valid_sk(const uint8_t sk[48]);

/*@
  requires aff_valid(pt);
  requires \valid(out + (0 .. P384_UNCOMPRESSED_BYTES - 1));
  terminates \true;
  exits \false;
  assigns out[0 .. P384_UNCOMPRESSED_BYTES - 1];
  ensures \result == 0;
  ensures out[0] == P384_UNCOMPRESSED_TAG;
  ensures Bytes48BeVal(out + 1) == fe_val(pt.x);
  ensures Bytes48BeVal(out + 49) == fe_val(pt.y);
*/
int p384_uncompressed_encode(p384_affine_t pt, uint8_t out[97]);

/*@
  requires \valid_read(in + (0 .. P384_UNCOMPRESSED_BYTES - 1));
  requires \valid(out);
  requires \separated(in + (0 .. P384_UNCOMPRESSED_BYTES - 1), out);
  terminates \true;
  exits \false;
  assigns *out;
  ensures \result == (UncompressedPointValid{Pre}(in) ? 0 : -1);
  ensures aff_valid(*out);
  ensures \result == 0 ==>
    fe_val(out->x) == Bytes48BeVal{Pre}(in + 1) &&
    fe_val(out->y) == Bytes48BeVal{Pre}(in + 49) &&
    EC_IsPointAffine(fe_val(out->x), fe_val(out->y));
*/
int p384_uncompressed_decode(const uint8_t in[97], p384_affine_t *out);

/*@
  requires \valid_read(sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid(pk_out + (0 .. P384_UNCOMPRESSED_BYTES - 1));
  requires \separated(sk + (0 .. P384_SCALAR_BYTES - 1),
                      pk_out + (0 .. P384_UNCOMPRESSED_BYTES - 1));
  terminates \true;
  exits \false;
  assigns pk_out[0 .. P384_UNCOMPRESSED_BYTES - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 <==>
    (Bytes48ValidScalar{Pre}(sk) && P384EcdhPubZ(Bytes48BeVal{Pre}(sk)) != 0);
  ensures \result == 0 ==>
    pk_out[0] == P384_UNCOMPRESSED_TAG &&
    Bytes48BeVal(pk_out + 1) == P384EcdhPubX(Bytes48BeVal{Pre}(sk)) &&
    Bytes48BeVal(pk_out + 49) == P384EcdhPubY(Bytes48BeVal{Pre}(sk));
  ensures \result == -1 ==>
    (\forall integer i; 0 <= i < P384_UNCOMPRESSED_BYTES ==> pk_out[i] == 0);
*/
int p384_ecdh_keygen(const uint8_t sk[48], uint8_t pk_out[97]);

/*@
  requires \valid_read(sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid_read(peer_pk + (0 .. P384_UNCOMPRESSED_BYTES - 1));
  requires \valid(ss_out + (0 .. P384_ECDH_SS_BYTES - 1));
  requires \separated(sk + (0 .. P384_SCALAR_BYTES - 1),
                      ss_out + (0 .. P384_ECDH_SS_BYTES - 1));
  requires \separated(peer_pk + (0 .. P384_UNCOMPRESSED_BYTES - 1),
                      ss_out + (0 .. P384_ECDH_SS_BYTES - 1));
  terminates \true;
  exits \false;
  assigns ss_out[0 .. P384_ECDH_SS_BYTES - 1];
  ensures \result == 0 || \result == -1;
  ensures \result == 0 <==>
    (Bytes48ValidScalar{Pre}(sk) &&
     UncompressedPointValid{Pre}(peer_pk) &&
     P384EcdhSharedZ(Bytes48BeVal{Pre}(sk),
                     Bytes48BeVal{Pre}(peer_pk + 1),
                     Bytes48BeVal{Pre}(peer_pk + 49)) != 0);
  ensures \result == 0 ==>
    Bytes48BeVal(ss_out) ==
      P384EcdhSharedX(Bytes48BeVal{Pre}(sk),
                      Bytes48BeVal{Pre}(peer_pk + 1),
                      Bytes48BeVal{Pre}(peer_pk + 49));
  ensures \result == -1 ==>
    (\forall integer i; 0 <= i < P384_ECDH_SS_BYTES ==> ss_out[i] == 0);
*/
int p384_ecdh_shared_secret(const uint8_t sk[48],
                            const uint8_t peer_pk[97],
                            uint8_t ss_out[48]);

#endif /* P384_ECDH_SPEC_H */
