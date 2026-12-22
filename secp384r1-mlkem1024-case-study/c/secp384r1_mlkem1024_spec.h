/*
 * secp384r1_mlkem1024_spec.h -- Closed, zero-axiom ACSL specification and
 * verified C99 API for Layer 2: RFC 10024 SecP384r1MLKEM1024 Hybrid KEM
 * (IANA NamedGroup 0x11ED).
 *
 * Wire format & combiner:
 *   - client_share[1665] = p384_pk[97] || mlkem1024_ek[1568]
 *   - server_share[1665] = p384_pk[97] || mlkem1024_ct[1568]
 *   - shared_secret[80]  = ss_ecdh[48] || ss_mlkem[32] (SP 800-56Cr2 order)
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero pointer casts,
 * zero axioms, zero nested C comments inside ACSL.
 */
#ifndef SECP384R1_MLKEM1024_SPEC_H
#define SECP384R1_MLKEM1024_SPEC_H

#include "p384_ecdh_spec.h"
#include "mlkem1024_kem_spec.h"

/*@
  // FIPS 203 Section 7.2 strict modulus check over all 4 polynomials of ML-KEM-1024 ek
  predicate HybridMlkemEkValid{L}(uint8_t *ek) =
    \forall integer p; 0 <= p < MLKEM_K ==>
      (\forall integer k; 0 <= k < MLKEM_N ==>
        MlkemDecode12Raw{L}(ek + p * MLKEM_POLY_BYTES, k) < MLKEM_Q);

  // RFC 10024 SecP384r1MLKEM1024 client share validity (97B P-384 PK + 1568B ML-KEM ek)
  predicate HybridClientShareValid{L}(uint8_t *client_share) =
    UncompressedPointValid{L}(client_share) &&
    HybridMlkemEkValid{L}(client_share + P384_UNCOMPRESSED_BYTES);
*/

/*@
  requires \valid_read(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == (HybridClientShareValid(client_share) ? 0 : -1);
*/
int secp384r1_mlkem1024_validate_client_share(const uint8_t client_share[1665]);

/*@
  requires \valid_read(ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid_read(mlkem_d + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid_read(mlkem_z + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  requires \valid(mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  requires \separated(ec_sk + (0 .. P384_SCALAR_BYTES - 1),
                      client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1),
                      mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  requires \separated(mlkem_d + (0 .. MLKEM_SEED_BYTES - 1),
                      client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1),
                      mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  requires \separated(mlkem_z + (0 .. MLKEM_SEED_BYTES - 1),
                      client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1),
                      mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  terminates \true;
  exits \false;
  assigns client_share[0 .. HYBRID_CLIENT_SHARE_BYTES - 1],
          mlkem_dk[0 .. MLKEM_DK_BYTES - 1];
  ensures \result == 0 || \result == -1;
  ensures !Bytes48ValidScalar{Pre}(ec_sk) ==> \result == -1;
  ensures \result == 0 ==>
    Bytes48ValidScalar{Pre}(ec_sk) &&
    client_share[0] == P384_UNCOMPRESSED_TAG &&
    Bytes48BeVal(client_share + 1) == P384EcdhPubX(Bytes48BeVal{Pre}(ec_sk)) &&
    Bytes48BeVal(client_share + 49) == P384EcdhPubY(Bytes48BeVal{Pre}(ec_sk));
  ensures \result == -1 ==>
    (\forall integer i; 0 <= i < HYBRID_CLIENT_SHARE_BYTES ==> client_share[i] == 0) &&
    (\forall integer i; 0 <= i < MLKEM_DK_BYTES ==> mlkem_dk[i] == 0);
*/
int secp384r1_mlkem1024_client_keygen(const uint8_t ec_sk[48],
                                      const uint8_t mlkem_d[32],
                                      const uint8_t mlkem_z[32],
                                      uint8_t client_share[1665],
                                      uint8_t mlkem_dk[3168]);

/*@
  requires \valid_read(ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid_read(mlkem_m + (0 .. MLKEM_SEED_BYTES - 1));
  requires \valid_read(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1));
  requires \valid(server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1));
  requires \valid(shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(ec_sk + (0 .. P384_SCALAR_BYTES - 1),
                      server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(mlkem_m + (0 .. MLKEM_SEED_BYTES - 1),
                      server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(client_share + (0 .. HYBRID_CLIENT_SHARE_BYTES - 1),
                      server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  terminates \true;
  exits \false;
  assigns server_share[0 .. HYBRID_SERVER_SHARE_BYTES - 1],
          shared_secret[0 .. HYBRID_SS_BYTES - 1];
  ensures \result == 0 || \result == -1;
  ensures !Bytes48ValidScalar{Pre}(ec_sk) ==> \result == -1;
  ensures !HybridClientShareValid{Pre}(client_share) ==> \result == -1;
  ensures \result == 0 ==>
    Bytes48ValidScalar{Pre}(ec_sk) &&
    HybridClientShareValid{Pre}(client_share) &&
    server_share[0] == P384_UNCOMPRESSED_TAG &&
    Bytes48BeVal(server_share + 1) == P384EcdhPubX(Bytes48BeVal{Pre}(ec_sk)) &&
    Bytes48BeVal(server_share + 49) == P384EcdhPubY(Bytes48BeVal{Pre}(ec_sk)) &&
    Bytes48BeVal(shared_secret) ==
      P384EcdhSharedX(Bytes48BeVal{Pre}(ec_sk),
                      Bytes48BeVal{Pre}(client_share + 1),
                      Bytes48BeVal{Pre}(client_share + 49));
  ensures \result == -1 ==>
    (\forall integer i; 0 <= i < HYBRID_SERVER_SHARE_BYTES ==> server_share[i] == 0) &&
    (\forall integer i; 0 <= i < HYBRID_SS_BYTES ==> shared_secret[i] == 0);
*/
int secp384r1_mlkem1024_server_encaps(const uint8_t ec_sk[48],
                                      const uint8_t mlkem_m[32],
                                      const uint8_t client_share[1665],
                                      uint8_t server_share[1665],
                                      uint8_t shared_secret[80]);

/*@
  requires \valid_read(ec_sk + (0 .. P384_SCALAR_BYTES - 1));
  requires \valid_read(mlkem_dk + (0 .. MLKEM_DK_BYTES - 1));
  requires \valid_read(server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1));
  requires \valid(shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(ec_sk + (0 .. P384_SCALAR_BYTES - 1),
                      shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(mlkem_dk + (0 .. MLKEM_DK_BYTES - 1),
                      shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  requires \separated(server_share + (0 .. HYBRID_SERVER_SHARE_BYTES - 1),
                      shared_secret + (0 .. HYBRID_SS_BYTES - 1));
  terminates \true;
  exits \false;
  assigns shared_secret[0 .. HYBRID_SS_BYTES - 1];
  ensures \result == 0 || \result == -1;
  ensures !Bytes48ValidScalar{Pre}(ec_sk) ==> \result == -1;
  ensures !UncompressedPointValid{Pre}(server_share) ==> \result == -1;
  ensures \result == 0 ==>
    Bytes48ValidScalar{Pre}(ec_sk) &&
    UncompressedPointValid{Pre}(server_share) &&
    Bytes48BeVal(shared_secret) ==
      P384EcdhSharedX(Bytes48BeVal{Pre}(ec_sk),
                      Bytes48BeVal{Pre}(server_share + 1),
                      Bytes48BeVal{Pre}(server_share + 49));
  ensures \result == -1 ==>
    (\forall integer i; 0 <= i < HYBRID_SS_BYTES ==> shared_secret[i] == 0);
*/
int secp384r1_mlkem1024_client_decaps(const uint8_t ec_sk[48],
                                      const uint8_t mlkem_dk[3168],
                                      const uint8_t server_share[1665],
                                      uint8_t shared_secret[80]);

#endif /* SECP384R1_MLKEM1024_SPEC_H */
