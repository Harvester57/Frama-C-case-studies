/*
 * ccsds_rs255_spec.h -- Closed ACSL mathematical specification and public API
 * for Layer 2: CCSDS 131.0-B-5 Reed-Solomon RS(255,223) conventional &
 * Berlekamp dual-basis codec, shortened virtual fill Q, and interleaving I=1..5.
 *
 * Pure ISO C99, zero uninterpreted logic symbols, fully closed definitions.
 */
#ifndef CCSDS_RS255_SPEC_H
#define CCSDS_RS255_SPEC_H

#include "ccsds_gf256_spec.h"

/*@
  // Recursive GF(2^8) power for polynomial evaluation invariants
  logic integer CCSDS_GfPowRec(integer base, integer n) =
    (n <= 0) ? 1 : CCSDS_GfMul(CCSDS_GfPowRec(base, n - 1), base);

  // Single systematic RS(255,223) LFSR step for parity byte j (0 <= j < 32)
  logic integer CCSDS_RsLfsrStepByte(integer sym, integer p0, integer pnext, integer j) =
    \let fb = (sym ^ p0);
    (j == CCSDS_RS_PARITY - 1)
      ? CCSDS_GfMul(fb, CcsdsRsGenCoeff(0))
      : ((0 <= j < CCSDS_RS_PARITY - 1)
          ? (pnext ^ CCSDS_GfMul(fb, CcsdsRsGenCoeff(CCSDS_RS_PARITY - 1 - j)))
          : 0);

  // Closed recursive systematic LFSR parity byte j (0 <= j < 32) after n conventional symbols
  logic integer CCSDS_RsLfsrByte{L}(uint8_t *msg, integer n, integer j) =
    (n <= 0)
      ? 0
      : CCSDS_RsLfsrStepByte(
          msg[n - 1],
          CCSDS_RsLfsrByte{L}(msg, n - 1, 0),
          (j < CCSDS_RS_PARITY - 1 ? CCSDS_RsLfsrByte{L}(msg, n - 1, j + 1) : 0),
          j);

  // Closed recursive systematic LFSR parity byte j (in conv basis) after n dual-basis symbols
  logic integer CCSDS_RsLfsrDualByte{L}(uint8_t *msg, integer n, integer j) =
    (n <= 0)
      ? 0
      : CCSDS_RsLfsrStepByte(
          CCSDS_DualToConv(msg[n - 1]),
          CCSDS_RsLfsrDualByte{L}(msg, n - 1, 0),
          (j < CCSDS_RS_PARITY - 1 ? CCSDS_RsLfsrDualByte{L}(msg, n - 1, j + 1) : 0),
          j);

  // Strided LFSR parity byte for CCSDS 131.0-B-5 Figure 4-1/4-2 encoder f of depth I
  logic integer CCSDS_RsLfsrStridedByte{L}(uint8_t *frames, integer depth, integer f,
                                           integer dual_basis, integer n, integer j) =
    (n <= 0)
      ? 0
      : CCSDS_RsLfsrStepByte(
          (dual_basis != 0
            ? CCSDS_DualToConv(frames[(n - 1) * depth + f])
            : frames[(n - 1) * depth + f]),
          CCSDS_RsLfsrStridedByte{L}(frames, depth, f, dual_basis, n - 1, 0),
          (j < CCSDS_RS_PARITY - 1
            ? CCSDS_RsLfsrStridedByte{L}(frames, depth, f, dual_basis, n - 1, j + 1)
            : 0),
          j);

  // Exact CCSDS 131.0-B-5 Figure 4-1/4-2 interleaved codeblock symbol at index k (0 <= k < 255*depth)
  logic integer CCSDS_RsInterleaveByte{L}(uint8_t *frames, integer depth, integer dual_basis, integer k) =
    (k < depth * CCSDS_RS_K)
      ? frames[k]
      : (\let p = (k / depth) - CCSDS_RS_K;
         \let f = k % depth;
         \let raw_p = CCSDS_RsLfsrStridedByte{L}(frames, depth, f, dual_basis, CCSDS_RS_K, p);
         (dual_basis != 0 ? CCSDS_ConvToDual(raw_p) : raw_p));

  // Consecutive RS evaluation roots: beta^{112 + i}
  logic integer CCSDS_RsRoot(integer i) =
    (i <= 0)
      ? CCSDS_GfPow(CCSDS_RS_BETA, CCSDS_RS_FCR)
      : CCSDS_GfMul(CCSDS_RsRoot(i - 1), CCSDS_RS_BETA);

  // MSB-first Horner evaluation of cw[0 .. n - 1] at x (conventional basis)
  logic integer CCSDS_PolyEvalMsb{L}(uint8_t *cw, integer n, integer x) =
    (n <= 0)
      ? 0
      : (CCSDS_GfMul(CCSDS_PolyEvalMsb{L}(cw, n - 1, x), x) ^ cw[n - 1]);

  // MSB-first Horner evaluation of dual-basis cw[0 .. n - 1] mapped to conventional basis
  logic integer CCSDS_PolyEvalMsbDual{L}(uint8_t *cw, integer n, integer x) =
    (n <= 0)
      ? 0
      : (CCSDS_GfMul(CCSDS_PolyEvalMsbDual{L}(cw, n - 1, x), x) ^ CCSDS_DualToConv(cw[n - 1]));

  // Basis-parameterized MSB-first Horner evaluation for shortened codewords
  logic integer CCSDS_PolyEvalMsbBasis{L}(uint8_t *cw, integer n, integer x, integer dual_basis) =
    (n <= 0)
      ? 0
      : (CCSDS_GfMul(CCSDS_PolyEvalMsbBasis{L}(cw, n - 1, x, dual_basis), x) ^
         (dual_basis != 0 ? CCSDS_DualToConv(cw[n - 1]) : cw[n - 1]));

  // i-th syndrome S_i = cw(beta^{112 + i})
  logic integer CCSDS_RsSyndrome{L}(uint8_t *cw, integer i) =
    CCSDS_PolyEvalMsb{L}(cw, CCSDS_RS_N, CCSDS_RsRoot(i));

  logic integer CCSDS_RsSyndromeDual{L}(uint8_t *cw, integer i) =
    CCSDS_PolyEvalMsbDual{L}(cw, CCSDS_RS_N, CCSDS_RsRoot(i));

  logic integer CCSDS_RsSyndromeShort{L}(uint8_t *cw, integer pad, integer dual_basis, integer i) =
    CCSDS_PolyEvalMsbBasis{L}(cw, CCSDS_RS_N - pad, CCSDS_RsRoot(i), dual_basis);

  // LSB-first polynomial evaluation: sum_{j=0}^{count-1} poly[j] * x^j
  logic integer CCSDS_PolyEvalLsbTerms{L}(uint8_t *poly, integer count, integer x) =
    (count <= 0)
      ? 0
      : (CCSDS_PolyEvalLsbTerms{L}(poly, count - 1, x) ^
         CCSDS_GfMul(poly[count - 1], CCSDS_GfPowRec(x, count - 1)));

  logic integer CCSDS_PolyEvalLsb{L}(uint8_t *poly, integer deg, integer x) =
    CCSDS_PolyEvalLsbTerms{L}(poly, deg + 1, x);

  // Formal derivative lambda'(x_inv) in char 2: sum_{t=0}^{nterms-1} lambda[2*t + 1] * (x_inv^2)^t
  logic integer CCSDS_PolyEvalOddDerivTerms{L}(uint8_t *lambda, integer nterms, integer x_sq) =
    (nterms <= 0)
      ? 0
      : (CCSDS_PolyEvalOddDerivTerms{L}(lambda, nterms - 1, x_sq) ^
         CCSDS_GfMul(lambda[2 * (nterms - 1) + 1], CCSDS_GfPowRec(x_sq, nterms - 1)));

  logic integer CCSDS_ForneyDen{L}(uint8_t *lambda, integer deg, integer x_inv) =
    CCSDS_PolyEvalOddDerivTerms{L}(lambda, (deg + 1) / 2, CCSDS_GfMul(x_inv, x_inv));

  // Forney magnitude with CCSDS FCR=112 scaling factor (X_k^-1)^(FCR - 1) = (X_k^-1)^111
  logic integer CCSDS_ForneyEval(integer num1, integer x_inv, integer den) =
    CCSDS_GfMul(CCSDS_GfMul(num1, CCSDS_GfPow(x_inv, CCSDS_RS_FCR - 1)), CCSDS_GfInv(den));
*/

/*@ requires \valid_read(msg + (0 .. CCSDS_RS_K - 1));
    requires \valid(parity + (0 .. CCSDS_RS_PARITY - 1));
    requires \separated(msg + (0 .. CCSDS_RS_K - 1), parity + (0 .. CCSDS_RS_PARITY - 1));
    terminates \true;
    exits \false;
    assigns parity[0 .. CCSDS_RS_PARITY - 1];
    ensures \forall integer j; 0 <= j < CCSDS_RS_PARITY ==>
      parity[j] == CCSDS_RsLfsrByte(msg, CCSDS_RS_K, j);
*/
void ccsds_rs_encode_conv(const uint8_t msg[CCSDS_RS_K], uint8_t parity[CCSDS_RS_PARITY]);

/*@ requires \valid_read(msg + (0 .. CCSDS_RS_K - 1));
    requires \valid(parity + (0 .. CCSDS_RS_PARITY - 1));
    requires \separated(msg + (0 .. CCSDS_RS_K - 1), parity + (0 .. CCSDS_RS_PARITY - 1));
    terminates \true;
    exits \false;
    assigns parity[0 .. CCSDS_RS_PARITY - 1];
    ensures \forall integer j; 0 <= j < CCSDS_RS_PARITY ==>
      parity[j] == CCSDS_ConvToDual(CCSDS_RsLfsrDualByte(msg, CCSDS_RS_K, j));
*/
void ccsds_rs_encode_dual(const uint8_t msg[CCSDS_RS_K], uint8_t parity[CCSDS_RS_PARITY]);

/*@ requires \valid_read(cw + (0 .. CCSDS_RS_N - 1));
    requires \valid(syn + (0 .. CCSDS_RS_PARITY - 1));
    requires \separated(cw + (0 .. CCSDS_RS_N - 1), syn + (0 .. CCSDS_RS_PARITY - 1));
    terminates \true;
    exits \false;
    assigns syn[0 .. CCSDS_RS_PARITY - 1];
    ensures \forall integer i; 0 <= i < CCSDS_RS_PARITY ==>
      syn[i] == CCSDS_RsSyndrome(cw, i);
*/
void ccsds_rs_syndromes_conv(const uint8_t cw[CCSDS_RS_N], uint8_t syn[CCSDS_RS_PARITY]);

/*@ requires \valid_read(syn + (0 .. CCSDS_RS_PARITY - 1));
    requires \valid(lambda + (0 .. CCSDS_RS_T));
    requires \valid(omega + (0 .. CCSDS_RS_T - 1));
    requires \separated(syn + (0 .. CCSDS_RS_PARITY - 1), lambda + (0 .. CCSDS_RS_T));
    requires \separated(syn + (0 .. CCSDS_RS_PARITY - 1), omega + (0 .. CCSDS_RS_T - 1));
    requires \separated(lambda + (0 .. CCSDS_RS_T), omega + (0 .. CCSDS_RS_T - 1));
    terminates \true;
    exits \false;
    assigns lambda[0 .. CCSDS_RS_T], omega[0 .. CCSDS_RS_T - 1];
    ensures \result == -1 || (0 <= \result <= CCSDS_RS_T);
    ensures \result >= 0 ==> lambda[0] == 1;
    ensures \result > 0 ==> lambda[\result] != 0;
    ensures \result >= 0 ==> (\forall integer k; \result < k <= CCSDS_RS_T ==> lambda[k] == 0);
    ensures \result >= 0 ==> (\forall integer k; \result <= k < CCSDS_RS_T ==> omega[k] == 0);
*/
int32_t ccsds_rs_berlekamp_massey(const uint8_t syn[CCSDS_RS_PARITY],
                                  uint8_t lambda[CCSDS_RS_T + 1U],
                                  uint8_t omega[CCSDS_RS_T]);

/*@ requires 1 <= deg <= CCSDS_RS_T;
    requires \valid_read(lambda + (0 .. CCSDS_RS_T));
    requires \valid(err_pos + (0 .. CCSDS_RS_T - 1));
    requires \valid(inv_roots + (0 .. CCSDS_RS_T - 1));
    requires \separated(lambda + (0 .. CCSDS_RS_T), err_pos + (0 .. CCSDS_RS_T - 1));
    requires \separated(lambda + (0 .. CCSDS_RS_T), inv_roots + (0 .. CCSDS_RS_T - 1));
    requires \separated(err_pos + (0 .. CCSDS_RS_T - 1), inv_roots + (0 .. CCSDS_RS_T - 1));
    terminates \true;
    exits \false;
    assigns err_pos[0 .. CCSDS_RS_T - 1], inv_roots[0 .. CCSDS_RS_T - 1];
    ensures \result == -1 || \result == deg;
    ensures \result == deg ==> (\forall integer k; 0 <= k < deg ==> err_pos[k] < CCSDS_RS_N);
    ensures \result == deg ==> (\forall integer k; 0 <= k < deg - 1 ==> err_pos[k] < err_pos[k + 1]);
    ensures \result == deg ==> (\forall integer k; 0 <= k < deg ==>
      inv_roots[k] == CCSDS_GfPow(CCSDS_RS_BETA, err_pos[k] + 1));
    ensures \result == deg ==> (\forall integer k; 0 <= k < deg ==>
      CCSDS_PolyEvalLsb(lambda, deg, inv_roots[k]) == 0);
*/
int32_t ccsds_rs_chien_search(const uint8_t lambda[CCSDS_RS_T + 1U], uint8_t deg,
                              uint8_t err_pos[CCSDS_RS_T],
                              uint8_t inv_roots[CCSDS_RS_T]);

/*@ requires 1 <= deg <= CCSDS_RS_T;
    requires \valid_read(lambda + (0 .. CCSDS_RS_T));
    requires \valid_read(omega + (0 .. CCSDS_RS_T - 1));
    requires \valid_read(inv_roots + (0 .. CCSDS_RS_T - 1));
    requires \valid(err_mag + (0 .. CCSDS_RS_T - 1));
    requires \separated(lambda + (0 .. CCSDS_RS_T), err_mag + (0 .. CCSDS_RS_T - 1));
    requires \separated(omega + (0 .. CCSDS_RS_T - 1), err_mag + (0 .. CCSDS_RS_T - 1));
    requires \separated(inv_roots + (0 .. CCSDS_RS_T - 1), err_mag + (0 .. CCSDS_RS_T - 1));
    terminates \true;
    exits \false;
    assigns err_mag[0 .. CCSDS_RS_T - 1];
    ensures \result == 0 || \result == -1;
    ensures (\exists integer k; 0 <= k < deg && CCSDS_ForneyDen(lambda, deg, inv_roots[k]) == 0)
      <==> \result == -1;
    ensures \result == 0 ==> (\forall integer k; 0 <= k < deg ==>
      err_mag[k] == CCSDS_ForneyEval(CCSDS_PolyEvalLsbTerms(omega, deg, inv_roots[k]),
                                     inv_roots[k],
                                     CCSDS_ForneyDen(lambda, deg, inv_roots[k])));
    ensures \result == 0 ==> (\forall integer k; deg <= k < CCSDS_RS_T ==> err_mag[k] == 0);
*/
int32_t ccsds_rs_forney(const uint8_t lambda[CCSDS_RS_T + 1U], uint8_t deg,
                        const uint8_t omega[CCSDS_RS_T],
                        const uint8_t inv_roots[CCSDS_RS_T],
                        uint8_t err_mag[CCSDS_RS_T]);

/*@ requires \valid(cw + (0 .. CCSDS_RS_N - 1));
    terminates \true;
    exits \false;
    assigns cw[0 .. CCSDS_RS_N - 1];
    ensures \result == -1 || (0 <= \result <= CCSDS_RS_T);
    ensures \result == -1 ==> (\forall integer k; 0 <= k < CCSDS_RS_N ==> cw[k] == \old(cw[k]));
    ensures \result >= 0 ==> (\forall integer i; 0 <= i < CCSDS_RS_PARITY ==> CCSDS_RsSyndrome(cw, i) == 0);
*/
int32_t ccsds_rs_decode_conv(uint8_t cw[CCSDS_RS_N]);

/*@ requires \valid(cw + (0 .. CCSDS_RS_N - 1));
    terminates \true;
    exits \false;
    assigns cw[0 .. CCSDS_RS_N - 1];
    ensures \result == -1 || (0 <= \result <= CCSDS_RS_T);
    ensures \result == -1 ==> (\forall integer k; 0 <= k < CCSDS_RS_N ==> cw[k] == \old(cw[k]));
    ensures \result >= 0 ==> (\forall integer i; 0 <= i < CCSDS_RS_PARITY ==> CCSDS_RsSyndromeDual(cw, i) == 0);
*/
int32_t ccsds_rs_decode_dual(uint8_t cw[CCSDS_RS_N]);

/*@ requires pad <= CCSDS_RS_MAX_PAD ==> \valid_read(msg + (0 .. CCSDS_RS_K - pad - 1));
    requires \valid(parity + (0 .. CCSDS_RS_PARITY - 1));
    requires pad <= CCSDS_RS_MAX_PAD ==>
      \separated(msg + (0 .. CCSDS_RS_K - pad - 1), parity + (0 .. CCSDS_RS_PARITY - 1));
    terminates \true;
    exits \false;
    assigns parity[0 .. CCSDS_RS_PARITY - 1];
    ensures pad > CCSDS_RS_MAX_PAD ==> \result == -1;
    ensures pad <= CCSDS_RS_MAX_PAD ==> \result == 0;
*/
int32_t ccsds_rs_encode_shortened(const uint8_t *msg, uint8_t pad, uint8_t dual_basis,
                                  uint8_t parity[CCSDS_RS_PARITY]);

/*@ requires pad <= CCSDS_RS_MAX_PAD ==> \valid(cw + (0 .. CCSDS_RS_N - pad - 1));
    terminates \true;
    exits \false;
    assigns cw[0 .. (pad <= CCSDS_RS_MAX_PAD ? (CCSDS_RS_N - pad - 1) : -1)];
    ensures pad > CCSDS_RS_MAX_PAD ==> \result == -1;
    ensures \result == -1 || (0 <= \result <= CCSDS_RS_T);
    ensures (\result == -1 && pad <= CCSDS_RS_MAX_PAD) ==>
      (\forall integer k; 0 <= k < CCSDS_RS_N - pad ==> cw[k] == \old(cw[k]));
    ensures (\result >= 0 && pad <= CCSDS_RS_MAX_PAD) ==>
      (\forall integer i; 0 <= i < CCSDS_RS_PARITY ==> CCSDS_RsSyndromeShort(cw, pad, dual_basis, i) == 0);
*/
int32_t ccsds_rs_decode_shortened(uint8_t *cw, uint8_t pad, uint8_t dual_basis);

/*@ requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
      \valid_read(frames + (0 .. (integer)interleave * CCSDS_RS_K - 1));
    requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
      \valid(codeblock + (0 .. (integer)interleave * CCSDS_RS_N - 1));
    requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
      \separated(frames + (0 .. (integer)interleave * CCSDS_RS_K - 1),
                 codeblock + (0 .. (integer)interleave * CCSDS_RS_N - 1));
    terminates \true;
    exits \false;
    assigns codeblock[0 .. ((1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ? ((integer)interleave * CCSDS_RS_N - 1) : -1)];
    ensures (interleave == 0 || interleave > CCSDS_RS_MAX_INTERLEAVE) ==> \result == -1;
    ensures (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==> \result == 0;
    ensures \result == 0 ==>
      (\forall integer k; 0 <= k < (integer)interleave * CCSDS_RS_K ==> codeblock[k] == frames[k]);
    ensures \result == 0 ==>
      (\forall integer k; 0 <= k < (integer)interleave * CCSDS_RS_N ==>
        codeblock[k] == CCSDS_RsInterleaveByte(frames, interleave, dual_basis, k));
*/
int32_t ccsds_rs_interleave_encode(const uint8_t *frames, uint8_t interleave, uint8_t dual_basis,
                                   uint8_t *codeblock);

/*@ requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
      \valid_read(codeblock + (0 .. (integer)interleave * CCSDS_RS_N - 1));
    requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
      \valid(frames + (0 .. (integer)interleave * CCSDS_RS_K - 1));
    requires (1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
      \separated(codeblock + (0 .. (integer)interleave * CCSDS_RS_N - 1),
                 frames + (0 .. (integer)interleave * CCSDS_RS_K - 1));
    terminates \true;
    exits \false;
    assigns frames[0 .. ((1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ? ((integer)interleave * CCSDS_RS_K - 1) : -1)];
    ensures (interleave == 0 || interleave > CCSDS_RS_MAX_INTERLEAVE) ==> \result == -1;
    ensures \result == -1 || (0 <= \result <= (integer)interleave * CCSDS_RS_T);
    ensures (\result == -1 && 1 <= interleave <= CCSDS_RS_MAX_INTERLEAVE) ==>
      (\forall integer k; 0 <= k < (integer)interleave * CCSDS_RS_K ==> frames[k] == \old(frames[k]));
*/
int32_t ccsds_rs_interleave_decode(const uint8_t *codeblock, uint8_t interleave, uint8_t dual_basis,
                                   uint8_t *frames);

#endif /* CCSDS_RS255_SPEC_H */
