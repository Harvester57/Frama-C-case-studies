/*
 * mlkem1024_types.h -- Locked ISO C99 types and bounded constants for
 * Case Study #4: NIST FIPS 203 ML-KEM-1024 (CNSA 2.0 Key Encapsulation).
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero UB.
 * Reuses Case Study #3 verified SHA-3 / SHAKE streaming sponge contracts.
 */
#ifndef MLKEM1024_TYPES_H
#define MLKEM1024_TYPES_H

#include <stddef.h>
#include <stdint.h>

#include "sha3_keccak_spec.h"

/* FIPS 203 ML-KEM-1024 structural parameters */
#define MLKEM_N                256U
#define MLKEM_Q                3329
#define MLKEM_Q_U              3329U
#define MLKEM_K                4U
#define MLKEM_ETA1             2U
#define MLKEM_ETA2             2U
#define MLKEM_DU               11U
#define MLKEM_DV               5U
#define MLKEM_ZETA             17

/* Byte lengths for ML-KEM-1024 artifacts */
#define MLKEM_EK_BYTES         1568U
#define MLKEM_DK_PKE_BYTES     1536U
#define MLKEM_DK_BYTES         3168U
#define MLKEM_CT_BYTES         1568U
#define MLKEM_SS_BYTES         32U
#define MLKEM_SEED_BYTES       32U
#define MLKEM_POLY_BYTES       384U
#define MLKEM_POLY_U_BYTES     352U
#define MLKEM_POLY_V_BYTES     160U
#define MLKEM_PRF_ETA2_BYTES   128U

/* Bounded XOF rejection-sampling limit for WP/Eva termination */
#define MLKEM_XOF_MAX_BLOCKS   64U

/* Signed Montgomery (R = 2^16) and Barrett reduction constants */
#define MLKEM_QINV_U16         62209U
#define MLKEM_QINV_I16         (-3327)
#define MLKEM_BARRETT_V        20159
#define MLKEM_BARRETT_SHIFT    26
#define MLKEM_MONT_R_MOD_Q     2285
#define MLKEM_MONT_R2_MOD_Q    1353
#define MLKEM_F_INVNTT_STD     3303
#define MLKEM_F_INVNTT_MONT    512
#define MLKEM_F_INVNTT_R2      1441

/* Unified division-free uint64_t multiply-shift Compress_d(x) constants */
#define MLKEM_COMPRESS_HALF_Q  1664ULL
#define MLKEM_COMPRESS_MUL     2580335ULL
#define MLKEM_COMPRESS_SHIFT   33U

#endif /* MLKEM1024_TYPES_H */
