/*
 * mldsa87_types.h -- Locked ISO C99 types and bounded constants for
 * Case Study #9: NIST FIPS 204 ML-DSA-87 (CNSA 2.0 Digital Signature).
 *
 * Pure ISO C99: zero __uint128_t, zero dynamic allocation, zero UB.
 * Reuses Case Study #3 verified SHA-3 / SHAKE streaming sponge contracts.
 * All public APIs remain array/pointer-based (no struct-by-value passing)
 * for CompCert 3.18 / fc-certc compatibility.
 */
#ifndef MLDSA87_TYPES_H
#define MLDSA87_TYPES_H

#include <stddef.h>
#include <stdint.h>

#include "sha3_keccak_spec.h"

/* FIPS 204 ML-DSA-87 structural parameters (Table 1 & Table 2) */
#define MLDSA_Q                   8380417
#define MLDSA_Q_U                 8380417U
#define MLDSA_N                   256U
#define MLDSA_K                   8U
#define MLDSA_L                   7U
#define MLDSA_D                   13U
#define MLDSA_TAU                 60U
#define MLDSA_GAMMA1              524288
#define MLDSA_GAMMA1_U            524288U
#define MLDSA_GAMMA2              261888
#define MLDSA_GAMMA2_U            261888U
#define MLDSA_ETA                 2U
#define MLDSA_BETA                120
#define MLDSA_BETA_U              120U
#define MLDSA_OMEGA               75U
#define MLDSA_ZETA                1753

/* Byte lengths for ML-DSA-87 artifacts (FIPS 204 Table 2) */
#define MLDSA_PK_BYTES            2592U
#define MLDSA_SK_BYTES            4896U
#define MLDSA_SIG_BYTES           4627U
#define MLDSA_SEED_BYTES          32U
#define MLDSA_CRH_BYTES           64U
#define MLDSA_TR_BYTES            64U
#define MLDSA_RNDBYTES            32U
#define MLDSA_CTILDE_BYTES        64U
#define MLDSA_POLYT1_PACKEDBYTES  320U
#define MLDSA_POLYT0_PACKEDBYTES  416U
#define MLDSA_POLYETA_PACKEDBYTES 96U
#define MLDSA_POLYW1_PACKEDBYTES  128U
#define MLDSA_POLYZ_PACKEDBYTES   640U
#define MLDSA_HINT_BYTES          83U
#define MLDSA_W1_PACKEDBYTES      1024U
#define MLDSA_MAX_CTX_LEN         255U
#define MLDSA_MAX_MSG_LEN         65536U /* Matches SHA3_MAX_MSG_LEN in sha3_kdf_types.h */

/* Bounded signing and XOF rejection-sampling limits for WP/Eva termination */
#define MLDSA_SIGN_MAX_ATTEMPTS   1024U
#define MLDSA_XOF_MAX_BLOCKS      128U

/* Signed Montgomery (R = 2^32) and modular reduction constants */
#define MLDSA_QINV_U32            58728449U   /* q^-1 mod 2^32: (8380417 * 58728449) % 2^32 == 1 */
#define MLDSA_QINV_I32            58728449    /* Signed int32_t representation of q^-1 mod 2^32 */
#define MLDSA_MONT_R_MOD_Q        4193792     /* 2^32 mod q */
#define MLDSA_MONT_R_CENTERED     (-4186625)  /* (2^32 mod q) - q in [-(q-1)/2, (q-1)/2] */
#define MLDSA_MONT_R2_MOD_Q       2365951     /* 2^64 mod q (positive and centered in [-(q-1)/2, (q-1)/2]) */
#define MLDSA_F_INVNTT_STD        8347681     /* 256^-1 mod q */
#define MLDSA_F_INVNTT_MONT       16382       /* 256^-1 * 2^32 mod q (centered; standard-domain InvNTT) */
#define MLDSA_F_INVNTT_R2         41978       /* 256^-1 * 2^64 mod q (centered; Montgomery-domain InvNTT) */

/* Division-free constant-time Decompose, Reduce32, and Power2Round constants */
#define MLDSA_DECOMPOSE_ALPHA     523776      /* 2 * MLDSA_GAMMA2 */
#define MLDSA_DECOMPOSE_M         16          /* (MLDSA_Q - 1) / (2 * MLDSA_GAMMA2) */
#define MLDSA_DECOMPOSE_MUL       1025        /* Constant-time Decompose multiplier for GAMMA2 = (q-1)/32 */
#define MLDSA_REDUCE32_BIAS       4194304     /* 1 << 22 */
#define MLDSA_POWER2ROUND_HALF    4096        /* 1 << (MLDSA_D - 1) */

#endif /* MLDSA87_TYPES_H */
