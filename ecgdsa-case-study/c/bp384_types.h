/* brainpoolP384r1 (RFC 5639 Section 3.6) / BSI TR-03111 v2.10 ECGDSA
 * core value-semantics C99 types and constants.
 * Pure ISO C99: 12 x uint32_t little-endian limbs, uint64_t products only
 * (zero __uint128_t, CompCert 3.18 safe across x86_64/aarch64/riscv64).
 */
#ifndef BP384_TYPES_H
#define BP384_TYPES_H

#include <stdint.h>

typedef struct {
  uint32_t w[12];
} bp384_fe_t;

typedef struct {
  uint32_t w[12];
} bp384_sc_t;

typedef struct {
  uint32_t w[13];
} bp384_u416_t;

typedef struct {
  bp384_fe_t x;
  bp384_fe_t y;
} bp384_affine_t;

typedef struct {
  uint32_t ok;
  bp384_affine_t pt;
} bp384_affine_opt_t;

typedef struct {
  bp384_fe_t x;
  bp384_fe_t y;
  bp384_fe_t z;
} bp384_point_t;

typedef struct {
  uint8_t b[48];
} bp384_bytes48_t;

typedef struct {
  uint8_t b[49];
} bp384_compressed_t;

typedef struct {
  uint8_t b[97];
} bp384_uncompressed_t;

typedef struct {
  uint8_t b[96];
} bp384_plain_sig_t;

typedef struct {
  bp384_sc_t r;
  bp384_sc_t s;
} bp384_sig_t;

typedef struct {
  uint32_t ok;
  bp384_sig_t sig;
} bp384_sig_opt_t;

/* Field prime p (RFC 5639 Section 3.6 brainpoolP384r1, p == 3 mod 4) */
#define BP384_P_INIT                                                           \
  {                                                                            \
    {                                                                          \
      0x3107ec53U, 0x87470013U, 0x901d1a71U, 0xacd3a729U,                      \
      0x7fb71123U, 0x12b1da19U, 0xed5456b4U, 0x152f7109U,                      \
      0x50e641dfU, 0x0f5d6f7eU, 0xa3386d28U, 0x8cb91e82U                       \
    }                                                                          \
  }

/* p - 2 (Fermat inversion exponent over F_p) */
#define BP384_PM2_INIT                                                         \
  {                                                                            \
    {                                                                          \
      0x3107ec51U, 0x87470013U, 0x901d1a71U, 0xacd3a729U,                      \
      0x7fb71123U, 0x12b1da19U, 0xed5456b4U, 0x152f7109U,                      \
      0x50e641dfU, 0x0f5d6f7eU, 0xa3386d28U, 0x8cb91e82U                       \
    }                                                                          \
  }

/* Curve prime order n (cofactor h = 1) */
#define BP384_N_INIT                                                           \
  {                                                                            \
    {                                                                          \
      0xe9046565U, 0x3b883202U, 0x6b7fc310U, 0xcf3ab6afU,                      \
      0xac0425a7U, 0x1f166e6cU, 0xed5456b3U, 0x152f7109U,                      \
      0x50e641dfU, 0x0f5d6f7eU, 0xa3386d28U, 0x8cb91e82U                       \
    }                                                                          \
  }

/* n - 2 (Fermat inversion exponent over F_n) */
#define BP384_NM2_INIT                                                         \
  {                                                                            \
    {                                                                          \
      0xe9046563U, 0x3b883202U, 0x6b7fc310U, 0xcf3ab6afU,                      \
      0xac0425a7U, 0x1f166e6cU, 0xed5456b3U, 0x152f7109U,                      \
      0x50e641dfU, 0x0f5d6f7eU, 0xa3386d28U, 0x8cb91e82U                       \
    }                                                                          \
  }

/* Curve parameter a (general a != -3) */
#define BP384_A_INIT                                                           \
  {                                                                            \
    {                                                                          \
      0x22ce2826U, 0x04a8c7ddU, 0x503ad4ebU, 0x8aa5814aU,                      \
      0xba91f90fU, 0x139165efU, 0x4fb22787U, 0xc2bea28eU,                      \
      0xce05afa0U, 0x3c72080aU, 0x3d8c150cU, 0x7bc382c6U                       \
    }                                                                          \
  }

/* Curve parameter b */
#define BP384_B_INIT                                                           \
  {                                                                            \
    {                                                                          \
      0xfa504c11U, 0x3ab78696U, 0x95dbc994U, 0x7cb43902U,                      \
      0x3eeb62d5U, 0x2e880ea5U, 0x07dcd2a6U, 0x2fb77de1U,                      \
      0x16f0447cU, 0x8b39b554U, 0x22ce2826U, 0x04a8c7ddU                       \
    }                                                                          \
  }

/* 3 * b mod p (Renes-Costello-Batina 2016 Algorithm 1 general-a complete addition) */
#define BP384_B3_INIT                                                          \
  {                                                                            \
    {                                                                          \
      0xeef0e433U, 0xb02693c4U, 0xc1935cbcU, 0x761cab07U,                      \
      0xbcc22880U, 0x8b982befU, 0x179677f2U, 0x8f2679a3U,                      \
      0x44d0cd74U, 0xa1ad1ffcU, 0x686a7873U, 0x0dfa5797U                       \
    }                                                                          \
  }

/* Base point G = (Gx, Gy, 1) */
#define BP384_GX_INIT                                                          \
  {                                                                            \
    {                                                                          \
      0x47d4af1eU, 0xef87b2e2U, 0x36d646aaU, 0xe826e034U,                      \
      0x0cbd10e8U, 0xdb7fcafeU, 0x7ef14fe3U, 0x8847a3e7U,                      \
      0xb7c13f6bU, 0xa2a63a81U, 0x68cf45ffU, 0x1d1c64f0U                       \
    }                                                                          \
  }

#define BP384_GY_INIT                                                          \
  {                                                                            \
    {                                                                          \
      0x263c5315U, 0x42820341U, 0x77918111U, 0x0e464621U,                      \
      0xf9912928U, 0xe19c054fU, 0xfeec5864U, 0x62b70b29U,                      \
      0x95cfd552U, 0x5cb1eb8eU, 0x20f9c2a4U, 0x8abe1d75U                       \
    }                                                                          \
  }

/* (p + 1) / 4 (382-bit modular square root exponent over F_p) */
#define BP384_SQRT_EXP_INIT                                                    \
  {                                                                            \
    {                                                                          \
      0xcc41fb15U, 0x61d1c004U, 0x6407469cU, 0xeb34e9caU,                      \
      0x5fedc448U, 0x04ac7686U, 0x7b5515adU, 0xc54bdc42U,                      \
      0x94399077U, 0x03d75bdfU, 0xa8ce1b4aU, 0x232e47a0U                       \
    }                                                                          \
  }

/* Uniform CIOS Montgomery parameters for R = 2^384 over F_p and F_n */
/* -p^(-1) mod 2^32 */
#define BP384_P_M0INV 0xea9ec825U

/* R mod p = 2^384 mod p */
#define BP384_P_R_MOD_INIT                                                     \
  {                                                                            \
    {                                                                          \
      0xcef813adU, 0x78b8ffecU, 0x6fe2e58eU, 0x532c58d6U,                      \
      0x8048eedcU, 0xed4e25e6U, 0x12aba94bU, 0xead08ef6U,                      \
      0xaf19be20U, 0xf0a29081U, 0x5cc792d7U, 0x7346e17dU                       \
    }                                                                          \
  }

/* R^2 mod p = 2^768 mod p */
#define BP384_P_R2_MOD_INIT                                                    \
  {                                                                            \
    {                                                                          \
      0x40b64bdeU, 0x087cefffU, 0x3d7fd965U, 0x53528334U,                      \
      0xc9940899U, 0x8e28f99cU, 0x9918d5afU, 0x62140191U,                      \
      0xa57e052cU, 0xd5c6ef3bU, 0x178df842U, 0x36bf6883U                       \
    }                                                                          \
  }

/* -n^(-1) mod 2^32 */
#define BP384_N_M0INV 0x5cb5bb93U

/* R mod n = 2^384 mod n */
#define BP384_N_R_MOD_INIT                                                     \
  {                                                                            \
    {                                                                          \
      0x16fb9a9bU, 0xc477cdfdU, 0x94803cefU, 0x30c54950U,                      \
      0x53fbda58U, 0xe0e99193U, 0x12aba94cU, 0xead08ef6U,                      \
      0xaf19be20U, 0xf0a29081U, 0x5cc792d7U, 0x7346e17dU                       \
    }                                                                          \
  }

/* R^2 mod n = 2^768 mod n */
#define BP384_N_R2_MOD_INIT                                                    \
  {                                                                            \
    {                                                                          \
      0xde771c8eU, 0xac4ed3a2U, 0x2f2b6b6eU, 0x37264e20U,                      \
      0x9802688aU, 0x2a927e3bU, 0x52d748ffU, 0x574a74cbU,                      \
      0x65165fdbU, 0x8f886dc9U, 0x614e97c2U, 0x0ce8941aU                       \
    }                                                                          \
  }

#endif
