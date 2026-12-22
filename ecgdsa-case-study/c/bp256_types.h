/* brainpoolP256r1 (RFC 5639 Section 3.4) / BSI TR-03111 v2.10 ECGDSA
 * core value-semantics C99 types and constants.
 * Pure ISO C99: 8 x uint32_t little-endian limbs, uint64_t products only
 * (zero __uint128_t, CompCert 3.18 safe across x86_64/aarch64/riscv64).
 */
#ifndef BP256_TYPES_H
#define BP256_TYPES_H

#include <stdint.h>

typedef struct {
  uint32_t w[8];
} bp256_fe_t;

typedef struct {
  uint32_t w[8];
} bp256_sc_t;

typedef struct {
  uint32_t w[9];
} bp256_u288_t;

typedef struct {
  bp256_fe_t x;
  bp256_fe_t y;
} bp256_affine_t;

typedef struct {
  uint32_t ok;
  bp256_affine_t pt;
} bp256_affine_opt_t;

typedef struct {
  bp256_fe_t x;
  bp256_fe_t y;
  bp256_fe_t z;
} bp256_point_t;

typedef struct {
  uint8_t b[32];
} bp256_bytes32_t;

typedef struct {
  uint8_t b[33];
} bp256_compressed_t;

typedef struct {
  uint8_t b[65];
} bp256_uncompressed_t;

typedef struct {
  uint8_t b[64];
} bp256_plain_sig_t;

typedef struct {
  bp256_sc_t r;
  bp256_sc_t s;
} bp256_sig_t;

typedef struct {
  uint32_t ok;
  bp256_sig_t sig;
} bp256_sig_opt_t;

/* Field prime p (RFC 5639 Section 3.4 brainpoolP256r1, p == 3 mod 4) */
#define BP256_P_INIT                                                           \
  {                                                                            \
    {                                                                          \
      0x1f6e5377U, 0x2013481dU, 0xd5262028U, 0x6e3bf623U,                      \
      0x9d838d72U, 0x3e660a90U, 0xa1eea9bcU, 0xa9fb57dbU                       \
    }                                                                          \
  }

/* p - 2 (Fermat inversion exponent over F_p) */
#define BP256_PM2_INIT                                                         \
  {                                                                            \
    {                                                                          \
      0x1f6e5375U, 0x2013481dU, 0xd5262028U, 0x6e3bf623U,                      \
      0x9d838d72U, 0x3e660a90U, 0xa1eea9bcU, 0xa9fb57dbU                       \
    }                                                                          \
  }

/* Curve prime order n (cofactor h = 1) */
#define BP256_N_INIT                                                           \
  {                                                                            \
    {                                                                          \
      0x974856a7U, 0x901e0e82U, 0xb561a6f7U, 0x8c397aa3U,                      \
      0x9d838d71U, 0x3e660a90U, 0xa1eea9bcU, 0xa9fb57dbU                       \
    }                                                                          \
  }

/* n - 2 (Fermat inversion exponent over F_n) */
#define BP256_NM2_INIT                                                         \
  {                                                                            \
    {                                                                          \
      0x974856a5U, 0x901e0e82U, 0xb561a6f7U, 0x8c397aa3U,                      \
      0x9d838d71U, 0x3e660a90U, 0xa1eea9bcU, 0xa9fb57dbU                       \
    }                                                                          \
  }

/* Curve parameter a (general a != -3) */
#define BP256_A_INIT                                                           \
  {                                                                            \
    {                                                                          \
      0xf330b5d9U, 0xe94a4b44U, 0x26dc5c6cU, 0xfb8055c1U,                      \
      0x417affe7U, 0xeef67530U, 0xfc2c3057U, 0x7d5a0975U                       \
    }                                                                          \
  }

/* Curve parameter b */
#define BP256_B_INIT                                                           \
  {                                                                            \
    {                                                                          \
      0xff8c07b6U, 0x6bccdc18U, 0x5cf7e1ceU, 0x95841629U,                      \
      0xbbd77cbfU, 0xf330b5d9U, 0xe94a4b44U, 0x26dc5c6cU                       \
    }                                                                          \
  }

/* 3 * b mod p (Renes-Costello-Batina 2016 Algorithm 1 general-a complete addition) */
#define BP256_B3_INIT                                                          \
  {                                                                            \
    {                                                                          \
      0xfea41722U, 0x4366944aU, 0x16e7a56bU, 0xc08c427cU,                      \
      0x3386763eU, 0xd992218dU, 0xbbdee1ceU, 0x74951546U                       \
    }                                                                          \
  }

/* Base point G = (Gx, Gy, 1) */
#define BP256_GX_INIT                                                          \
  {                                                                            \
    {                                                                          \
      0x9ace3262U, 0x3a4453bdU, 0xe3bd23c2U, 0xb9de27e1U,                      \
      0xfc81b7afU, 0x2c4b482fU, 0xcb7e57cbU, 0x8bd2aeb9U                       \
    }                                                                          \
  }

#define BP256_GY_INIT                                                          \
  {                                                                            \
    {                                                                          \
      0x2f046997U, 0x5c1d54c7U, 0x2ded8e54U, 0xc2774513U,                      \
      0x14611dc9U, 0x97f8461aU, 0xc3dac4fdU, 0x547ef835U                       \
    }                                                                          \
  }

/* (p + 1) / 4 (254-bit modular square root exponent over F_p) */
#define BP256_SQRT_EXP_INIT                                                    \
  {                                                                            \
    {                                                                          \
      0x47db94deU, 0x0804d207U, 0xf549880aU, 0x9b8efd88U,                      \
      0x2760e35cU, 0x0f9982a4U, 0xe87baa6fU, 0x2a7ed5f6U                       \
    }                                                                          \
  }

/* Uniform CIOS Montgomery parameters for R = 2^256 over F_p and F_n */
/* -p^(-1) mod 2^32 */
#define BP256_P_M0INV 0xcefd89b9U

/* R mod p = 2^256 mod p */
#define BP256_P_R_MOD_INIT                                                     \
  {                                                                            \
    {                                                                          \
      0xe091ac89U, 0xdfecb7e2U, 0x2ad9dfd7U, 0x91c409dcU,                      \
      0x627c728dU, 0xc199f56fU, 0x5e115643U, 0x5604a824U                       \
    }                                                                          \
  }

/* R^2 mod p = 2^512 mod p */
#define BP256_P_R2_MOD_INIT                                                    \
  {                                                                            \
    {                                                                          \
      0xa6465b6cU, 0x8cfedf7bU, 0x614d4f4dU, 0x5cce4c26U,                      \
      0x6b1ac807U, 0xa1ecdacdU, 0xe5957fa8U, 0x4717aa21U                       \
    }                                                                          \
  }

/* -n^(-1) mod 2^32 */
#define BP256_N_M0INV 0xcbb40ee9U

/* R mod n = 2^256 mod n */
#define BP256_N_R_MOD_INIT                                                     \
  {                                                                            \
    {                                                                          \
      0x68b7a959U, 0x6fe1f17dU, 0x4a9e5908U, 0x73c6855cU,                      \
      0x627c728eU, 0xc199f56fU, 0x5e115643U, 0x5604a824U                       \
    }                                                                          \
  }

/* R^2 mod n = 2^512 mod n */
#define BP256_N_R2_MOD_INIT                                                    \
  {                                                                            \
    {                                                                          \
      0x3312fca6U, 0xe1d8d8deU, 0x1134e4a0U, 0xf35d176aU,                      \
      0x6c815cb0U, 0x9b7f25e7U, 0xc3236762U, 0x0b25f1b9U                       \
    }                                                                          \
  }

#endif
