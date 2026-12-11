/* NIST P-384 (secp384r1) core value-semantics C99 types and constants.
 * Pure ISO C99: 12 x uint32_t little-endian limbs, uint64_t products only
 * (zero __uint128_t, CompCert 3.18 safe across x86_64/aarch64/riscv64).
 *
 * Pinned upstream reference:
 *   NationalSecurityAgency/Foundation@main (470fd9bf109e5d6efe4d721bc1da618d67642bc9)
 *   algorithms/ECDSA/{p384.cry,Routines.cry,ECDSA.cry,tests/p384.cry}
 */
#ifndef P384_TYPES_H
#define P384_TYPES_H

#include <stdint.h>

typedef struct {
  uint32_t w[12];
} p384_fe_t;

typedef struct {
  uint32_t w[12];
} p384_sc_t;

typedef struct {
  uint32_t w[13];
} p384_u416_t;

typedef struct {
  p384_fe_t x;
  p384_fe_t y;
} p384_affine_t;

typedef struct {
  uint32_t ok;
  p384_affine_t pt;
} p384_affine_opt_t;

typedef struct {
  p384_fe_t x;
  p384_fe_t y;
  p384_fe_t z;
} p384_point_t;

typedef struct {
  uint8_t b[48];
} p384_bytes48_t;

typedef struct {
  uint8_t b[49];
} p384_compressed_t;

typedef struct {
  p384_sc_t r;
  p384_sc_t s;
} p384_sig_t;

typedef struct {
  uint32_t ok;
  p384_sig_t sig;
} p384_sig_opt_t;

/* Field prime p = 2^384 - 2^128 - 2^96 + 2^32 - 1 */
#define P384_P_INIT                                                            \
  {                                                                            \
    {                                                                          \
      0xffffffffU, 0x00000000U, 0x00000000U, 0xffffffffU,                      \
      0xfffffffeU, 0xffffffffU, 0xffffffffU, 0xffffffffU,                      \
      0xffffffffU, 0xffffffffU, 0xffffffffU, 0xffffffffU                       \
    }                                                                          \
  }

/* p - 2 (Fermat inversion exponent over F_p) */
#define P384_PM2_INIT                                                          \
  {                                                                            \
    {                                                                          \
      0xfffffffdU, 0x00000000U, 0x00000000U, 0xffffffffU,                      \
      0xfffffffeU, 0xffffffffU, 0xffffffffU, 0xffffffffU,                      \
      0xffffffffU, 0xffffffffU, 0xffffffffU, 0xffffffffU                       \
    }                                                                          \
  }

/* Curve order n */
#define P384_N_INIT                                                            \
  {                                                                            \
    {                                                                          \
      0xccc52973U, 0xecec196aU, 0x48b0a77aU, 0x581a0db2U,                      \
      0xf4372ddfU, 0xc7634d81U, 0xffffffffU, 0xffffffffU,                      \
      0xffffffffU, 0xffffffffU, 0xffffffffU, 0xffffffffU                       \
    }                                                                          \
  }

/* n - 2 (Fermat inversion exponent over F_n) */
#define P384_NM2_INIT                                                          \
  {                                                                            \
    {                                                                          \
      0xccc52971U, 0xecec196aU, 0x48b0a77aU, 0x581a0db2U,                      \
      0xf4372ddfU, 0xc7634d81U, 0xffffffffU, 0xffffffffU,                      \
      0xffffffffU, 0xffffffffU, 0xffffffffU, 0xffffffffU                       \
    }                                                                          \
  }

/* Curve parameter b */
#define P384_B_INIT                                                            \
  {                                                                            \
    {                                                                          \
      0xd3ec2aefU, 0x2a85c8edU, 0x8a2ed19dU, 0xc656398dU,                      \
      0x5013875aU, 0x0314088fU, 0xfe814112U, 0x181d9c6eU,                      \
      0xe3f82d19U, 0x988e056bU, 0xe23ee7e4U, 0xb3312fa7U                       \
    }                                                                          \
  }

/* 3 * b mod p (used in Renes-Costello-Batina a = -3 complete formulas) */
#define P384_B3_INIT                                                           \
  {                                                                            \
    {                                                                          \
      0x7bc480cfU, 0x7f915ac7U, 0x9e8c74d7U, 0x5302acaaU,                      \
      0xf03a9612U, 0x093c19adU, 0xfb83c336U, 0x4858d54cU,                      \
      0xabe8874bU, 0xc9aa1043U, 0xa6bcb7adU, 0x19938ef7U                       \
    }                                                                          \
  }

/* Base point G = (Gx, Gy, 1) */
#define P384_GX_INIT                                                           \
  {                                                                            \
    {                                                                          \
      0x72760ab7U, 0x3a545e38U, 0xbf55296cU, 0x5502f25dU,                      \
      0x82542a38U, 0x59f741e0U, 0x8ba79b98U, 0x6e1d3b62U,                      \
      0xf320ad74U, 0x8eb1c71eU, 0xbe8b0537U, 0xaa87ca22U                       \
    }                                                                          \
  }

#define P384_GY_INIT                                                           \
  {                                                                            \
    {                                                                          \
      0x90ea0e5fU, 0x7a431d7cU, 0x1d7e819dU, 0x0a60b1ceU,                      \
      0xb5f0b8c0U, 0xe9da3113U, 0x289a147cU, 0xf8f41dbdU,                      \
      0x9292dc29U, 0x5d9e98bfU, 0x96262c6fU, 0x3617de4aU                       \
    }                                                                          \
  }

/* Uniform CIOS Montgomery parameters for R = 2^384 over F_p and F_n */
/* -p^(-1) mod 2^32 = 1 */
#define P384_P_M0INV 0x00000001U

/* R mod p = 2^384 mod p */
#define P384_P_R_MOD_INIT                                                      \
  {                                                                            \
    {                                                                          \
      0x00000001U, 0xffffffffU, 0xffffffffU, 0x00000000U,                      \
      0x00000001U, 0x00000000U, 0x00000000U, 0x00000000U,                      \
      0x00000000U, 0x00000000U, 0x00000000U, 0x00000000U                       \
    }                                                                          \
  }

/* R^2 mod p = 2^768 mod p */
#define P384_P_R2_MOD_INIT                                                     \
  {                                                                            \
    {                                                                          \
      0x00000001U, 0xfffffffeU, 0x00000000U, 0x00000002U,                      \
      0x00000000U, 0xfffffffeU, 0x00000000U, 0x00000002U,                      \
      0x00000001U, 0x00000000U, 0x00000000U, 0x00000000U                       \
    }                                                                          \
  }

/* -n^(-1) mod 2^32 = 0xe88fdc45 (low 32 bits of 64-bit 0x6ed46089e88fdc45) */
#define P384_N_M0INV 0xe88fdc45U

/* R mod n = 2^384 mod n */
#define P384_N_R_MOD_INIT                                                      \
  {                                                                            \
    {                                                                          \
      0x333ad68dU, 0x1313e695U, 0xb74f5885U, 0xa7e5f24dU,                      \
      0x0bc8d220U, 0x389cb27eU, 0x00000000U, 0x00000000U,                      \
      0x00000000U, 0x00000000U, 0x00000000U, 0x00000000U                       \
    }                                                                          \
  }

/* R^2 mod n = 2^768 mod n */
#define P384_N_R2_MOD_INIT                                                     \
  {                                                                            \
    {                                                                          \
      0x19b409a9U, 0x2d319b24U, 0xdf1aa419U, 0xff3d81e5U,                      \
      0xfcb82947U, 0xbc3e483aU, 0x4aab1cc5U, 0xd40d4917U,                      \
      0x28266895U, 0x3fb05b7aU, 0x2b39bf21U, 0x0c84ee01U                       \
    }                                                                          \
  }

#endif
