/* fc-certc Translation-Validation & 3-Architecture Certification Harness for
 * CCSDS 131.0-B-5 / 132.0-B-3 / 133.0-B-2 RS(255,223) Telemetry Coding.
 *
 * Self-contained pointer/array ISO C99 companion exercising:
 *   - GF(2^8) mod 0x187 branchless arithmetic and x^254 multiplicative inverse
 *   - Berlekamp dual-basis transforms (tal / tal1) and bijection check
 *   - RS(255,223) conventional & dual-basis encode/decode (Berlekamp-Massey,
 *     Chien search, Forney with FCR=112, fail-closed post-correction syndrome
 *     re-check, 16-error recovery, and 17-error uncorrectable rejection)
 *   - CRC-16-CCITT (0x1021, init 0xFFFF)
 *   - CCSDS Section 10 PRNG (x^8+x^7+x^5+x^3+1, init 0xFF) & derandomizer
 *   - 32-bit Attached Sync Marker (0x1ACFFC1D)
 *   - CCSDS 133.0-B-2 Space Packet primary header pack/unpack (version==0 guard)
 *   - CCSDS 132.0-B-3 TM Transfer Frame (223 bytes with CRC-16 FECF)
 *   - End-to-end CADU TX/RX with channel burst error injection & recovery
 *
 * Verified under Frama-C Eva + Rocq CilClightBridge_core + CertifiedEvaChecker
 * + CompCert 3.18 across x86_64-linux, aarch64-linux, and riscv64-linux.
 */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

static const uint8_t CERTC_TAL[8] = {
  0x8DU, 0xEFU, 0xECU, 0x86U, 0xFAU, 0x99U, 0xAFU, 0x7BU
};

static const uint8_t CERTC_TAL1[8] = {
  0xC5U, 0x42U, 0x2EU, 0xFDU, 0xF0U, 0x79U, 0xACU, 0xCCU
};

static const uint8_t CERTC_RS_GEN_POLY[33] = {
  0x01U, 0x5BU, 0x7FU, 0x56U, 0x10U, 0x1EU, 0x0DU, 0xEBU,
  0x61U, 0xA5U, 0x08U, 0x2AU, 0x36U, 0x56U, 0xABU, 0x20U,
  0x71U, 0x20U, 0xABU, 0x56U, 0x36U, 0x2AU, 0x08U, 0xA5U,
  0x61U, 0xEBU, 0x0DU, 0x1EU, 0x10U, 0x56U, 0x7FU, 0x5BU,
  0x01U
};

static const uint8_t CERTC_RAMP_PARITY[32] = {
  0x2FU, 0xBDU, 0x4FU, 0xB4U, 0x74U, 0x84U, 0x94U, 0xB9U,
  0xACU, 0xD5U, 0x54U, 0x62U, 0x72U, 0x12U, 0xEEU, 0xB3U,
  0xEBU, 0xEDU, 0x41U, 0x19U, 0x1DU, 0xE1U, 0xD3U, 0x63U,
  0x20U, 0xEAU, 0x49U, 0x29U, 0x0BU, 0x25U, 0xABU, 0xCFU
};

static const uint8_t CERTC_PRNG_FIRST8[8] = {
  0xFFU, 0x48U, 0x0EU, 0xC0U, 0x9AU, 0x0DU, 0x70U, 0xBCU
};

static const uint8_t CERTC_CRC_CHECK_STR[9] = {
  0x31U, 0x32U, 0x33U, 0x34U, 0x35U, 0x36U, 0x37U, 0x38U, 0x39U
};

/* Pure scalar helper verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t ccsds_cadu_budget(int32_t interleave) {
  int32_t codeblock = interleave * 255;
  int32_t total = codeblock + 4;
  return total;
}

static uint8_t gf_mul_u8(uint8_t a, uint8_t b) {
  uint32_t acc = 0U;
  uint32_t av = (uint32_t)a;
  uint32_t bv = (uint32_t)b;
  int32_t i;
  for (i = 7; i >= 0; i = i - 1) {
    uint32_t hi = (acc >> 7U) & 1U;
    uint32_t red = (0U - hi) & 0x87U;
    uint32_t bit = (bv >> (uint32_t)i) & 1U;
    uint32_t sel = av & ((0U - bit) & 0xFFU);
    acc = (((acc << 1U) & 0xFFU) ^ red) ^ sel;
  }
  return (uint8_t)(acc & 0xFFU);
}

static uint8_t gf_inv_u8(uint8_t x) {
  uint8_t x2 = gf_mul_u8(x, x);
  uint8_t x3 = gf_mul_u8(x2, x);
  uint8_t x6 = gf_mul_u8(x3, x3);
  uint8_t x12 = gf_mul_u8(x6, x6);
  uint8_t x14 = gf_mul_u8(x12, x2);
  uint8_t x15 = gf_mul_u8(x14, x);
  uint8_t x30 = gf_mul_u8(x15, x15);
  uint8_t x60 = gf_mul_u8(x30, x30);
  uint8_t x120 = gf_mul_u8(x60, x60);
  uint8_t x240 = gf_mul_u8(x120, x120);
  return gf_mul_u8(x240, x14);
}

/* Branchless addition chain for x^111 = x^(CCSDS_RS_FCR - 1) in GF(2^8) */
static uint8_t gf_pow111_u8(uint8_t x) {
  uint8_t x2 = gf_mul_u8(x, x);
  uint8_t x3 = gf_mul_u8(x2, x);
  uint8_t x6 = gf_mul_u8(x3, x3);
  uint8_t x12 = gf_mul_u8(x6, x6);
  uint8_t x15 = gf_mul_u8(x12, x3);
  uint8_t x24 = gf_mul_u8(x12, x12);
  uint8_t x48 = gf_mul_u8(x24, x24);
  uint8_t x96 = gf_mul_u8(x48, x48);
  return gf_mul_u8(x96, x15);
}

static uint8_t conv_to_dual_u8(uint8_t u) {
  uint32_t uv = (uint32_t)u;
  uint32_t out = 0U;
  int32_t j;
  for (j = 0; j < 8; j = j + 1) {
    uint32_t shift = (uint32_t)(7 - j);
    uint32_t bit = (uv >> shift) & 1U;
    uint32_t mask = (0U - bit) & 0xFFU;
    out = out ^ (((uint32_t)CERTC_TAL[j]) & mask);
  }
  return (uint8_t)(out & 0xFFU);
}

static uint8_t dual_to_conv_u8(uint8_t z) {
  uint32_t zv = (uint32_t)z;
  uint32_t out = 0U;
  int32_t j;
  for (j = 0; j < 8; j = j + 1) {
    uint32_t shift = (uint32_t)(7 - j);
    uint32_t bit = (zv >> shift) & 1U;
    uint32_t mask = (0U - bit) & 0xFFU;
    out = out ^ (((uint32_t)CERTC_TAL1[j]) & mask);
  }
  return (uint8_t)(out & 0xFFU);
}

static void rs_encode_conv(const uint8_t msg[223], uint8_t parity[32]) {
  int32_t i;
  int32_t j;
  for (j = 0; j < 32; j = j + 1) {
    parity[j] = 0U;
  }
  for (i = 0; i < 223; i = i + 1) {
    uint8_t fb = (uint8_t)(msg[i] ^ parity[0]);
    for (j = 0; j < 31; j = j + 1) {
      int32_t gidx = 31 - j;
      parity[j] = (uint8_t)(parity[j + 1] ^ gf_mul_u8(fb, CERTC_RS_GEN_POLY[gidx]));
    }
    parity[31] = gf_mul_u8(fb, CERTC_RS_GEN_POLY[0]);
  }
}

static void rs_encode_dual(const uint8_t msg[223], uint8_t parity[32]) {
  uint8_t conv_msg[223];
  uint8_t conv_par[32];
  int32_t i;
  for (i = 0; i < 223; i = i + 1) {
    conv_msg[i] = dual_to_conv_u8(msg[i]);
  }
  rs_encode_conv(conv_msg, conv_par);
  for (i = 0; i < 32; i = i + 1) {
    parity[i] = conv_to_dual_u8(conv_par[i]);
  }
}

static void rs_syndromes_conv(const uint8_t cw[255], uint8_t syn[32]) {
  uint8_t root = 0x15U; /* alpha^(11 * 112 mod 255) = alpha^212 */
  int32_t i;
  int32_t k;
  for (i = 0; i < 32; i = i + 1) {
    uint8_t acc = 0U;
    for (k = 0; k < 255; k = k + 1) {
      acc = (uint8_t)(gf_mul_u8(acc, root) ^ cw[k]);
    }
    syn[i] = acc;
    root = gf_mul_u8(root, 0xADU); /* beta = alpha^11 */
  }
}

static void rs_copy_cw(const uint8_t src[255], uint8_t dst[255]) {
  int32_t i;
  for (i = 0; i < 255; i = i + 1) {
    dst[i] = src[i];
  }
}

static int32_t rs_decode_conv(uint8_t cw[255]) {
  uint8_t orig[255];
  uint8_t syn[32];
  uint8_t lam[33];
  uint8_t b_poly[33];
  uint8_t t_poly[33];
  uint8_t err_pos[16];
  uint8_t inv_roots[16];
  uint8_t omega[16];
  int32_t i;
  int32_t j;
  int32_t r;
  int32_t el = 0;
  int32_t deg_lam = 0;
  int32_t num_roots = 0;
  int32_t nz = 0;
  int32_t sidx = 0;
  int32_t upd_el = 0;
  int32_t pos_idx = 0;
  uint8_t x_inv = 1U;
  uint8_t discr = 0U;
  uint8_t inv_d = 0U;
  uint8_t val = 0U;
  uint8_t x_pow = 1U;
  uint8_t acc = 0U;
  uint8_t xi = 0U;
  uint8_t num1 = 0U;
  uint8_t num2 = 0U;
  uint8_t den = 0U;
  uint8_t x_sq = 0U;
  uint8_t x_even = 1U;
  uint8_t num_prod = 0U;
  uint8_t inv_den = 0U;
  uint8_t err_mag = 0U;

  rs_copy_cw(cw, orig);
  for (i = 0; i < 32; i = i + 1) {
    syn[i] = 0U;
  }
  for (i = 0; i < 33; i = i + 1) {
    lam[i] = 0U;
    b_poly[i] = 0U;
    t_poly[i] = 0U;
  }
  for (i = 0; i < 16; i = i + 1) {
    err_pos[i] = 0U;
    inv_roots[i] = 0U;
    omega[i] = 0U;
  }

  rs_syndromes_conv(cw, syn);
  for (i = 0; i < 32; i = i + 1) {
    if (syn[i] != 0U) {
      nz = 1;
    }
  }
  if (nz == 0) {
    return 0;
  }

  /* Berlekamp-Massey algorithm (32 bounded iterations) */
  lam[0] = 1U;
  b_poly[0] = 1U;
  for (r = 1; r <= 32; r = r + 1) {
    discr = 0U;
    for (i = 0; i < r; i = i + 1) {
      sidx = r - 1 - i;
      if (sidx >= 0) {
        if (sidx < 32) {
          discr = (uint8_t)(discr ^ gf_mul_u8(lam[i], syn[sidx]));
        }
      }
    }
    if (discr == 0U) {
      for (i = 32; i >= 1; i = i - 1) {
        b_poly[i] = b_poly[i - 1];
      }
      b_poly[0] = 0U;
    } else {
      t_poly[0] = lam[0];
      for (i = 0; i < 32; i = i + 1) {
        t_poly[i + 1] = (uint8_t)(lam[i + 1] ^ gf_mul_u8(discr, b_poly[i]));
      }
      upd_el = 0;
      if (el >= 0) {
        if (el <= 32) {
          if ((2 * el) <= (r - 1)) {
            upd_el = 1;
          }
        }
      }
      if (upd_el != 0) {
        inv_d = gf_inv_u8(discr);
        if (el >= 0) {
          if (el <= 32) {
            el = r - el;
          }
        }
        for (i = 0; i < 33; i = i + 1) {
          b_poly[i] = gf_mul_u8(lam[i], inv_d);
        }
      } else {
        for (i = 32; i >= 1; i = i - 1) {
          b_poly[i] = b_poly[i - 1];
        }
        b_poly[0] = 0U;
      }
      for (i = 0; i < 33; i = i + 1) {
        lam[i] = t_poly[i];
      }
    }
  }

  for (i = 0; i < 33; i = i + 1) {
    if (lam[i] != 0U) {
      deg_lam = i;
    }
  }
  if (el > 16) {
    return -1;
  }
  if (deg_lam == 0) {
    return -1;
  }
  if (deg_lam > 16) {
    return -1;
  }

  /* Chien search across all 255 codeword positions */
  x_inv = 1U;
  for (i = 0; i < 255; i = i + 1) {
    val = 0U;
    x_pow = 1U;
    x_inv = gf_mul_u8(x_inv, 0xADU);
    for (j = 0; j <= deg_lam; j = j + 1) {
      val = (uint8_t)(val ^ gf_mul_u8(lam[j], x_pow));
      x_pow = gf_mul_u8(x_pow, x_inv);
    }
    if (val == 0U) {
      if (num_roots < 16) {
        err_pos[num_roots] = (uint8_t)i;
        inv_roots[num_roots] = x_inv;
      }
      if (num_roots < 17) {
        num_roots = num_roots + 1;
      }
    }
  }
  if (num_roots != deg_lam) {
    return -1;
  }

  /* Error evaluator polynomial omega(x) = S(x) * lambda(x) mod x^deg_lam */
  for (i = 0; i < deg_lam; i = i + 1) {
    acc = 0U;
    for (j = 0; j <= i; j = j + 1) {
      sidx = i - j;
      if (sidx >= 0) {
        if (sidx < 32) {
          acc = (uint8_t)(acc ^ gf_mul_u8(syn[sidx], lam[j]));
        }
      }
    }
    omega[i] = acc;
  }

  /* Forney algorithm with FCR=112 scaling (x_inv^111) */
  for (i = 0; i < deg_lam; i = i + 1) {
    xi = inv_roots[i];
    num1 = 0U;
    x_pow = 1U;
    den = 0U;
    x_sq = gf_mul_u8(xi, xi);
    x_even = 1U;

    for (j = 0; j < deg_lam; j = j + 1) {
      num1 = (uint8_t)(num1 ^ gf_mul_u8(omega[j], x_pow));
      x_pow = gf_mul_u8(x_pow, xi);
    }
    num2 = gf_pow111_u8(xi);
    for (j = 0; j < deg_lam; j = j + 2) {
      den = (uint8_t)(den ^ gf_mul_u8(lam[j + 1], x_even));
      x_even = gf_mul_u8(x_even, x_sq);
    }
    if (den == 0U) {
      rs_copy_cw(orig, cw);
      return -1;
    }
    num_prod = gf_mul_u8(num1, num2);
    inv_den = gf_inv_u8(den);
    err_mag = gf_mul_u8(num_prod, inv_den);
    pos_idx = (int32_t)err_pos[i];
    if (pos_idx >= 0) {
      if (pos_idx < 255) {
        cw[pos_idx] = (uint8_t)(cw[pos_idx] ^ err_mag);
      }
    }
  }

  /* Fail-closed post-correction zero-syndrome re-check */
  rs_syndromes_conv(cw, syn);
  nz = 0;
  for (i = 0; i < 32; i = i + 1) {
    if (syn[i] != 0U) {
      nz = 1;
    }
  }
  if (nz != 0) {
    rs_copy_cw(orig, cw);
    return -1;
  }

  return deg_lam;
}

static int32_t rs_decode_dual(uint8_t cw[255]) {
  uint8_t conv_cw[255];
  int32_t i;
  int32_t errs;
  for (i = 0; i < 255; i = i + 1) {
    conv_cw[i] = dual_to_conv_u8(cw[i]);
  }
  errs = rs_decode_conv(conv_cw);
  if (errs < 0) {
    return -1;
  }
  for (i = 0; i < 255; i = i + 1) {
    cw[i] = conv_to_dual_u8(conv_cw[i]);
  }
  return errs;
}

static uint16_t crc16_ccitt(const uint8_t *data, int32_t len) {
  uint32_t crc = 0xFFFFU;
  int32_t i;
  int32_t b;
  for (i = 0; i < len; i = i + 1) {
    crc = crc ^ (((uint32_t)data[i]) << 8U);
    for (b = 0; b < 8; b = b + 1) {
      if ((crc & 0x8000U) != 0U) {
        crc = ((crc << 1U) ^ 0x1021U) & 0xFFFFU;
      } else {
        crc = (crc << 1U) & 0xFFFFU;
      }
    }
  }
  return (uint16_t)(crc & 0xFFFFU);
}

static uint8_t prng_step_byte(uint8_t *state) {
  uint32_t st = (uint32_t)(*state);
  uint32_t out = 0U;
  int32_t b;
  for (b = 0; b < 8; b = b + 1) {
    uint32_t out_bit = st & 1U;
    uint32_t fb = ((st >> 0U) ^ (st >> 3U) ^ (st >> 5U) ^ (st >> 7U)) & 1U;
    out = (out << 1U) | out_bit;
    st = (st >> 1U) | (fb << 7U);
  }
  *state = (uint8_t)(st & 0xFFU);
  return (uint8_t)(out & 0xFFU);
}

static void prng_derandomize(uint8_t *buf, int32_t len) {
  uint8_t st = 0xFFU;
  int32_t i;
  for (i = 0; i < len; i = i + 1) {
    uint8_t p = prng_step_byte(&st);
    buf[i] = (uint8_t)(buf[i] ^ p);
  }
}

static void asm_write(uint8_t out[4]) {
  out[0] = 0x1AU;
  out[1] = 0xCFU;
  out[2] = 0xFCU;
  out[3] = 0x1DU;
}

static int32_t asm_check(const uint8_t in[4]) {
  if (in[0] != 0x1AU) {
    return 0;
  }
  if (in[1] != 0xCFU) {
    return 0;
  }
  if (in[2] != 0xFCU) {
    return 0;
  }
  if (in[3] != 0x1DU) {
    return 0;
  }
  return 1;
}

/* SPP header fields array: [0]=ver, [1]=type, [2]=shf, [3]=apid, [4]=sflags, [5]=scnt, [6]=dlen */
static int32_t spp_pack(const uint16_t f[7], uint8_t out[6]) {
  uint32_t w0;
  uint32_t w1;
  uint32_t w2;
  if (f[0] != 0U) {
    return -1;
  }
  if (f[1] > 1U) {
    return -1;
  }
  if (f[2] > 1U) {
    return -1;
  }
  if (f[3] > 2047U) {
    return -1;
  }
  if (f[4] > 3U) {
    return -1;
  }
  if (f[5] > 16383U) {
    return -1;
  }
  w0 = (((uint32_t)f[0]) << 13U) | (((uint32_t)f[1]) << 12U) | (((uint32_t)f[2]) << 11U) | ((uint32_t)f[3]);
  w1 = (((uint32_t)f[4]) << 14U) | ((uint32_t)f[5]);
  w2 = (uint32_t)f[6];
  out[0] = (uint8_t)((w0 >> 8U) & 0xFFU);
  out[1] = (uint8_t)(w0 & 0xFFU);
  out[2] = (uint8_t)((w1 >> 8U) & 0xFFU);
  out[3] = (uint8_t)(w1 & 0xFFU);
  out[4] = (uint8_t)((w2 >> 8U) & 0xFFU);
  out[5] = (uint8_t)(w2 & 0xFFU);
  return 0;
}

static int32_t spp_unpack(const uint8_t in[6], uint16_t f[7]) {
  uint32_t w0 = (((uint32_t)in[0]) << 8U) | ((uint32_t)in[1]);
  uint32_t w1 = (((uint32_t)in[2]) << 8U) | ((uint32_t)in[3]);
  uint32_t w2 = (((uint32_t)in[4]) << 8U) | ((uint32_t)in[5]);
  uint32_t ver = (w0 >> 13U) & 0x07U;
  if (ver != 0U) {
    return -1;
  }
  f[0] = (uint16_t)ver;
  f[1] = (uint16_t)((w0 >> 12U) & 0x01U);
  f[2] = (uint16_t)((w0 >> 11U) & 0x01U);
  f[3] = (uint16_t)(w0 & 0x07FFU);
  f[4] = (uint16_t)((w1 >> 14U) & 0x03U);
  f[5] = (uint16_t)(w1 & 0x3FFFU);
  f[6] = (uint16_t)(w2 & 0xFFFFU);
  return 0;
}

/* TM frame header fields array [0..10]: tf_ver, scid, vcid, ocf, mc, vc, shf, sync, order, seg, fhp */
static int32_t tm_pack_frame(const uint16_t h[11], const uint8_t data[215], uint8_t frame[223]) {
  uint32_t w0;
  uint32_t w2;
  uint16_t fecf;
  int32_t i;
  if (h[0] != 0U) {
    return -1;
  }
  if (h[1] > 1023U) {
    return -1;
  }
  if (h[2] > 7U) {
    return -1;
  }
  if (h[3] > 1U) {
    return -1;
  }
  if (h[4] > 255U) {
    return -1;
  }
  if (h[5] > 255U) {
    return -1;
  }
  if (h[6] > 1U) {
    return -1;
  }
  if (h[7] > 1U) {
    return -1;
  }
  if (h[8] > 1U) {
    return -1;
  }
  if (h[9] > 3U) {
    return -1;
  }
  if (h[10] > 2047U) {
    return -1;
  }
  w0 = (((uint32_t)h[0]) << 14U) | (((uint32_t)h[1]) << 4U) | (((uint32_t)h[2]) << 1U) | ((uint32_t)h[3]);
  w2 = (((uint32_t)h[6]) << 15U) | (((uint32_t)h[7]) << 14U) | (((uint32_t)h[8]) << 13U) | (((uint32_t)h[9]) << 11U) | ((uint32_t)h[10]);
  frame[0] = (uint8_t)((w0 >> 8U) & 0xFFU);
  frame[1] = (uint8_t)(w0 & 0xFFU);
  frame[2] = (uint8_t)(h[4] & 0xFFU);
  frame[3] = (uint8_t)(h[5] & 0xFFU);
  frame[4] = (uint8_t)((w2 >> 8U) & 0xFFU);
  frame[5] = (uint8_t)(w2 & 0xFFU);
  for (i = 0; i < 215; i = i + 1) {
    frame[6 + i] = data[i];
  }
  fecf = crc16_ccitt(frame, 221);
  frame[221] = (uint8_t)((fecf >> 8U) & 0xFFU);
  frame[222] = (uint8_t)(fecf & 0xFFU);
  return 0;
}

static int32_t tm_unpack_frame(const uint8_t frame[223], uint16_t h[11], uint8_t data[215]) {
  uint16_t calc_fecf = crc16_ccitt(frame, 221);
  uint16_t got_fecf = (uint16_t)((((uint32_t)frame[221]) << 8U) | ((uint32_t)frame[222]));
  uint32_t w0 = (((uint32_t)frame[0]) << 8U) | ((uint32_t)frame[1]);
  uint32_t w2 = (((uint32_t)frame[4]) << 8U) | ((uint32_t)frame[5]);
  uint32_t ver = (w0 >> 14U) & 0x03U;
  int32_t i;
  if (calc_fecf != got_fecf) {
    return -1;
  }
  if (ver != 0U) {
    return -1;
  }
  h[0] = (uint16_t)ver;
  h[1] = (uint16_t)((w0 >> 4U) & 0x03FFU);
  h[2] = (uint16_t)((w0 >> 1U) & 0x07U);
  h[3] = (uint16_t)(w0 & 0x01U);
  h[4] = (uint16_t)frame[2];
  h[5] = (uint16_t)frame[3];
  h[6] = (uint16_t)((w2 >> 15U) & 0x01U);
  h[7] = (uint16_t)((w2 >> 14U) & 0x01U);
  h[8] = (uint16_t)((w2 >> 13U) & 0x01U);
  h[9] = (uint16_t)((w2 >> 11U) & 0x03U);
  h[10] = (uint16_t)(w2 & 0x07FFU);
  for (i = 0; i < 215; i = i + 1) {
    data[i] = frame[6 + i];
  }
  return 0;
}

static void cadu_tx_i1(const uint8_t frame[223], uint8_t cadu[259]) {
  uint8_t cw[255];
  uint8_t parity[32];
  int32_t i;
  for (i = 0; i < 223; i = i + 1) {
    cw[i] = frame[i];
  }
  rs_encode_dual(frame, parity);
  for (i = 0; i < 32; i = i + 1) {
    cw[223 + i] = parity[i];
  }
  prng_derandomize(cw, 255);
  asm_write(cadu);
  for (i = 0; i < 255; i = i + 1) {
    cadu[4 + i] = cw[i];
  }
}

static int32_t cadu_rx_i1(const uint8_t cadu[259], uint8_t frame_out[223]) {
  uint8_t cw[255];
  uint16_t hdr_chk[11];
  uint8_t data_chk[215];
  int32_t i;
  int32_t errs;
  if (asm_check(cadu) != 1) {
    return -1;
  }
  for (i = 0; i < 255; i = i + 1) {
    cw[i] = cadu[4 + i];
  }
  prng_derandomize(cw, 255);
  errs = rs_decode_dual(cw);
  if (errs < 0) {
    return -1;
  }
  for (i = 0; i < 223; i = i + 1) {
    frame_out[i] = cw[i];
  }
  for (i = 0; i < 11; i = i + 1) {
    hdr_chk[i] = 0U;
  }
  for (i = 0; i < 215; i = i + 1) {
    data_chk[i] = 0U;
  }
  if (tm_unpack_frame(frame_out, hdr_chk, data_chk) != 0) {
    return -1;
  }
  return errs;
}

static void emit_hex32(uint32_t v) {
  int32_t shift;
  for (shift = 28; shift >= 0; shift = shift - 4) {
    uint32_t nib = (v >> (uint32_t)shift) & 0xFU;
    int32_t ch = 48;
    if (nib < 10U) {
      ch = 48 + (int32_t)nib;
    } else {
      ch = 87 + (int32_t)nib;
    }
    putchar(ch);
  }
  putchar(10);
}

int main(void) {
  uint8_t ramp_msg[223];
  uint8_t parity[32];
  uint8_t cw[255];
  uint8_t cw_ref[255];
  uint8_t prng_buf[8];
  uint8_t spp_bytes[6];
  uint8_t tm_data[215];
  uint8_t tm_frame[223];
  uint8_t rx_frame[223];
  uint8_t rx_data[215];
  uint8_t cadu[259];
  uint16_t spp_in[7];
  uint16_t spp_out[7];
  uint16_t tm_in[11];
  uint16_t tm_out[11];
  uint32_t digest = 2166136261U;
  uint16_t crc_val;
  int32_t i;
  int32_t errs;
  int32_t budget = ccsds_cadu_budget(5);

  if (budget != 1279) {
    return 1;
  }

  /* 1. GF(2^8) inverse & Berlekamp dual-basis bijection spot-check */
  for (i = 1; i <= 16; i = i + 1) {
    uint8_t x = (uint8_t)(i * 15);
    uint8_t inv = gf_inv_u8(x);
    uint8_t d = conv_to_dual_u8(x);
    uint8_t c = dual_to_conv_u8(d);
    if (gf_mul_u8(x, inv) != 1U) {
      return 2;
    }
    if (c != x) {
      return 2;
    }
    digest = (digest ^ (uint32_t)d) * 16777619U;
  }

  /* 2. CRC-16-CCITT("123456789") == 0x29B1 */
  crc_val = crc16_ccitt(CERTC_CRC_CHECK_STR, 9);
  if (crc_val != 0x29B1U) {
    return 3;
  }
  digest = (digest ^ (uint32_t)crc_val) * 16777619U;

  /* 3. Section 10 PRNG first 8 bytes */
  for (i = 0; i < 8; i = i + 1) {
    prng_buf[i] = 0U;
  }
  prng_derandomize(prng_buf, 8);
  for (i = 0; i < 8; i = i + 1) {
    if (prng_buf[i] != CERTC_PRNG_FIRST8[i]) {
      return 4;
    }
    digest = (digest ^ (uint32_t)prng_buf[i]) * 16777619U;
  }

  /* 4. RS(255,223) conventional encode + 16-error decode + 17-error rejection */
  for (i = 0; i < 223; i = i + 1) {
    ramp_msg[i] = (uint8_t)i;
  }
  rs_encode_conv(ramp_msg, parity);
  for (i = 0; i < 32; i = i + 1) {
    if (parity[i] != CERTC_RAMP_PARITY[i]) {
      return 5;
    }
    digest = (digest ^ (uint32_t)parity[i]) * 16777619U;
  }
  for (i = 0; i < 223; i = i + 1) {
    cw[i] = ramp_msg[i];
    cw_ref[i] = ramp_msg[i];
  }
  for (i = 0; i < 32; i = i + 1) {
    cw[223 + i] = parity[i];
    cw_ref[223 + i] = parity[i];
  }
  /* Inject 16 errors (maximum guaranteed RS correction capability t=16) */
  for (i = 0; i < 16; i = i + 1) {
    int32_t idx = i * 15;
    cw[idx] = (uint8_t)(cw[idx] ^ (uint8_t)(0x55U + (uint32_t)i));
  }
  errs = rs_decode_conv(cw);
  if (errs != 16) {
    return 6;
  }
  for (i = 0; i < 255; i = i + 1) {
    if (cw[i] != cw_ref[i]) {
      return 7;
    }
  }
  /* Inject 17 errors -> must fail closed with -1 */
  for (i = 0; i < 17; i = i + 1) {
    int32_t idx = i * 14;
    cw[idx] = (uint8_t)(cw[idx] ^ 0xA5U);
  }
  errs = rs_decode_conv(cw);
  if (errs != -1) {
    return 8;
  }

  /* 5. Space Packet Primary Header + TM Frame + Dual-Basis Randomized CADU TX/RX */
  spp_in[0] = 0U;
  spp_in[1] = 0U;
  spp_in[2] = 1U;
  spp_in[3] = 421U;
  spp_in[4] = 3U;
  spp_in[5] = 42U;
  spp_in[6] = 208U;
  for (i = 0; i < 7; i = i + 1) {
    spp_out[i] = 0U;
  }
  if (spp_pack(spp_in, spp_bytes) != 0) {
    return 9;
  }
  if (spp_unpack(spp_bytes, spp_out) != 0) {
    return 10;
  }
  for (i = 0; i < 7; i = i + 1) {
    if (spp_out[i] != spp_in[i]) {
      return 11;
    }
  }
  /* Negative check: non-zero SPP version must be rejected */
  spp_bytes[0] = (uint8_t)(spp_bytes[0] | 0x20U);
  if (spp_unpack(spp_bytes, spp_out) != -1) {
    return 12;
  }
  spp_bytes[0] = (uint8_t)(spp_bytes[0] & 0xDFU);

  for (i = 0; i < 6; i = i + 1) {
    tm_data[i] = spp_bytes[i];
  }
  for (i = 6; i < 215; i = i + 1) {
    tm_data[i] = (uint8_t)((i * 37 + 11) & 0xFF);
  }
  tm_in[0] = 0U;
  tm_in[1] = 341U;
  tm_in[2] = 0U;
  tm_in[3] = 0U;
  tm_in[4] = 0U;
  tm_in[5] = 100U;
  tm_in[6] = 0U;
  tm_in[7] = 0U;
  tm_in[8] = 0U;
  tm_in[9] = 3U;
  tm_in[10] = 0U;
  for (i = 0; i < 11; i = i + 1) {
    tm_out[i] = 0U;
  }
  for (i = 0; i < 215; i = i + 1) {
    rx_data[i] = 0U;
  }
  for (i = 0; i < 223; i = i + 1) {
    tm_frame[i] = 0U;
    rx_frame[i] = 0U;
  }
  for (i = 0; i < 259; i = i + 1) {
    cadu[i] = 0U;
  }

  if (tm_pack_frame(tm_in, tm_data, tm_frame) != 0) {
    return 13;
  }
  cadu_tx_i1(tm_frame, cadu);

  /* Inject 16-byte channel burst error into CADU payload (after 4-byte ASM) */
  for (i = 0; i < 16; i = i + 1) {
    cadu[40 + i] = (uint8_t)(cadu[40 + i] ^ (uint8_t)(0xC3U ^ (uint32_t)i));
  }
  errs = cadu_rx_i1(cadu, rx_frame);
  if (errs != 16) {
    return 14;
  }
  if (tm_unpack_frame(rx_frame, tm_out, rx_data) != 0) {
    return 15;
  }
  for (i = 0; i < 223; i = i + 1) {
    if (rx_frame[i] != tm_frame[i]) {
      return 16;
    }
    digest = (digest ^ (uint32_t)rx_frame[i]) * 16777619U;
  }

  /* 6. Negative check: valid CRC-16 FECF with tf_version == 1 must be rejected by cadu_rx_i1 */
  tm_frame[0] = (uint8_t)(tm_frame[0] | 0x40U);
  crc_val = crc16_ccitt(tm_frame, 221);
  tm_frame[221] = (uint8_t)((crc_val >> 8U) & 0xFFU);
  tm_frame[222] = (uint8_t)(crc_val & 0xFFU);
  cadu_tx_i1(tm_frame, cadu);
  if (cadu_rx_i1(cadu, rx_frame) != -1) {
    return 17;
  }

  emit_hex32(digest);
  return 0;
}
