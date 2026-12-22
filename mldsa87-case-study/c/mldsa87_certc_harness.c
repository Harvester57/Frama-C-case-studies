/* fc-certc Translation-Validation & 3-Architecture Certification Harness for
 * Case Study #9: NIST FIPS 204 ML-DSA-87 (k = 8, l = 7, q = 8380417, n = 256,
 * d = 13, tau = 60, gamma1 = 2^19, gamma2 = (q - 1)/32 = 261888, eta = 2,
 * beta = 120, omega = 75).
 *
 * Self-contained single-TU ISO C99 companion aligned with the verified branchless,
 * fail-closed C99 implementations (zero silent clamping, zero silent hint
 * dropping, flattened 1D hint buffer h[2048], zero struct-by-value passing,
 * zero uint64_t*<->uint8_t* pointer casts, zero short-circuit && / || inside
 * if statements, zero signed right-shift UB, and zero-initialized scratch
 * buffers) for clean Eva (--slevel 256) + Rocq CilClightBridge_core +
 * CertifiedEvaChecker + CompCert 3.18 certification across x86_64-linux,
 * aarch64-linux, and riscv64-linux.
 */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

/* Pure scalar helper verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t mldsa87_pk_size_bytes(int32_t k) {
  int32_t poly_bytes = k * 320;
  int32_t total = poly_bytes + 32;
  return total;
}

static const int32_t CERTC_ZETAS_MONT[256] = {
  -4186625,    25847, -2608894,  -518909,   237124,  -777960,  -876248,   466468,
   1826347,  2353451,  -359251, -2091905,  3119733, -2884855,  3111497,  2680103,
   2725464,  1024112, -1079900,  3585928,  -549488, -1119584,  2619752, -2108549,
  -2118186, -3859737, -1399561, -3277672,  1757237,   -19422,  4010497,   280005,
   2706023,    95776,  3077325,  3530437, -1661693, -3592148, -2537516,  3915439,
  -3861115, -3043716,  3574422, -2867647,  3539968,  -300467,  2348700,  -539299,
  -1699267, -1643818,  3505694, -3821735,  3507263, -2140649, -1600420,  3699596,
    811944,   531354,   954230,  3881043,  3900724, -2556880,  2071892, -2797779,
  -3930395, -1528703, -3677745, -3041255, -1452451,  3475950,  2176455, -1585221,
  -1257611,  1939314, -4083598, -1000202, -3190144, -3157330, -3632928,   126922,
   3412210,  -983419,  2147896,  2715295, -2967645, -3693493,  -411027, -2477047,
   -671102, -1228525,   -22981, -1308169,  -381987,  1349076,  1852771, -1430430,
  -3343383,   264944,   508951,  3097992,    44288, -1100098,   904516,  3958618,
  -3724342,    -8578,  1653064, -3249728,  2389356,  -210977,   759969, -1316856,
    189548, -3553272,  3159746, -1851402, -2409325,  -177440,  1315589,  1341330,
   1285669, -1584928,  -812732, -1439742, -3019102, -3881060, -3628969,  3839961,
   2091667,  3407706,  2316500,  3817976, -3342478,  2244091, -2446433, -3562462,
    266997,  2434439, -1235728,  3513181, -3520352, -3759364, -1197226, -3193378,
    900702,  1859098,   909542,   819034,   495491, -1613174,   -43260,  -522500,
   -655327, -3122442,  2031748,  3207046, -3556995,  -525098,  -768622, -3595838,
    342297,   286988, -2437823,  4108315,  3437287, -3342277,  1735879,   203044,
   2842341,  2691481, -2590150,  1265009,  4055324,  1247620,  2486353,  1595974,
  -3767016,  1250494,  2635921, -3548272, -2994039,  1869119,  1903435, -1050970,
  -1333058,  1237275, -3318210, -1430225,  -451100,  1312455,  3306115, -1962642,
  -1279661,  1917081, -2546312, -1374803,  1500165,   777191,  2235880,  3406031,
   -542412, -2831860, -1671176, -1846953, -2584293, -3724270,   594136, -3776993,
  -2013608,  2432395,  2454455,  -164721,  1957272,  3369112,   185531, -1207385,
  -3183426,   162844,  1616392,  3014001,   810149,  1652634, -3694233, -1799107,
  -3038916,  3523897,  3866901,   269760,  2213111,  -975884,  1717735,   472078,
   -426683,  1723600, -1803090,  1910376, -1667432, -1104333,  -260646, -3833893,
  -2939036, -2235985,  -420899, -2286327,   183443,  -976891,  1612842, -3545687,
   -554416,  3919660,   -48306, -1362209,  3937738,  1400424,  -846154,  1976782
};

static void certc_zero_u8(uint8_t *buf, uint32_t len) {
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    buf[i] = 0U;
  }
}

static void certc_zero_u8_x8(uint8_t *buf, uint32_t nblocks8) {
  uint32_t i;
  for (i = 0U; i < nblocks8; i = i + 1U) {
    uint32_t base = i * 8U;
    buf[base] = 0U;
    buf[base + 1U] = 0U;
    buf[base + 2U] = 0U;
    buf[base + 3U] = 0U;
    buf[base + 4U] = 0U;
    buf[base + 5U] = 0U;
    buf[base + 6U] = 0U;
    buf[base + 7U] = 0U;
  }
}

static void certc_zero_i32(int32_t *buf, uint32_t len) {
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    buf[i] = 0;
  }
}

static void certc_secure_zero(uint8_t *buf, uint32_t len) {
  volatile uint8_t *p = (volatile uint8_t *)buf;
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < len; i = i + 1U) {
    p[i] = 0U;
  }
}

static uint8_t certc_ct_memeq(const uint8_t *a, const uint8_t *b, uint32_t len) {
  uint32_t diff = 0U;
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < len; i = i + 1U) {
    diff = diff | (uint32_t)(a[i] ^ b[i]);
  }
  return (uint8_t)((diff - 1U) >> 31U);
}

static int32_t certc_mont_reduce(int64_t a) {
  uint64_t ua = (uint64_t)a;
  uint32_t low = (uint32_t)(ua & 0xFFFFFFFFULL);
  uint32_t u = low * 58728449U;
  uint32_t sign = u >> 31U;
  int64_t t = (int64_t)u - ((int64_t)sign * 4294967296LL);
  int64_t diff = a - (t * 8380417LL);
  int64_t qout = diff / 4294967296LL;
  return (int32_t)qout;
}

static int32_t certc_fqmul(int32_t a, int32_t b) {
  int64_t prod = (int64_t)a * (int64_t)b;
  uint64_t ua = (uint64_t)prod;
  uint32_t low = (uint32_t)(ua & 0xFFFFFFFFULL);
  uint32_t u = low * 58728449U;
  uint32_t sign = u >> 31U;
  int64_t t = (int64_t)u - ((int64_t)sign * 4294967296LL);
  int64_t diff = prod - (t * 8380417LL);
  int64_t qout = diff / 4294967296LL;
  return (int32_t)qout;
}

static int32_t certc_reduce32_i64(int64_t a) {
  uint64_t biased = (uint64_t)(a + 4294967296LL + 4194304LL);
  int64_t t = (int64_t)(biased >> 23U) - 512LL;
  int64_t r = a - (t * 8380417LL);
  return (int32_t)r;
}

static int32_t certc_reduce32(int32_t a) {
  int64_t a64 = (int64_t)a;
  return certc_reduce32_i64(a64);
}

static int32_t certc_caddq(int32_t a) {
  uint32_t neg = ((uint32_t)a) >> 31U;
  int64_t res = (int64_t)a + ((int64_t)neg * 8380417LL);
  return (int32_t)res;
}

static int32_t certc_freeze(int32_t a) {
  int32_t r = certc_reduce32(a);
  int32_t c = certc_caddq(r);
  int64_t diff = 8380416LL - (int64_t)c;
  uint32_t ge = (uint32_t)(((uint64_t)diff) >> 63U);
  int64_t res = (int64_t)c - ((int64_t)ge * 8380417LL);
  return (int32_t)((uint32_t)res % 8380417U);
}

static int32_t certc_power2round(int32_t r, int32_t *r0_out) {
  int32_t rc = certc_freeze(r);
  uint32_t u = (uint32_t)rc + 4095U;
  int32_t r1 = (int32_t)(u >> 13U);
  int32_t r0 = rc - (r1 * 8192);
  *r0_out = r0;
  return r1;
}

static int32_t certc_decompose(int32_t r, int32_t *r0_out) {
  int32_t rc = certc_freeze(r);
  uint32_t a1 = ((uint32_t)rc + 127U) >> 7U;
  uint32_t hi = ((a1 * 1025U) + 2097152U) >> 22U;
  int32_t r1 = (int32_t)(hi & 15U);
  int32_t r0 = rc - (r1 * 523776);
  uint32_t gt = ((uint32_t)(4190208 - r0)) >> 31U;
  r0 = r0 - ((int32_t)gt * 8380417);
  *r0_out = r0;
  return r1;
}

static uint8_t certc_make_hint(int32_t z, int32_t r) {
  int32_t r0 = 0;
  int32_t v0 = 0;
  int32_t r1 = certc_decompose(r, &r0);
  int64_t rz = (int64_t)r + (int64_t)z;
  int32_t sum = certc_freeze(certc_reduce32_i64(rz));
  int32_t v1 = certc_decompose(sum, &v0);
  uint32_t d = (uint32_t)(r1 ^ v1);
  return (uint8_t)((d | (0U - d)) >> 31U);
}

static int32_t certc_use_hint(uint8_t h, int32_t r) {
  int32_t r0 = 0;
  int32_t r1 = certc_decompose(r, &r0);
  if (h != 0U) {
    if (r0 > 0) {
      if (r1 == 15) {
        return 0;
      }
      return r1 + 1;
    }
    if (r1 == 0) {
      return 15;
    }
    return r1 - 1;
  }
  return r1;
}

static void certc_ntt(int32_t a[256]) {
  uint32_t len = 128U;
  uint32_t m = 0U;
  uint32_t start;
  uint32_t j;

  /*@ slevel 0; */
  while (len >= 1U) {
    start = 0U;
    /*@ slevel 0; */
    while (start < 256U) {
      int32_t zeta = 0;
      m = m + 1U;
      if (m < 256U) {
        zeta = CERTC_ZETAS_MONT[m];
      }
      /*@ slevel 0; */
      for (j = start; j < start + len; j = j + 1U) {
        if (j < 256U) {
          uint32_t jl = j + len;
          if (jl < 256U) {
            int32_t t = certc_fqmul(zeta, a[jl]);
            int32_t aj = a[j];
            a[jl] = certc_reduce32_i64((int64_t)aj - (int64_t)t);
            a[j] = certc_reduce32_i64((int64_t)aj + (int64_t)t);
          }
        }
      }
      start = start + (2U * len);
    }
    len = len / 2U;
  }
}

static void certc_invntt(int32_t a[256]) {
  uint32_t len = 1U;
  uint32_t m = 256U;
  uint32_t start;
  uint32_t j;

  /*@ slevel 0; */
  while (len < 256U) {
    start = 0U;
    /*@ slevel 0; */
    while (start < 256U) {
      int32_t zeta = 0;
      if (m > 0U) {
        m = m - 1U;
      }
      if (m < 256U) {
        zeta = 0 - CERTC_ZETAS_MONT[m];
      }
      /*@ slevel 0; */
      for (j = start; j < start + len; j = j + 1U) {
        if (j < 256U) {
          uint32_t jl = j + len;
          if (jl < 256U) {
            int32_t t = a[j];
            int32_t ajl = a[jl];
            int32_t diff = certc_reduce32_i64((int64_t)t - (int64_t)ajl);
            a[j] = certc_reduce32_i64((int64_t)t + (int64_t)ajl);
            a[jl] = certc_fqmul(zeta, diff);
          }
        }
      }
      start = start + (2U * len);
    }
    len = len * 2U;
  }
  /*@ slevel 0; */
  for (j = 0U; j < 256U; j = j + 1U) {
    a[j] = certc_fqmul(a[j], 16382);
  }
}

static void certc_poly_pointwise_mul(int32_t c[256], const int32_t a[256],
                                     const int32_t b[256]) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < 256U; i = i + 1U) {
    int32_t p = certc_fqmul(a[i], b[i]);
    c[i] = certc_fqmul(p, 2365951);
  }
}

static void certc_pack_t1(uint8_t out[320], const int32_t a[256]) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < 64U; i = i + 1U) {
    uint32_t a0 = (uint32_t)a[4U * i] & 0x3FFU;
    uint32_t a1 = (uint32_t)a[4U * i + 1U] & 0x3FFU;
    uint32_t a2 = (uint32_t)a[4U * i + 2U] & 0x3FFU;
    uint32_t a3 = (uint32_t)a[4U * i + 3U] & 0x3FFU;
    out[5U * i] = (uint8_t)(a0 & 0xFFU);
    out[5U * i + 1U] = (uint8_t)((a0 >> 8U) | ((a1 & 0x3FU) << 2U));
    out[5U * i + 2U] = (uint8_t)((a1 >> 6U) | ((a2 & 0x0FU) << 4U));
    out[5U * i + 3U] = (uint8_t)((a2 >> 4U) | ((a3 & 0x03U) << 6U));
    out[5U * i + 4U] = (uint8_t)((a3 >> 2U) & 0xFFU);
  }
}

static void certc_unpack_t1(int32_t a[256], const uint8_t in[320]) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < 64U; i = i + 1U) {
    uint32_t b0 = (uint32_t)in[5U * i];
    uint32_t b1 = (uint32_t)in[5U * i + 1U];
    uint32_t b2 = (uint32_t)in[5U * i + 2U];
    uint32_t b3 = (uint32_t)in[5U * i + 3U];
    uint32_t b4 = (uint32_t)in[5U * i + 4U];
    a[4U * i] = (int32_t)((b0 | (b1 << 8U)) & 0x3FFU);
    a[4U * i + 1U] = (int32_t)(((b1 >> 2U) | (b2 << 6U)) & 0x3FFU);
    a[4U * i + 2U] = (int32_t)(((b2 >> 4U) | (b3 << 4U)) & 0x3FFU);
    a[4U * i + 3U] = (int32_t)(((b3 >> 6U) | (b4 << 2U)) & 0x3FFU);
  }
}

static void certc_pack_t0(uint8_t out[416], const int32_t a[256]) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < 32U; i = i + 1U) {
    uint32_t t0 = (uint32_t)(4096 - a[8U * i]) & 0x1FFFU;
    uint32_t t1 = (uint32_t)(4096 - a[8U * i + 1U]) & 0x1FFFU;
    uint32_t t2 = (uint32_t)(4096 - a[8U * i + 2U]) & 0x1FFFU;
    uint32_t t3 = (uint32_t)(4096 - a[8U * i + 3U]) & 0x1FFFU;
    uint32_t t4 = (uint32_t)(4096 - a[8U * i + 4U]) & 0x1FFFU;
    uint32_t t5 = (uint32_t)(4096 - a[8U * i + 5U]) & 0x1FFFU;
    uint32_t t6 = (uint32_t)(4096 - a[8U * i + 6U]) & 0x1FFFU;
    uint32_t t7 = (uint32_t)(4096 - a[8U * i + 7U]) & 0x1FFFU;
    out[13U * i] = (uint8_t)(t0 & 0xFFU);
    out[13U * i + 1U] = (uint8_t)((t0 >> 8U) | ((t1 & 0x07U) << 5U));
    out[13U * i + 2U] = (uint8_t)((t1 >> 3U) & 0xFFU);
    out[13U * i + 3U] = (uint8_t)((t1 >> 11U) | ((t2 & 0x3FU) << 2U));
    out[13U * i + 4U] = (uint8_t)((t2 >> 6U) | ((t3 & 0x01U) << 7U));
    out[13U * i + 5U] = (uint8_t)((t3 >> 1U) & 0xFFU);
    out[13U * i + 6U] = (uint8_t)((t3 >> 9U) | ((t4 & 0x0FU) << 4U));
    out[13U * i + 7U] = (uint8_t)((t4 >> 4U) & 0xFFU);
    out[13U * i + 8U] = (uint8_t)((t4 >> 12U) | ((t5 & 0x7FU) << 1U));
    out[13U * i + 9U] = (uint8_t)((t5 >> 7U) | ((t6 & 0x03U) << 6U));
    out[13U * i + 10U] = (uint8_t)((t6 >> 2U) & 0xFFU);
    out[13U * i + 11U] = (uint8_t)((t6 >> 10U) | ((t7 & 0x1FU) << 3U));
    out[13U * i + 12U] = (uint8_t)((t7 >> 5U) & 0xFFU);
  }
}

static void certc_unpack_t0(int32_t a[256], const uint8_t in[416]) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < 32U; i = i + 1U) {
    uint32_t b0 = (uint32_t)in[13U * i];
    uint32_t b1 = (uint32_t)in[13U * i + 1U];
    uint32_t b2 = (uint32_t)in[13U * i + 2U];
    uint32_t b3 = (uint32_t)in[13U * i + 3U];
    uint32_t b4 = (uint32_t)in[13U * i + 4U];
    uint32_t b5 = (uint32_t)in[13U * i + 5U];
    uint32_t b6 = (uint32_t)in[13U * i + 6U];
    uint32_t b7 = (uint32_t)in[13U * i + 7U];
    uint32_t b8 = (uint32_t)in[13U * i + 8U];
    uint32_t b9 = (uint32_t)in[13U * i + 9U];
    uint32_t b10 = (uint32_t)in[13U * i + 10U];
    uint32_t b11 = (uint32_t)in[13U * i + 11U];
    uint32_t b12 = (uint32_t)in[13U * i + 12U];
    a[8U * i] = 4096 - (int32_t)((b0 | (b1 << 8U)) & 0x1FFFU);
    a[8U * i + 1U] = 4096 - (int32_t)(((b1 >> 5U) | (b2 << 3U) | (b3 << 11U)) & 0x1FFFU);
    a[8U * i + 2U] = 4096 - (int32_t)(((b3 >> 2U) | (b4 << 6U)) & 0x1FFFU);
    a[8U * i + 3U] = 4096 - (int32_t)(((b4 >> 7U) | (b5 << 1U) | (b6 << 9U)) & 0x1FFFU);
    a[8U * i + 4U] = 4096 - (int32_t)(((b6 >> 4U) | (b7 << 4U) | (b8 << 12U)) & 0x1FFFU);
    a[8U * i + 5U] = 4096 - (int32_t)(((b8 >> 1U) | (b9 << 7U)) & 0x1FFFU);
    a[8U * i + 6U] = 4096 - (int32_t)(((b9 >> 6U) | (b10 << 2U) | (b11 << 10U)) & 0x1FFFU);
    a[8U * i + 7U] = 4096 - (int32_t)(((b11 >> 3U) | (b12 << 5U)) & 0x1FFFU);
  }
}

static void certc_pack_eta2(uint8_t out[96], const int32_t a[256]) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < 32U; i = i + 1U) {
    uint32_t t0 = (uint32_t)(2 - a[8U * i]) & 7U;
    uint32_t t1 = (uint32_t)(2 - a[8U * i + 1U]) & 7U;
    uint32_t t2 = (uint32_t)(2 - a[8U * i + 2U]) & 7U;
    uint32_t t3 = (uint32_t)(2 - a[8U * i + 3U]) & 7U;
    uint32_t t4 = (uint32_t)(2 - a[8U * i + 4U]) & 7U;
    uint32_t t5 = (uint32_t)(2 - a[8U * i + 5U]) & 7U;
    uint32_t t6 = (uint32_t)(2 - a[8U * i + 6U]) & 7U;
    uint32_t t7 = (uint32_t)(2 - a[8U * i + 7U]) & 7U;
    out[3U * i] = (uint8_t)((t0) | (t1 << 3U) | ((t2 & 3U) << 6U));
    out[3U * i + 1U] = (uint8_t)((t2 >> 2U) | (t3 << 1U) | (t4 << 4U) | ((t5 & 1U) << 7U));
    out[3U * i + 2U] = (uint8_t)((t5 >> 1U) | (t6 << 2U) | (t7 << 5U));
  }
}

static int32_t certc_unpack_eta2_strict(int32_t a[256], const uint8_t in[96]) {
  uint32_t i;
  uint32_t invalid = 0U;
  /*@ slevel 0; */
  for (i = 0U; i < 32U; i = i + 1U) {
    uint32_t b0 = (uint32_t)in[3U * i];
    uint32_t b1 = (uint32_t)in[3U * i + 1U];
    uint32_t b2 = (uint32_t)in[3U * i + 2U];
    uint32_t v0 = b0 & 7U;
    uint32_t v1 = (b0 >> 3U) & 7U;
    uint32_t v2 = ((b0 >> 6U) | (b1 << 2U)) & 7U;
    uint32_t v3 = (b1 >> 1U) & 7U;
    uint32_t v4 = (b1 >> 4U) & 7U;
    uint32_t v5 = ((b1 >> 7U) | (b2 << 1U)) & 7U;
    uint32_t v6 = (b2 >> 2U) & 7U;
    uint32_t v7 = (b2 >> 5U) & 7U;
    /* Branchless check over v_j in [0, 7]: v_j > 4 <==> (v_j + 3) >> 3 == 1 */
    invalid = invalid | ((v0 + 3U) >> 3U) | ((v1 + 3U) >> 3U) |
              ((v2 + 3U) >> 3U) | ((v3 + 3U) >> 3U) |
              ((v4 + 3U) >> 3U) | ((v5 + 3U) >> 3U) |
              ((v6 + 3U) >> 3U) | ((v7 + 3U) >> 3U);
    a[8U * i] = 2 - (int32_t)v0;
    a[8U * i + 1U] = 2 - (int32_t)v1;
    a[8U * i + 2U] = 2 - (int32_t)v2;
    a[8U * i + 3U] = 2 - (int32_t)v3;
    a[8U * i + 4U] = 2 - (int32_t)v4;
    a[8U * i + 5U] = 2 - (int32_t)v5;
    a[8U * i + 6U] = 2 - (int32_t)v6;
    a[8U * i + 7U] = 2 - (int32_t)v7;
  }
  return 0 - (int32_t)invalid;
}

static void certc_pack_w1(uint8_t out[128], const int32_t a[256]) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < 128U; i = i + 1U) {
    uint32_t lo = (uint32_t)a[2U * i] & 0x0FU;
    uint32_t hi = (uint32_t)a[2U * i + 1U] & 0x0FU;
    out[i] = (uint8_t)(lo | (hi << 4U));
  }
}

static void certc_unpack_w1(int32_t a[256], const uint8_t in[128]) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < 128U; i = i + 1U) {
    uint32_t b = (uint32_t)in[i];
    a[2U * i] = (int32_t)(b & 0x0FU);
    a[2U * i + 1U] = (int32_t)((b >> 4U) & 0x0FU);
  }
}

static void certc_pack_z20(uint8_t out[640], const int32_t a[256]) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < 128U; i = i + 1U) {
    uint32_t t0 = (uint32_t)(524288 - a[2U * i]) & 0xFFFFFU;
    uint32_t t1 = (uint32_t)(524288 - a[2U * i + 1U]) & 0xFFFFFU;
    out[5U * i] = (uint8_t)(t0 & 0xFFU);
    out[5U * i + 1U] = (uint8_t)((t0 >> 8U) & 0xFFU);
    out[5U * i + 2U] = (uint8_t)(((t0 >> 16U) & 0x0FU) | ((t1 & 0x0FU) << 4U));
    out[5U * i + 3U] = (uint8_t)((t1 >> 4U) & 0xFFU);
    out[5U * i + 4U] = (uint8_t)((t1 >> 12U) & 0xFFU);
  }
}

static void certc_unpack_z20(int32_t a[256], const uint8_t in[640]) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < 128U; i = i + 1U) {
    uint32_t b0 = (uint32_t)in[5U * i];
    uint32_t b1 = (uint32_t)in[5U * i + 1U];
    uint32_t b2 = (uint32_t)in[5U * i + 2U];
    uint32_t b3 = (uint32_t)in[5U * i + 3U];
    uint32_t b4 = (uint32_t)in[5U * i + 4U];
    uint32_t v0 = b0 | (b1 << 8U) | ((b2 & 0x0FU) << 16U);
    uint32_t v1 = (b2 >> 4U) | (b3 << 4U) | (b4 << 12U);
    a[2U * i] = 524288 - (int32_t)v0;
    a[2U * i + 1U] = 524288 - (int32_t)v1;
  }
}

static int32_t certc_pack_hint(uint8_t out[83], const uint8_t h[2048]) {
  uint32_t idx = 0U;
  uint32_t i;
  uint32_t j;
  certc_zero_u8(out, 83U);
  /*@ slevel 0; */
  for (i = 0U; i < 8U; i = i + 1U) {
    /*@ slevel 0; */
    for (j = 0U; j < 256U; j = j + 1U) {
      if (h[(i * 256U) + j] != 0U) {
        if (idx >= 75U) {
          return -1;
        }
        out[idx] = (uint8_t)j;
        idx = idx + 1U;
      }
    }
    out[75U + i] = (uint8_t)idx;
  }
  return 0;
}

static int32_t certc_unpack_hint_strict(uint8_t h[2048], const uint8_t in[83]) {
  uint32_t idx = 0U;
  uint32_t i;
  uint32_t j;
  certc_zero_u8_x8(h, 256U);
  /*@ slevel 0; */
  for (i = 0U; i < 8U; i = i + 1U) {
    uint32_t limit = (uint32_t)in[75U + i];
    uint32_t first = idx;
    if (limit < idx) {
      return -1;
    }
    if (limit > 75U) {
      return -1;
    }
    /*@ slevel 0; */
    while (idx < limit) {
      uint32_t pos = (uint32_t)in[idx];
      if (idx > first) {
        uint32_t prev = (uint32_t)in[idx - 1U];
        if (prev >= pos) {
          return -1;
        }
      }
      h[(i * 256U) + pos] = 1U;
      idx = idx + 1U;
    }
  }
  /*@ slevel 0; */
  for (j = idx; j < 75U; j = j + 1U) {
    if (in[j] != 0U) {
      return -1;
    }
  }
  return 0;
}

static uint32_t fnv1a_bytes(uint32_t h, const uint8_t *buf, uint32_t len) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < len; i = i + 1U) {
    h = (h ^ (uint32_t)buf[i]) * 16777619U;
  }
  return h;
}

static uint32_t fnv1a_i32(uint32_t h, const int32_t *buf, uint32_t len) {
  uint32_t i;
  /*@ slevel 0; */
  for (i = 0U; i < len; i = i + 1U) {
    uint32_t u = (uint32_t)buf[i];
    h = (h ^ (u & 0xFFU)) * 16777619U;
    h = (h ^ ((u >> 8U) & 0xFFU)) * 16777619U;
    h = (h ^ ((u >> 16U) & 0xFFU)) * 16777619U;
    h = (h ^ ((u >> 24U) & 0xFFU)) * 16777619U;
  }
  return h;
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
  int32_t poly_a[256];
  int32_t poly_b[256];
  int32_t poly_a_orig[256];
  int32_t poly_prod[256];
  int32_t poly_t1[256];
  int32_t poly_t0[256];
  int32_t poly_eta[256];
  int32_t poly_w1[256];
  int32_t poly_z[256];
  int32_t poly_dec[256];
  uint8_t buf_t1[320];
  uint8_t buf_t0[416];
  uint8_t buf_eta[96];
  uint8_t buf_w1[128];
  uint8_t buf_z[640];
  uint8_t hint_in[2048];
  uint8_t hint_out[2048];
  uint8_t buf_hint[83];
  uint8_t ct_a[32];
  uint8_t ct_b[32];
  uint32_t digest = 2166136261U;
  uint32_t i;
  uint32_t k;
  int32_t pk_sz;

  certc_zero_i32(poly_a, 256U);
  certc_zero_i32(poly_b, 256U);
  certc_zero_i32(poly_a_orig, 256U);
  certc_zero_i32(poly_prod, 256U);
  certc_zero_i32(poly_t1, 256U);
  certc_zero_i32(poly_t0, 256U);
  certc_zero_i32(poly_eta, 256U);
  certc_zero_i32(poly_w1, 256U);
  certc_zero_i32(poly_z, 256U);
  certc_zero_i32(poly_dec, 256U);
  certc_zero_u8_x8(buf_t1, 40U);
  certc_zero_u8_x8(buf_t0, 52U);
  certc_zero_u8(buf_eta, 96U);
  certc_zero_u8(buf_w1, 128U);
  certc_zero_u8_x8(buf_z, 80U);
  certc_zero_u8_x8(hint_in, 256U);
  certc_zero_u8_x8(hint_out, 256U);
  certc_zero_u8(buf_hint, 83U);
  certc_zero_u8(ct_a, 32U);
  certc_zero_u8(ct_b, 32U);

  /* 1. Pure scalar helper check */
  pk_sz = mldsa87_pk_size_bytes(8);
  if (pk_sz != 2592) {
    return 1;
  }

  /* 2. Montgomery reduce, reduce32, freeze, power2round, decompose, make/use hint */
  /*@ slevel 0; */
  for (i = 0U; i < 256U; i = i + 1U) {
    int32_t x = (int32_t)(((i * 32749U) + 17U) % 8380417U);
    int32_t xm = certc_fqmul(x, 4193792);
    int32_t xf = certc_freeze(xm);
    int32_t p0 = 0;
    int32_t p1 = certc_power2round(x, &p0);
    int32_t d0 = 0;
    int32_t d1 = certc_decompose(x, &d0);
    int32_t z_off = (int32_t)((i * 1993U) % 500000U) - 250000;
    uint8_t hbit = certc_make_hint(z_off, x);
    int32_t rec_hi = certc_use_hint(hbit, x);
    int32_t sum_mod = certc_freeze(certc_reduce32_i64((int64_t)x + (int64_t)z_off));
    int32_t exp_d0 = 0;
    int32_t exp_hi = certc_decompose(sum_mod, &exp_d0);
    if (xf != x) {
      return 2;
    }
    if ((p1 * 8192) + p0 != x) {
      return 3;
    }
    if (rec_hi != exp_hi) {
      return 4;
    }
    poly_a[i] = x;
    poly_a_orig[i] = x;
    poly_b[i] = 0;
    poly_t1[i] = p1;
    poly_t0[i] = p0;
    poly_w1[i] = d1;
    poly_eta[i] = (int32_t)(i % 5U) - 2;
    poly_z[i] = (int32_t)(((i * 4001U) % 1048000U)) - 524000;
  }

  /* Decompose corner case check at r = q - 1 (must yield r1 = 0, r0 = -1) */
  {
    int32_t c0 = 0;
    int32_t c1 = certc_decompose(8380416, &c0);
    if (c1 != 0) {
      return 5;
    }
    if (c0 != -1) {
      return 6;
    }
  }

  /* poly_b = 1 + 2*X */
  poly_b[0] = 1;
  poly_b[1] = 2;

  /* 3. NTT / InvNTT round-trip */
  certc_ntt(poly_a);
  certc_invntt(poly_a);
  /*@ slevel 0; */
  for (i = 0U; i < 256U; i = i + 1U) {
    poly_a[i] = certc_freeze(poly_a[i]);
    if (poly_a[i] != poly_a_orig[i]) {
      return 7;
    }
  }

  /* 4. Pointwise multiplication via NTT(a) o NTT(1 + 2*X) mod (X^256 + 1) */
  certc_ntt(poly_a);
  certc_ntt(poly_b);
  certc_poly_pointwise_mul(poly_prod, poly_a, poly_b);
  certc_invntt(poly_prod);
  /*@ slevel 0; */
  for (i = 0U; i < 256U; i = i + 1U) {
    int64_t expected;
    int32_t got = certc_freeze(poly_prod[i]);
    if (i == 0U) {
      expected = (int64_t)poly_a_orig[0] - (2LL * (int64_t)poly_a_orig[255]);
    } else {
      expected = (int64_t)poly_a_orig[i] + (2LL * (int64_t)poly_a_orig[i - 1U]);
    }
    if (got != certc_freeze(certc_reduce32_i64(expected))) {
      return 8;
    }
    poly_prod[i] = got;
  }
  digest = fnv1a_i32(digest, poly_prod, 256U);

  /* 5. Pack / unpack t1 (10-bit), t0 (13-bit), eta2 (3-bit strict), w1 (4-bit), z20 (20-bit) */
  certc_pack_t1(buf_t1, poly_t1);
  certc_unpack_t1(poly_dec, buf_t1);
  /*@ slevel 0; */
  for (i = 0U; i < 256U; i = i + 1U) {
    if (poly_dec[i] != poly_t1[i]) {
      return 9;
    }
  }
  digest = fnv1a_bytes(digest, buf_t1, 320U);

  certc_pack_t0(buf_t0, poly_t0);
  certc_unpack_t0(poly_dec, buf_t0);
  /*@ slevel 0; */
  for (i = 0U; i < 256U; i = i + 1U) {
    if (poly_dec[i] != poly_t0[i]) {
      return 10;
    }
  }
  digest = fnv1a_bytes(digest, buf_t0, 416U);

  certc_pack_eta2(buf_eta, poly_eta);
  if (certc_unpack_eta2_strict(poly_dec, buf_eta) != 0) {
    return 11;
  }
  /*@ slevel 0; */
  for (i = 0U; i < 256U; i = i + 1U) {
    if (poly_dec[i] != poly_eta[i]) {
      return 12;
    }
  }
  digest = fnv1a_bytes(digest, buf_eta, 96U);
  /* Corrupt first 3-bit code to 5 (> 2*eta=4) and verify strict rejection */
  buf_eta[0] = (uint8_t)((buf_eta[0] & 0xF8U) | 5U);
  if (certc_unpack_eta2_strict(poly_dec, buf_eta) != -1) {
    return 13;
  }

  certc_pack_w1(buf_w1, poly_w1);
  certc_unpack_w1(poly_dec, buf_w1);
  /*@ slevel 0; */
  for (i = 0U; i < 256U; i = i + 1U) {
    if (poly_dec[i] != poly_w1[i]) {
      return 14;
    }
  }
  digest = fnv1a_bytes(digest, buf_w1, 128U);

  certc_pack_z20(buf_z, poly_z);
  certc_unpack_z20(poly_dec, buf_z);
  /*@ slevel 0; */
  for (i = 0U; i < 256U; i = i + 1U) {
    if (poly_dec[i] != poly_z[i]) {
      return 15;
    }
  }
  digest = fnv1a_bytes(digest, buf_z, 640U);

  /* 6. Hint pack / strict unpack round-trip + malformed hint & overflow rejection */
  hint_in[3] = 1U;
  hint_in[19] = 1U;
  hint_in[(3U * 256U) + 120U] = 1U;
  hint_in[(7U * 256U) + 255U] = 1U;
  if (certc_pack_hint(buf_hint, hint_in) != 0) {
    return 23;
  }
  if (certc_unpack_hint_strict(hint_out, buf_hint) != 0) {
    return 16;
  }
  /*@ slevel 0; */
  for (k = 0U; k < 2048U; k = k + 1U) {
    if (hint_out[k] != hint_in[k]) {
      return 17;
    }
  }
  digest = fnv1a_bytes(digest, buf_hint, 83U);
  /* Corrupt hint to non-strictly-increasing indices [19, 19] and verify rejection */
  buf_hint[0] = 19U;
  buf_hint[1] = 19U;
  if (certc_unpack_hint_strict(hint_out, buf_hint) != -1) {
    return 18;
  }
  /* Verify certc_pack_hint fails closed when > 75 hints are set */
  /*@ slevel 0; */
  for (k = 0U; k < 76U; k = k + 1U) {
    hint_in[k] = 1U;
  }
  if (certc_pack_hint(buf_hint, hint_in) != -1) {
    return 24;
  }

  /* 7. Branchless ct_memeq and secure_zero */
  /*@ slevel 0; */
  for (i = 0U; i < 32U; i = i + 1U) {
    ct_a[i] = (uint8_t)(0xA0U + i);
    ct_b[i] = (uint8_t)(0xA0U + i);
  }
  if (certc_ct_memeq(ct_a, ct_b, 32U) != 1U) {
    return 19;
  }
  ct_b[31] = (uint8_t)(ct_b[31] ^ 1U);
  if (certc_ct_memeq(ct_a, ct_b, 32U) != 0U) {
    return 20;
  }
  digest = fnv1a_bytes(digest, ct_a, 32U);
  certc_secure_zero(ct_a, 32U);
  /*@ slevel 0; */
  for (i = 0U; i < 32U; i = i + 1U) {
    if (ct_a[i] != 0U) {
      return 21;
    }
  }

  if (digest != 0x2d8f329dU) {
    return 22;
  }
  emit_hex32(digest);
  return 0;
}
