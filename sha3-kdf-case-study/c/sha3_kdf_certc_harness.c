/* fc-certc Translation-Validation & 3-Architecture Certification Harness for
 * Case Study #3: CNSA 2.0 SHA-3 / SHAKE (FIPS 202), SHA-384 (FIPS 180-4),
 * HMAC-SHA-384 (FIPS 198-1 / RFC 2104), and HKDF-SHA-384 (RFC 5869).
 *
 * Self-contained single-TU ISO C99 companion with ZERO struct-by-value passing,
 * ZERO uint64_t*<->uint8_t* pointer casts, ZERO short-circuit && / || inside
 * if statements, and zero-initialized scratch buffers for clean Eva (--slevel 256)
 * + Rocq CilClightBridge_core + CertifiedEvaChecker + CompCert 3.18 certification
 * across x86_64-linux, aarch64-linux, and riscv64-linux.
 */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

/* Pure scalar helper verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t sha3_kdf_capacity_bits(int32_t rate_bytes) {
  int32_t rate_bits = rate_bytes * 8;
  int32_t capacity = 1600 - rate_bits;
  return capacity;
}

static const uint64_t CERTC_KECCAK_RC[24] = {
  0x0000000000000001ULL, 0x0000000000008082ULL,
  0x800000000000808aULL, 0x8000000080008000ULL,
  0x000000000000808bULL, 0x0000000080000001ULL,
  0x8000000080008081ULL, 0x8000000000008009ULL,
  0x000000000000008aULL, 0x0000000000000088ULL,
  0x0000000080008009ULL, 0x000000008000000aULL,
  0x000000008000808bULL, 0x800000000000008bULL,
  0x8000000000008089ULL, 0x8000000000008003ULL,
  0x8000000000008002ULL, 0x8000000000000080ULL,
  0x000000000000800aULL, 0x800000008000000aULL,
  0x8000000080008081ULL, 0x8000000000008080ULL,
  0x0000000080000001ULL, 0x8000000080008008ULL
};

static const uint32_t CERTC_KECCAK_RHO[24] = {
  1U, 3U, 6U, 10U, 15U, 21U, 28U, 36U,
  45U, 55U, 2U, 14U, 27U, 41U, 56U, 8U,
  25U, 43U, 62U, 18U, 39U, 61U, 20U, 44U
};

static const uint32_t CERTC_KECCAK_PI[24] = {
  10U, 7U, 11U, 17U, 18U, 3U, 5U, 16U,
  8U, 21U, 24U, 4U, 15U, 23U, 19U, 13U,
  12U, 2U, 20U, 14U, 22U, 9U, 6U, 1U
};

static const uint64_t CERTC_SHA384_H0[8] = {
  0xcbbb9d5dc1059ed8ULL, 0x629a292a367cd507ULL,
  0x9159015a3070dd17ULL, 0x152fecd8f70e5939ULL,
  0x67332667ffc00b31ULL, 0x8eb44a8768581511ULL,
  0xdb0c2e0d64f98fa7ULL, 0x47b5481dbefa4fa4ULL
};

static const uint64_t CERTC_SHA384_K[80] = {
  0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL,
  0xb5c0fbcfec4d3b2fULL, 0xe9b5dba58189dbbcULL,
  0x3956c25bf348b538ULL, 0x59f111f1b605d019ULL,
  0x923f82a4af194f9bULL, 0xab1c5ed5da6d8118ULL,
  0xd807aa98a3030242ULL, 0x12835b0145706fbeULL,
  0x243185be4ee4b28cULL, 0x550c7dc3d5ffb4e2ULL,
  0x72be5d74f27b896fULL, 0x80deb1fe3b1696b1ULL,
  0x9bdc06a725c71235ULL, 0xc19bf174cf692694ULL,
  0xe49b69c19ef14ad2ULL, 0xefbe4786384f25e3ULL,
  0x0fc19dc68b8cd5b5ULL, 0x240ca1cc77ac9c65ULL,
  0x2de92c6f592b0275ULL, 0x4a7484aa6ea6e483ULL,
  0x5cb0a9dcbd41fbd4ULL, 0x76f988da831153b5ULL,
  0x983e5152ee66dfabULL, 0xa831c66d2db43210ULL,
  0xb00327c898fb213fULL, 0xbf597fc7beef0ee4ULL,
  0xc6e00bf33da88fc2ULL, 0xd5a79147930aa725ULL,
  0x06ca6351e003826fULL, 0x142929670a0e6e70ULL,
  0x27b70a8546d22ffcULL, 0x2e1b21385c26c926ULL,
  0x4d2c6dfc5ac42aedULL, 0x53380d139d95b3dfULL,
  0x650a73548baf63deULL, 0x766a0abb3c77b2a8ULL,
  0x81c2c92e47edaee6ULL, 0x92722c851482353bULL,
  0xa2bfe8a14cf10364ULL, 0xa81a664bbc423001ULL,
  0xc24b8b70d0f89791ULL, 0xc76c51a30654be30ULL,
  0xd192e819d6ef5218ULL, 0xd69906245565a910ULL,
  0xf40e35855771202aULL, 0x106aa07032bbd1b8ULL,
  0x19a4c116b8d2d0c8ULL, 0x1e376c085141ab53ULL,
  0x2748774cdf8eeb99ULL, 0x34b0bcb5e19b48a8ULL,
  0x391c0cb3c5c95a63ULL, 0x4ed8aa4ae3418acbULL,
  0x5b9cca4f7763e373ULL, 0x682e6ff3d6b2b8a3ULL,
  0x748f82ee5defb2fcULL, 0x78a5636f43172f60ULL,
  0x84c87814a1f0ab72ULL, 0x8cc702081a6439ecULL,
  0x90befffa23631e28ULL, 0xa4506cebde82bde9ULL,
  0xbef9a3f7b2c67915ULL, 0xc67178f2e372532bULL,
  0xca273eceea26619cULL, 0xd186b8c721c0c207ULL,
  0xeada7dd6cde0eb1eULL, 0xf57d4f7fee6ed178ULL,
  0x06f067aa72176fbaULL, 0x0a637dc5a2c898a6ULL,
  0x113f9804bef90daeULL, 0x1b710b35131c471bULL,
  0x28db77f523047d84ULL, 0x32caab7b40c72493ULL,
  0x3c9ebe0a15c9bebcULL, 0x431d67c49c100d4cULL,
  0x4cc5d4becb3e42b6ULL, 0x597f299cfc657e2aULL,
  0x5fcb6fab3ad6faecULL, 0x6c44198c4a475817ULL
};

static uint64_t rotl64(uint64_t x, uint32_t r) {
  return (x << r) | (x >> (64U - r));
}

static uint64_t rotr64(uint64_t x, uint32_t r) {
  return (x >> r) | (x << (64U - r));
}

static void zero_bytes(uint8_t *buf, uint32_t len) {
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    buf[i] = 0U;
  }
}

static void certc_secure_zero(uint8_t *buf, uint32_t len) {
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    buf[i] = 0U;
  }
}

static uint32_t certc_ct_memeq(const uint8_t *a, const uint8_t *b, uint32_t len) {
  uint32_t diff = 0U;
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    diff = diff | (uint32_t)(a[i] ^ b[i]);
  }
  if (diff == 0U) {
    return 1U;
  }
  return 0U;
}

static void certc_keccak_f1600(uint64_t lanes[25]) {
  uint64_t bc[5];
  uint64_t t;
  uint32_t round;
  uint32_t i;
  uint32_t row;

  for (i = 0U; i < 5U; i = i + 1U) {
    bc[i] = 0ULL;
  }

  /*@ slevel 0; */
  for (round = 0U; round < 24U; round = round + 1U) {
    /* Theta */
    for (i = 0U; i < 5U; i = i + 1U) {
      bc[i] = lanes[i] ^ lanes[i + 5U] ^ lanes[i + 10U] ^ lanes[i + 15U] ^ lanes[i + 20U];
    }
    for (i = 0U; i < 5U; i = i + 1U) {
      uint32_t prev = (i + 4U) % 5U;
      uint32_t next = (i + 1U) % 5U;
      t = bc[prev] ^ rotl64(bc[next], 1U);
      for (row = 0U; row < 5U; row = row + 1U) {
        uint32_t idx = row * 5U + i;
        lanes[idx] = lanes[idx] ^ t;
      }
    }

    /* Rho + Pi */
    t = lanes[1];
    for (i = 0U; i < 24U; i = i + 1U) {
      uint32_t target = CERTC_KECCAK_PI[i];
      uint32_t rho = CERTC_KECCAK_RHO[i];
      if (target < 25U) {
        if (rho >= 1U) {
          if (rho <= 62U) {
            uint64_t tmp = lanes[target];
            lanes[target] = rotl64(t, rho);
            t = tmp;
          }
        }
      }
    }

    /* Chi */
    for (row = 0U; row < 5U; row = row + 1U) {
      uint32_t base = row * 5U;
      for (i = 0U; i < 5U; i = i + 1U) {
        bc[i] = lanes[base + i];
      }
      for (i = 0U; i < 5U; i = i + 1U) {
        uint32_t i1 = (i + 1U) % 5U;
        uint32_t i2 = (i + 2U) % 5U;
        lanes[base + i] = bc[i] ^ ((~bc[i1]) & bc[i2]);
      }
    }

    /* Iota */
    lanes[0] = lanes[0] ^ CERTC_KECCAK_RC[round];
  }
}

static void certc_keccak_sponge(uint32_t rate, uint8_t ds,
                                const uint8_t *msg, uint32_t msg_len,
                                uint8_t *out, uint32_t out_len) {
  uint64_t lanes[25];
  uint32_t i;
  uint32_t pos = 0U;
  uint32_t lane_idx;
  uint32_t shift;

  for (i = 0U; i < 25U; i = i + 1U) {
    lanes[i] = 0ULL;
  }

  for (i = 0U; i < msg_len; i = i + 1U) {
    lane_idx = pos / 8U;
    shift = 8U * (pos % 8U);
    if (lane_idx < 25U) {
      lanes[lane_idx] = lanes[lane_idx] ^ ((uint64_t)msg[i] << shift);
    }
    pos = pos + 1U;
    if (pos >= rate) {
      certc_keccak_f1600(lanes);
      pos = 0U;
    }
  }

  lane_idx = pos / 8U;
  shift = 8U * (pos % 8U);
  if (lane_idx < 25U) {
    lanes[lane_idx] = lanes[lane_idx] ^ ((uint64_t)ds << shift);
  }

  lane_idx = (rate - 1U) / 8U;
  shift = 8U * ((rate - 1U) % 8U);
  if (lane_idx < 25U) {
    lanes[lane_idx] = lanes[lane_idx] ^ (0x80ULL << shift);
  }

  certc_keccak_f1600(lanes);

  pos = 0U;
  for (i = 0U; i < out_len; i = i + 1U) {
    if (pos >= rate) {
      certc_keccak_f1600(lanes);
      pos = 0U;
    }
    lane_idx = pos / 8U;
    shift = 8U * (pos % 8U);
    if (lane_idx < 25U) {
      out[i] = (uint8_t)((lanes[lane_idx] >> shift) & 0xFFULL);
    }
    pos = pos + 1U;
  }
}

static uint64_t load_be64(const uint8_t *b) {
  uint64_t v = ((uint64_t)b[0] << 56U)
             | ((uint64_t)b[1] << 48U)
             | ((uint64_t)b[2] << 40U)
             | ((uint64_t)b[3] << 32U)
             | ((uint64_t)b[4] << 24U)
             | ((uint64_t)b[5] << 16U)
             | ((uint64_t)b[6] << 8U)
             | ((uint64_t)b[7]);
  return v;
}

static void store_be64(uint8_t *b, uint64_t v) {
  b[0] = (uint8_t)((v >> 56U) & 0xFFULL);
  b[1] = (uint8_t)((v >> 48U) & 0xFFULL);
  b[2] = (uint8_t)((v >> 40U) & 0xFFULL);
  b[3] = (uint8_t)((v >> 32U) & 0xFFULL);
  b[4] = (uint8_t)((v >> 24U) & 0xFFULL);
  b[5] = (uint8_t)((v >> 16U) & 0xFFULL);
  b[6] = (uint8_t)((v >> 8U) & 0xFFULL);
  b[7] = (uint8_t)(v & 0xFFULL);
}

static void certc_sha384_compress(uint64_t h[8], const uint8_t block[128]) {
  uint64_t w[80];
  uint64_t a;
  uint64_t b;
  uint64_t c;
  uint64_t d;
  uint64_t e;
  uint64_t f;
  uint64_t g;
  uint64_t hv;
  uint32_t t;

  for (t = 0U; t < 80U; t = t + 1U) {
    w[t] = 0ULL;
  }
  for (t = 0U; t < 16U; t = t + 1U) {
    w[t] = load_be64(block + (t * 8U));
  }
  /*@ slevel 0; */
  for (t = 16U; t < 80U; t = t + 1U) {
    uint64_t s0 = rotr64(w[t - 15U], 1U) ^ rotr64(w[t - 15U], 8U) ^ (w[t - 15U] >> 7U);
    uint64_t s1 = rotr64(w[t - 2U], 19U) ^ rotr64(w[t - 2U], 61U) ^ (w[t - 2U] >> 6U);
    w[t] = w[t - 16U] + s0 + w[t - 7U] + s1;
  }

  a = h[0];
  b = h[1];
  c = h[2];
  d = h[3];
  e = h[4];
  f = h[5];
  g = h[6];
  hv = h[7];

  /*@ slevel 0; */
  for (t = 0U; t < 80U; t = t + 1U) {
    uint64_t S1 = rotr64(e, 14U) ^ rotr64(e, 18U) ^ rotr64(e, 41U);
    uint64_t ch = (e & f) ^ ((~e) & g);
    uint64_t temp1 = hv + S1 + ch + CERTC_SHA384_K[t] + w[t];
    uint64_t S0 = rotr64(a, 28U) ^ rotr64(a, 34U) ^ rotr64(a, 39U);
    uint64_t maj = (a & b) ^ (a & c) ^ (b & c);
    uint64_t temp2 = S0 + maj;

    hv = g;
    g = f;
    f = e;
    e = d + temp1;
    d = c;
    c = b;
    b = a;
    a = temp1 + temp2;
  }

  h[0] = h[0] + a;
  h[1] = h[1] + b;
  h[2] = h[2] + c;
  h[3] = h[3] + d;
  h[4] = h[4] + e;
  h[5] = h[5] + f;
  h[6] = h[6] + g;
  h[7] = h[7] + hv;
}

static void certc_sha384_hash(const uint8_t *msg, uint32_t msg_len, uint8_t out[48]) {
  uint64_t h[8];
  uint8_t buf[128];
  uint32_t buf_len = 0U;
  uint32_t i;
  uint64_t bit_len = (uint64_t)msg_len * 8ULL;

  for (i = 0U; i < 8U; i = i + 1U) {
    h[i] = CERTC_SHA384_H0[i];
  }
  zero_bytes(buf, 128U);

  /*@ slevel 0; */
  for (i = 0U; i < msg_len; i = i + 1U) {
    buf[buf_len] = msg[i];
    buf_len = buf_len + 1U;
    if (buf_len == 128U) {
      certc_sha384_compress(h, buf);
      buf_len = 0U;
    }
  }

  buf[buf_len] = 0x80U;
  buf_len = buf_len + 1U;

  if (buf_len > 112U) {
    /*@ slevel 0; */
    for (i = buf_len; i < 128U; i = i + 1U) {
      buf[i] = 0U;
    }
    certc_sha384_compress(h, buf);
    buf_len = 0U;
  }
  /*@ slevel 0; */
  for (i = buf_len; i < 112U; i = i + 1U) {
    buf[i] = 0U;
  }
  store_be64(buf + 112U, 0ULL);
  store_be64(buf + 120U, bit_len);
  certc_sha384_compress(h, buf);

  for (i = 0U; i < 6U; i = i + 1U) {
    store_be64(out + (i * 8U), h[i]);
  }
}

static void certc_hmac_sha384(const uint8_t key[48], uint32_t key_len,
                              const uint8_t msg[128], uint32_t msg_len,
                              uint8_t out[48]) {
  uint8_t key_block[128];
  uint8_t inner_buf[256];
  uint8_t outer_buf[176];
  uint8_t inner_hash[48];
  uint32_t i;

  zero_bytes(key_block, 128U);
  zero_bytes(inner_buf, 256U);
  zero_bytes(outer_buf, 176U);
  zero_bytes(inner_hash, 48U);

  if (key_len > 48U) {
    return;
  }
  if (msg_len > 128U) {
    return;
  }

  for (i = 0U; i < key_len; i = i + 1U) {
    key_block[i] = key[i];
  }

  for (i = 0U; i < 128U; i = i + 1U) {
    inner_buf[i] = (uint8_t)(key_block[i] ^ 0x36U);
    outer_buf[i] = (uint8_t)(key_block[i] ^ 0x5CU);
  }
  for (i = 0U; i < msg_len; i = i + 1U) {
    inner_buf[128U + i] = msg[i];
  }

  certc_sha384_hash(inner_buf, 128U + msg_len, inner_hash);
  for (i = 0U; i < 48U; i = i + 1U) {
    outer_buf[128U + i] = inner_hash[i];
  }
  certc_sha384_hash(outer_buf, 176U, out);

  certc_secure_zero(key_block, 128U);
  certc_secure_zero(inner_hash, 48U);
}

static void certc_hkdf_sha384(const uint8_t salt[48], uint32_t salt_len,
                              const uint8_t ikm[128], uint32_t ikm_len,
                              const uint8_t info[64], uint32_t info_len,
                              uint8_t prk[48],
                              uint8_t okm[42], uint32_t okm_len) {
  uint8_t t_block[48];
  uint8_t step_in[128];
  uint32_t step_len = 0U;
  uint32_t i;

  zero_bytes(t_block, 48U);
  zero_bytes(step_in, 128U);

  if (salt_len > 48U) {
    return;
  }
  if (ikm_len > 128U) {
    return;
  }
  if (info_len > 64U) {
    return;
  }
  if (okm_len > 42U) {
    return;
  }

  /* HKDF-Extract: PRK = HMAC-SHA-384(salt, IKM) */
  certc_hmac_sha384(salt, salt_len, ikm, ikm_len, prk);

  /* HKDF-Expand (1 block for okm_len <= 42): T(1) = HMAC-SHA-384(PRK, info || 0x01) */
  for (i = 0U; i < info_len; i = i + 1U) {
    step_in[i] = info[i];
  }
  step_len = info_len;
  step_in[step_len] = 1U;
  step_len = step_len + 1U;

  certc_hmac_sha384(prk, 48U, step_in, step_len, t_block);
  for (i = 0U; i < okm_len; i = i + 1U) {
    okm[i] = t_block[i];
  }

  certc_secure_zero(t_block, 48U);
  certc_secure_zero(step_in, 128U);
}

static uint32_t fnv1a_bytes(uint32_t h, const uint8_t *buf, uint32_t len) {
  uint32_t i;
  for (i = 0U; i < len; i = i + 1U) {
    h = (h ^ (uint32_t)buf[i]) * 16777619U;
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
  static const uint8_t ABC[3] = { 0x61U, 0x62U, 0x63U };
  static const uint8_t EXP_SHA3_256_ABC[32] = {
    0x3aU, 0x98U, 0x5dU, 0xa7U, 0x4fU, 0xe2U, 0x25U, 0xb2U,
    0x04U, 0x5cU, 0x17U, 0x2dU, 0x6bU, 0xd3U, 0x90U, 0xbdU,
    0x85U, 0x5fU, 0x08U, 0x6eU, 0x3eU, 0x9dU, 0x52U, 0x5bU,
    0x46U, 0xbfU, 0xe2U, 0x45U, 0x11U, 0x43U, 0x15U, 0x32U
  };
  static const uint8_t EXP_SHA3_384_ABC[48] = {
    0xecU, 0x01U, 0x49U, 0x82U, 0x88U, 0x51U, 0x6fU, 0xc9U,
    0x26U, 0x45U, 0x9fU, 0x58U, 0xe2U, 0xc6U, 0xadU, 0x8dU,
    0xf9U, 0xb4U, 0x73U, 0xcbU, 0x0fU, 0xc0U, 0x8cU, 0x25U,
    0x96U, 0xdaU, 0x7cU, 0xf0U, 0xe4U, 0x9bU, 0xe4U, 0xb2U,
    0x98U, 0xd8U, 0x8cU, 0xeaU, 0x92U, 0x7aU, 0xc7U, 0xf5U,
    0x39U, 0xf1U, 0xedU, 0xf2U, 0x28U, 0x37U, 0x6dU, 0x25U
  };
  static const uint8_t EXP_SHA3_512_ABC[64] = {
    0xb7U, 0x51U, 0x85U, 0x0bU, 0x1aU, 0x57U, 0x16U, 0x8aU,
    0x56U, 0x93U, 0xcdU, 0x92U, 0x4bU, 0x6bU, 0x09U, 0x6eU,
    0x08U, 0xf6U, 0x21U, 0x82U, 0x74U, 0x44U, 0xf7U, 0x0dU,
    0x88U, 0x4fU, 0x5dU, 0x02U, 0x40U, 0xd2U, 0x71U, 0x2eU,
    0x10U, 0xe1U, 0x16U, 0xe9U, 0x19U, 0x2aU, 0xf3U, 0xc9U,
    0x1aU, 0x7eU, 0xc5U, 0x76U, 0x47U, 0xe3U, 0x93U, 0x40U,
    0x57U, 0x34U, 0x0bU, 0x4cU, 0xf4U, 0x08U, 0xd5U, 0xa5U,
    0x65U, 0x92U, 0xf8U, 0x27U, 0x4eU, 0xecU, 0x53U, 0xf0U
  };
  static const uint8_t EXP_SHAKE128_ABC[32] = {
    0x58U, 0x81U, 0x09U, 0x2dU, 0xd8U, 0x18U, 0xbfU, 0x5cU,
    0xf8U, 0xa3U, 0xddU, 0xb7U, 0x93U, 0xfbU, 0xcbU, 0xa7U,
    0x40U, 0x97U, 0xd5U, 0xc5U, 0x26U, 0xa6U, 0xd3U, 0x5fU,
    0x97U, 0xb8U, 0x33U, 0x51U, 0x94U, 0x0fU, 0x2cU, 0xc8U
  };
  static const uint8_t EXP_SHAKE256_ABC[64] = {
    0x48U, 0x33U, 0x66U, 0x60U, 0x13U, 0x60U, 0xa8U, 0x77U,
    0x1cU, 0x68U, 0x63U, 0x08U, 0x0cU, 0xc4U, 0x11U, 0x4dU,
    0x8dU, 0xb4U, 0x45U, 0x30U, 0xf8U, 0xf1U, 0xe1U, 0xeeU,
    0x4fU, 0x94U, 0xeaU, 0x37U, 0xe7U, 0x8bU, 0x57U, 0x39U,
    0xd5U, 0xa1U, 0x5bU, 0xefU, 0x18U, 0x6aU, 0x53U, 0x86U,
    0xc7U, 0x57U, 0x44U, 0xc0U, 0x52U, 0x7eU, 0x1fU, 0xaaU,
    0x9fU, 0x87U, 0x26U, 0xe4U, 0x62U, 0xa1U, 0x2aU, 0x4fU,
    0xebU, 0x06U, 0xbdU, 0x88U, 0x01U, 0xe7U, 0x51U, 0xe4U
  };
  static const uint8_t EXP_SHA384_ABC[48] = {
    0xcbU, 0x00U, 0x75U, 0x3fU, 0x45U, 0xa3U, 0x5eU, 0x8bU,
    0xb5U, 0xa0U, 0x3dU, 0x69U, 0x9aU, 0xc6U, 0x50U, 0x07U,
    0x27U, 0x2cU, 0x32U, 0xabU, 0x0eU, 0xdeU, 0xd1U, 0x63U,
    0x1aU, 0x8bU, 0x60U, 0x5aU, 0x43U, 0xffU, 0x5bU, 0xedU,
    0x80U, 0x86U, 0x07U, 0x2bU, 0xa1U, 0xe7U, 0xccU, 0x23U,
    0x58U, 0xbaU, 0xecU, 0xa1U, 0x34U, 0xc8U, 0x25U, 0xa7U
  };
  static const uint8_t HMAC_TC1_KEY[48] = {
    0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU,
    0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU
  };
  static const uint8_t HMAC_TC1_MSG[128] = {
    0x48U, 0x69U, 0x20U, 0x54U, 0x68U, 0x65U, 0x72U, 0x65U
  };
  static const uint8_t EXP_HMAC_TC1[48] = {
    0xafU, 0xd0U, 0x39U, 0x44U, 0xd8U, 0x48U, 0x95U, 0x62U,
    0x6bU, 0x08U, 0x25U, 0xf4U, 0xabU, 0x46U, 0x90U, 0x7fU,
    0x15U, 0xf9U, 0xdaU, 0xdbU, 0xe4U, 0x10U, 0x1eU, 0xc6U,
    0x82U, 0xaaU, 0x03U, 0x4cU, 0x7cU, 0xebU, 0xc5U, 0x9cU,
    0xfaU, 0xeaU, 0x9eU, 0xa9U, 0x07U, 0x6eU, 0xdeU, 0x7fU,
    0x4aU, 0xf1U, 0x52U, 0xe8U, 0xb2U, 0xfaU, 0x9cU, 0xb6U
  };
  static const uint8_t HKDF_TC1_IKM[128] = {
    0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU,
    0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU,
    0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU, 0x0bU
  };
  static const uint8_t HKDF_TC1_SALT[48] = {
    0x00U, 0x01U, 0x02U, 0x03U, 0x04U, 0x05U, 0x06U, 0x07U,
    0x08U, 0x09U, 0x0aU, 0x0bU, 0x0cU
  };
  static const uint8_t HKDF_TC1_INFO[64] = {
    0xf0U, 0xf1U, 0xf2U, 0xf3U, 0xf4U, 0xf5U, 0xf6U, 0xf7U, 0xf8U, 0xf9U
  };
  static const uint8_t EXP_HKDF_TC1_PRK[48] = {
    0x70U, 0x4bU, 0x39U, 0x99U, 0x07U, 0x79U, 0xceU, 0x1dU,
    0xc5U, 0x48U, 0x05U, 0x2cU, 0x7dU, 0xc3U, 0x9fU, 0x30U,
    0x35U, 0x70U, 0xddU, 0x13U, 0xfbU, 0x39U, 0xf7U, 0xacU,
    0xc5U, 0x64U, 0x68U, 0x0bU, 0xefU, 0x80U, 0xe8U, 0xdeU,
    0xc7U, 0x0eU, 0xe9U, 0xa7U, 0xe1U, 0xf3U, 0xe2U, 0x93U,
    0xefU, 0x68U, 0xecU, 0xebU, 0x07U, 0x2aU, 0x5aU, 0xdeU
  };
  static const uint8_t EXP_HKDF_TC1_OKM[42] = {
    0x9bU, 0x50U, 0x97U, 0xa8U, 0x60U, 0x38U, 0xb8U, 0x05U,
    0x30U, 0x90U, 0x76U, 0xa4U, 0x4bU, 0x3aU, 0x9fU, 0x38U,
    0x06U, 0x3eU, 0x25U, 0xb5U, 0x16U, 0xdcU, 0xbfU, 0x36U,
    0x9fU, 0x39U, 0x4cU, 0xfaU, 0xb4U, 0x36U, 0x85U, 0xf7U,
    0x48U, 0xb6U, 0x45U, 0x77U, 0x63U, 0xe4U, 0xf0U, 0x20U,
    0x4fU, 0xc5U
  };

  uint8_t out64[64];
  uint8_t prk[48];
  uint8_t okm[42];
  uint8_t flipped[48];
  uint8_t wipe[32];
  uint32_t digest = 2166136261U;
  uint32_t i;
  int32_t cap;

  zero_bytes(out64, 64U);
  zero_bytes(prk, 48U);
  zero_bytes(okm, 42U);
  zero_bytes(flipped, 48U);
  zero_bytes(wipe, 32U);

  cap = sha3_kdf_capacity_bits(136);
  if (cap != 512) {
    return 1;
  }

  /* 1. SHA3-256 / SHA3-384 / SHA3-512 */
  certc_keccak_sponge(136U, 0x06U, ABC, 3U, out64, 32U);
  if (certc_ct_memeq(out64, EXP_SHA3_256_ABC, 32U) == 0U) {
    return 2;
  }
  digest = fnv1a_bytes(digest, out64, 32U);

  certc_keccak_sponge(104U, 0x06U, ABC, 3U, out64, 48U);
  if (certc_ct_memeq(out64, EXP_SHA3_384_ABC, 48U) == 0U) {
    return 3;
  }
  digest = fnv1a_bytes(digest, out64, 48U);

  certc_keccak_sponge(72U, 0x06U, ABC, 3U, out64, 64U);
  if (certc_ct_memeq(out64, EXP_SHA3_512_ABC, 64U) == 0U) {
    return 4;
  }
  digest = fnv1a_bytes(digest, out64, 64U);

  /* 2. SHAKE128 / SHAKE256 */
  certc_keccak_sponge(168U, 0x1FU, ABC, 3U, out64, 32U);
  if (certc_ct_memeq(out64, EXP_SHAKE128_ABC, 32U) == 0U) {
    return 5;
  }
  digest = fnv1a_bytes(digest, out64, 32U);

  certc_keccak_sponge(136U, 0x1FU, ABC, 3U, out64, 64U);
  if (certc_ct_memeq(out64, EXP_SHAKE256_ABC, 64U) == 0U) {
    return 6;
  }
  digest = fnv1a_bytes(digest, out64, 64U);

  /* 3. SHA-384 */
  certc_sha384_hash(ABC, 3U, out64);
  if (certc_ct_memeq(out64, EXP_SHA384_ABC, 48U) == 0U) {
    return 7;
  }
  digest = fnv1a_bytes(digest, out64, 48U);

  /* 4. HMAC-SHA-384 RFC 4231 TC1 */
  certc_hmac_sha384(HMAC_TC1_KEY, 20U, HMAC_TC1_MSG, 8U, out64);
  if (certc_ct_memeq(out64, EXP_HMAC_TC1, 48U) == 0U) {
    return 8;
  }
  digest = fnv1a_bytes(digest, out64, 48U);

  /* 5. HKDF-SHA-384 RFC 5869 TC1 */
  certc_hkdf_sha384(HKDF_TC1_SALT, 13U, HKDF_TC1_IKM, 22U,
                    HKDF_TC1_INFO, 10U, prk, okm, 42U);
  if (certc_ct_memeq(prk, EXP_HKDF_TC1_PRK, 48U) == 0U) {
    return 9;
  }
  if (certc_ct_memeq(okm, EXP_HKDF_TC1_OKM, 42U) == 0U) {
    return 10;
  }
  digest = fnv1a_bytes(digest, prk, 48U);
  digest = fnv1a_bytes(digest, okm, 42U);

  /* 6. ct_memeq negative check (single-bit flip) */
  for (i = 0U; i < 48U; i = i + 1U) {
    flipped[i] = prk[i];
  }
  flipped[47] = (uint8_t)(flipped[47] ^ 0x01U);
  if (certc_ct_memeq(prk, flipped, 48U) != 0U) {
    return 11;
  }

  /* 7. secure_zero check */
  for (i = 0U; i < 32U; i = i + 1U) {
    wipe[i] = (uint8_t)(0x5AU ^ i);
  }
  certc_secure_zero(wipe, 32U);
  for (i = 0U; i < 32U; i = i + 1U) {
    if (wipe[i] != 0U) {
      return 12;
    }
  }

  emit_hex32(digest);
  return 0;
}
