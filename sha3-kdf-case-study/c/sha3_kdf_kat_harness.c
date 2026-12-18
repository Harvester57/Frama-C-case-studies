/* Standalone zero-dependency ISO C99 KAT & parity harness for Case Study #3:
 * CNSA 2.0 SHA-3 / SHAKE (FIPS 202), SHA-384 (FIPS 180-4),
 * HMAC-SHA-384 (FIPS 198-1 / RFC 2104), and HKDF-SHA-384 (RFC 5869).
 *
 * Verifies:
 *   1. All 34 pinned test vectors from reference/NIST_RFC_MANIFEST.json:
 *      - 12 FIPS 202 SHA-3 vectors (SHA3-256/384/512 including rate-1, exact-rate, multiblock)
 *      -  6 FIPS 202 SHAKE vectors (SHAKE128/256 including 200-byte multi-block squeeze)
 *      -  5 FIPS 180-4 SHA-384 vectors (empty, abc, 111B, 112B, 128B boundaries)
 *      -  7 RFC 4231 HMAC-SHA-384 vectors (TC1..TC7 including >128-byte keys TC6/TC7)
 *      -  4 RFC 5869 HKDF-SHA-384 vectors (PRK + OKM including empty salt/info & 3-block expand)
 *   2. Streaming sponge chunked absorb/squeeze equivalence vs one-shot
 *      (byte-by-byte / multi-chunk absorb, multi-chunk squeeze, and ML-KEM-1024 pattern).
 *   3. Streaming SHA-384 chunked update equivalence vs one-shot.
 *   4. sha384_add_bits 64-to-128-bit carry boundary
 *      (len_hi=0, len_lo=0xFFFFFFFFFFFFFFF8ULL, nbytes=2U -> len_hi==1 && len_lo==8ULL).
 *   5. Branchless ct_memeq positive, zero-length, and single-bit-difference negative checks.
 *   6. secure_zero complete zeroization check.
 *   7. hkdf_sha384_expand / hkdf_sha384 fail-closed overflow rejection (okm_len == 12241U -> -1).
 *
 * Emits `KAT_SUMMARY_DIGEST=<96-hex>\n` via putchar and exits 0 iff every check passes.
 */
#include <stddef.h>
#include <stdint.h>

#include "sha3_keccak_spec.h"
#include "sha384_spec.h"
#include "hmac_hkdf_spec.h"

extern int putchar(int c);

static uint32_t cstr_len(const char *s) {
  uint32_t n = 0U;
  while (s[n] != '\0') {
    n++;
  }
  return n;
}

static int hex_nibble(char c) {
  if (c >= '0' && c <= '9') {
    return (int)(c - '0');
  }
  if (c >= 'a' && c <= 'f') {
    return 10 + (int)(c - 'a');
  }
  if (c >= 'A' && c <= 'F') {
    return 10 + (int)(c - 'A');
  }
  return -1;
}

static int hex_decode(const char *hex, uint8_t *out, uint32_t max_len, uint32_t *out_len) {
  uint32_t slen = cstr_len(hex);
  uint32_t nbytes;
  uint32_t i;
  if ((slen & 1U) != 0U) {
    return -1;
  }
  nbytes = slen / 2U;
  if (nbytes > max_len) {
    return -1;
  }
  for (i = 0U; i < nbytes; i++) {
    int hi = hex_nibble(hex[2U * i]);
    int lo = hex_nibble(hex[2U * i + 1U]);
    if (hi < 0 || lo < 0) {
      return -1;
    }
    out[i] = (uint8_t)(((uint32_t)hi << 4U) | (uint32_t)lo);
  }
  *out_len = nbytes;
  return 0;
}

static int bytes_equal(const uint8_t *a, const uint8_t *b, uint32_t len) {
  uint32_t i;
  for (i = 0U; i < len; i++) {
    if (a[i] != b[i]) {
      return 0;
    }
  }
  return 1;
}

static void emit_str(const char *s) {
  uint32_t i = 0U;
  while (s[i] != '\0') {
    putchar((int)(unsigned char)s[i]);
    i++;
  }
}

static void emit_hex_bytes(const uint8_t *buf, uint32_t len) {
  static const char HEX_DIGITS[17] = "0123456789abcdef";
  uint32_t i;
  for (i = 0U; i < len; i++) {
    putchar((int)(unsigned char)HEX_DIGITS[(buf[i] >> 4U) & 0x0FU]);
    putchar((int)(unsigned char)HEX_DIGITS[buf[i] & 0x0FU]);
  }
}

typedef struct {
  uint32_t alg_kind; /* 0 = sha3_256, 1 = sha3_384, 2 = sha3_512 */
  const char *msg_hex;
  const char *digest_hex;
} sha3_vec_t;

typedef struct {
  uint32_t is_256; /* 0 = shake128, 1 = shake256 */
  uint32_t out_len;
  const char *msg_hex;
  const char *digest_hex;
} shake_vec_t;

typedef struct {
  const char *msg_hex;
  const char *digest_hex;
} sha384_vec_t;

typedef struct {
  const char *key_hex;
  const char *msg_hex;
  const char *mac_hex;
} hmac_vec_t;

typedef struct {
  const char *ikm_hex;
  const char *salt_hex;
  const char *info_hex;
  uint32_t okm_len;
  const char *prk_hex;
  const char *okm_hex;
} hkdf_vec_t;

/* 12 FIPS 202 SHA-3 vectors from reference/NIST_RFC_MANIFEST.json */
static const sha3_vec_t SHA3_VECTORS[12] = {
  {
    0U,
    "",
    "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
  },
  {
    0U,
    "616263",
    "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"
  },
  {
    0U,
    "61626364656667686263646566676869636465666768696a6465666768696a6b"
    "65666768696a6b6c666768696a6b6c6d6768696a6b6c6d6e68696a6b6c6d6e6f"
    "696a6b6c6d6e6f706a6b6c6d6e6f70716b6c6d6e6f7071726c6d6e6f70717273"
    "6d6e6f70717273746e6f707172737475",
    "916f6061fe879741ca6469b43971dfdb28b1a32dc36cb3254e812be27aad1d18"
  },
  {
    0U,
    "01060b10151a1f24292e33383d42474c51565b60656a6f74797e83888d92979c"
    "a1a6abb0b5babfc4c9ced3d8dde2e7ecf1f6fb00050a0f14191e23282d32373c"
    "41464b50555a5f64696e73787d82878c91969ba0a5aaafb4b9bec3c8cdd2d7dc"
    "e1e6ebf0f5faff04090e13181d22272c31363b40454a4f54595e63686d72777c"
    "81868b90959a9f",
    "58a306e1663a3193cc888a74f8cdf89b2cf8d87d3592dbc817f39c35ef80379a"
  },
  {
    0U,
    "030a11181f262d343b424950575e656c737a81888f969da4abb2b9c0c7ced5dc"
    "e3eaf1f8ff060d141b222930373e454c535a61686f767d848b9299a0a7aeb5bc"
    "c3cad1d8dfe6edf4fb020910171e252c333a41484f565d646b727980878e959c"
    "a3aab1b8bfc6cdd4dbe2e9f0f7fe050c131a21282f363d444b525960676e757c"
    "838a91989fa6adb4",
    "743bd32e775ac7387a57d4d574c89ddef5ebcb08bb5cc6b88c55a27b5035cc45"
  },
  {
    0U,
    "0114273a4d60738699acbfd2e5f80b1e3144576a7d90a3b6c9dcef0215283b4e"
    "6174879aadc0d3e6f90c1f3245586b7e91a4b7caddf00316293c4f6275889bae"
    "c1d4e7fa0d203346596c7f92a5b8cbdef104172a3d506376899cafc2d5e8fb0e"
    "2134475a6d8093a6b9ccdff205182b3e5164778a9db0c3d6e9fc0f2235485b6e"
    "8194a7bacde0f306192c3f5265788b9eb1c4d7eafd102336495c6f8295a8bbce"
    "e1f4071a2d405366798c9fb2c5d8ebfe1124374a5d708396a9bccfe2f5081b2e"
    "4154677a8da0b3c6",
    "52eb46b2a80c34aa62b8a5027bfdff7a5522b93e23f949b650df589959dc7840"
  },
  {
    1U,
    "",
    "0c63a75b845e4f7d01107d852e4c2485c51a50aaaa94fc61995e71bbee983a2a"
    "c3713831264adb47fb6bd1e058d5f004"
  },
  {
    1U,
    "616263",
    "ec01498288516fc926459f58e2c6ad8df9b473cb0fc08c2596da7cf0e49be4b2"
    "98d88cea927ac7f539f1edf228376d25"
  },
  {
    1U,
    "05101b26313c47525d68737e89949faab5c0cbd6e1ecf7020d18232e39444f5a"
    "65707b86919ca7b2bdc8d3dee9f4ff0a15202b36414c57626d78838e99a4afba"
    "c5d0dbe6f1fc07121d28333e49545f6a75808b96a1acb7c2cdd8e3eef9040f1a"
    "25303b46515c6772",
    "cc4c182db921985a419e73e67aaf4ad31d129fcaed5f093b3dc60059d379e56a"
    "f98dc289c748bbe1b74ea8d37f6b543c"
  },
  {
    2U,
    "",
    "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6"
    "15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26"
  },
  {
    2U,
    "616263",
    "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e"
    "10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0"
  },
  {
    2U,
    "0714212e3b4855626f7c8996a3b0bdcad7e4f1fe0b1825323f4c596673808d9a"
    "a7b4c1cedbe8f5020f1c293643505d6a7784919eabb8c5d2dfecf90613202d3a"
    "4754616e7b8895a2",
    "a899d2a1300f42ff2d81f9a855cf3a885056db63b32b1fd26e4e647f3c297f00"
    "99d57fd8c411409353c82edf6c709d0171c364d10b0bcc2f4159d66ae96c20c7"
  }
};

/* 6 FIPS 202 SHAKE vectors from reference/NIST_RFC_MANIFEST.json */
static const shake_vec_t SHAKE_VECTORS[6] = {
  {
    0U, 32U, "",
    "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"
  },
  {
    0U, 32U, "616263",
    "5881092dd818bf5cf8a3ddb793fbcba74097d5c526a6d35f97b83351940f2cc8"
  },
  {
    0U, 200U, "616263",
    "5881092dd818bf5cf8a3ddb793fbcba74097d5c526a6d35f97b83351940f2cc8"
    "44c50af32acd3f2cdd066568706f509bc1bdde58295dae3f891a9a0fca578378"
    "9a41f8611214ce612394df286a62d1a2252aa94db9c538956c717dc2bed4f232"
    "a0294c857c730aa16067ac1062f1201fb0d377cfb9cde4c63599b27f3462bba4"
    "a0ed296c801f9ff7f57302bb3076ee145f97a32ae68e76ab66c48d51675bd49a"
    "cc29082f5647584e6aa01b3f5af057805f973ff8ecb8b226ac32ada6f01c1fcd"
    "4818cb006aa5b4cd"
  },
  {
    1U, 64U, "",
    "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
    "d75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be"
  },
  {
    1U, 64U, "616263",
    "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739"
    "d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4"
  },
  {
    1U, 200U, "616263",
    "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739"
    "d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4"
    "1385141204f329979fd3047a13c5657724ada64d2470157b3cdc288620944d78"
    "dbcddbd912993f0913f164fb2ce95131a2d09a3e6d51cbfc622720d7a75c6334"
    "e8a2d7ec71a7cc29cf0ea610eeff1a588290a53000faa79932becec0bd3cd0b3"
    "3a7e5d397fed1ada9442b99903f4dcfd8559ed3950faf40fe6f3b5d710ed3b67"
    "7513771af6bfe119"
  }
};

/* 5 FIPS 180-4 SHA-384 vectors from reference/NIST_RFC_MANIFEST.json */
static const sha384_vec_t SHA384_VECTORS[5] = {
  {
    "",
    "38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da"
    "274edebfe76f65fbd51ad2f14898b95b"
  },
  {
    "616263",
    "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed"
    "8086072ba1e7cc2358baeca134c825a7"
  },
  {
    "61626364656667686263646566676869636465666768696a6465666768696a6b"
    "65666768696a6b6c666768696a6b6c6d6768696a6b6c6d6e68696a6b6c6d6e6f"
    "696a6b6c6d6e6f706a6b6c6d6e6f70716b6c6d6e6f7071726c6d6e6f70717273"
    "6d6e6f70717273746e6f707172737475",
    "09330c33f71147e83d192fc782cd1b4753111b173b3b05d22fa08086e3b0f712"
    "fcc7c71a557e2db966c3e9fa91746039"
  },
  {
    "090c0f1215181b1e2124272a2d303336393c3f4245484b4e5154575a5d606366"
    "696c6f7275787b7e8184878a8d909396999c9fa2a5a8abaeb1b4b7babdc0c3c6"
    "c9cccfd2d5d8dbdee1e4e7eaedf0f3f6f9fcff0205080b0e1114171a1d202326"
    "292c2f3235383b3e4144474a4d5053",
    "0481831305adc1990c54c966c530e9bbc7233152fb34d17c0a315c18d49984bb"
    "a66d8f1f9aac765919ee567eb1975857"
  },
  {
    "02132435465768798a9bacbdcedff00112233445566778899aabbccddeef0011"
    "2233445566778899aabbccddeeff102132435465768798a9bacbdcedfe0f2031"
    "425364758697a8b9cadbecfd0e1f30415263748596a7b8c9daebfc0d1e2f4051"
    "62738495a6b7c8d9eafb0c1d2e3f5061728394a5b6c7d8e9fa0b1c2d3e4f6071",
    "14b1ddaaf9533b091a7da4e2be09675b645b230df5c85bb11febde87fb5d0939"
    "8d2f0199734334d02e6597def86c3f7b"
  }
};

/* 7 RFC 4231 HMAC-SHA-384 vectors from reference/NIST_RFC_MANIFEST.json */
static const hmac_vec_t HMAC_VECTORS[7] = {
  {
    "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b",
    "4869205468657265",
    "afd03944d84895626b0825f4ab46907f15f9dadbe4101ec682aa034c7cebc59c"
    "faea9ea9076ede7f4af152e8b2fa9cb6"
  },
  {
    "4a656665",
    "7768617420646f2079612077616e7420666f72206e6f7468696e673f",
    "af45d2e376484031617f78d2b58a6b1b9c7ef464f5a01b47e42ec3736322445e"
    "8e2240ca5e69e2c78b3239ecfab21649"
  },
  {
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
    "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd"
    "dddddddddddddddddddddddddddddddddddd",
    "88062608d3e6ad8a0aa2ace014c8a86f0aa635d947ac9febe83ef4e55966144b"
    "2a5ab39dc13814b94e3ab6e101a34f27"
  },
  {
    "0102030405060708090a0b0c0d0e0f10111213141516171819",
    "cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd"
    "cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd",
    "3e8a69b7783c25851933ab6290af6ca77a9981480850009cc5577c6e1f573b4e"
    "6801dd23c4a7d679ccf8a386c674cffb"
  },
  {
    "0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c",
    "546573742057697468205472756e636174696f6e",
    "3abf34c3503b2a23a46efc619baef897f4c8e42c934ce55ccbae9740fcbc1af4"
    "ca62269e2a37cd88ba926341efe4aeea"
  },
  {
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    "aaaaaa",
    "54657374205573696e67204c6172676572205468616e20426c6f636b2d53697a"
    "65204b6579202d2048617368204b6579204669727374",
    "4ece084485813e9088d2c63a041bc5b44f9ef1012a2b588f3cd11f05033ac4c6"
    "0c2ef6ab4030fe8296248df163f44952"
  },
  {
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    "aaaaaa",
    "5468697320697320612074657374207573696e672061206c6172676572207468"
    "616e20626c6f636b2d73697a65206b657920616e642061206c61726765722074"
    "68616e20626c6f636b2d73697a6520646174612e20546865206b6579206e6565"
    "647320746f20626520686173686564206265666f7265206265696e6720757365"
    "642062792074686520484d414320616c676f726974686d2e",
    "6617178e941f020d351e2f254e8fd32c602420feb0b8fb9adccebb82461e99c5"
    "a678cc31e799176d3860e6110c46523e"
  }
};

/* 4 RFC 5869 HKDF-SHA-384 vectors from reference/NIST_RFC_MANIFEST.json */
static const hkdf_vec_t HKDF_VECTORS[4] = {
  {
    "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b",
    "000102030405060708090a0b0c",
    "f0f1f2f3f4f5f6f7f8f9",
    42U,
    "704b39990779ce1dc548052c7dc39f303570dd13fb39f7acc564680bef80e8de"
    "c70ee9a7e1f3e293ef68eceb072a5ade",
    "9b5097a86038b805309076a44b3a9f38063e25b516dcbf369f394cfab43685f7"
    "48b6457763e4f0204fc5"
  },
  {
    "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
    "202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f"
    "404142434445464748494a4b4c4d4e4f",
    "606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f"
    "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
    "a0a1a2a3a4a5a6a7a8a9aaabacadaeaf",
    "b0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecf"
    "d0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2e3e4e5e6e7e8e9eaebecedeeef"
    "f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff",
    82U,
    "b319f6831dff9314efb643baa29263b30e4a8d779fe31e9c901efd7de737c85b"
    "62e676d4dc87b0895c6a7dc97b52cebb",
    "484ca052b8cc724fd1c4ec64d57b4e818c7e25a8e0f4569ed72a6a05fe0649ee"
    "bf69f8d5c832856bf4e4fbc17967d54975324a94987f7f41835817d8994fdbd6"
    "f4c09c5500dca24a56222fea53d8967a8b2e"
  },
  {
    "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b",
    "",
    "",
    42U,
    "10e40cf072a4c5626e43dd22c1cf727d4bb140975c9ad0cbc8e45b40068f8f0b"
    "a57cdb598af9dfa6963a96899af047e5",
    "c8c96e710f89b0d7990bca68bcdec8cf854062e54c73a7abc743fade9b242daa"
    "cc1cea5670415b52849c"
  },
  {
    "101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f"
    "303132333435363738393a3b3c3d3e3f",
    "636e7361322d73616c74",
    "636e7361322d686b64662d7368613338342d636f6e74657874",
    100U,
    "c6678e855e2014eb88252808ecf898b636789745731f1395288237b5afae7ac6"
    "c7fe075572464ff361deedc041fc178e",
    "268a96779c68a8977dadbc2beea84d71efeb53d39a733b9c23d6500894922659"
    "a1070878511a992d536856cc9647cf04b69d03046bbd657144c3a906fd95d148"
    "41ba6d4a01d158229194fc23a0c4b6cd4d378d24ff9773877993e05e0b1cfcda"
    "80aaec5c"
  }
};

int main(void) {
  sha384_state_t summary_st;
  uint8_t summary_digest[SHA384_DIGEST_LEN];
  uint8_t msg[256];
  uint8_t key[256];
  uint8_t salt[256];
  uint8_t info[256];
  uint8_t expected[256];
  uint8_t expected_prk[SHA384_DIGEST_LEN];
  uint8_t out[256];
  uint8_t out2[256];
  uint8_t prk[SHA384_DIGEST_LEN];
  uint32_t msg_len;
  uint32_t key_len;
  uint32_t salt_len;
  uint32_t info_len;
  uint32_t exp_len;
  uint32_t i;

  sha384_init(&summary_st);

  /* 1. All 12 FIPS 202 SHA-3 vectors */
  for (i = 0U; i < 12U; i++) {
    uint32_t out_len = 0U;
    if (hex_decode(SHA3_VECTORS[i].msg_hex, msg, 256U, &msg_len) != 0) {
      return 10;
    }
    if (hex_decode(SHA3_VECTORS[i].digest_hex, expected, 256U, &exp_len) != 0) {
      return 11;
    }
    if (SHA3_VECTORS[i].alg_kind == 0U) {
      out_len = SHA3_256_DIGEST_LEN;
      sha3_256(msg, msg_len, out);
    } else if (SHA3_VECTORS[i].alg_kind == 1U) {
      out_len = SHA3_384_DIGEST_LEN;
      sha3_384(msg, msg_len, out);
    } else {
      out_len = SHA3_512_DIGEST_LEN;
      sha3_512(msg, msg_len, out);
    }
    if (out_len != exp_len || !bytes_equal(out, expected, out_len)) {
      return 12 + (int)i;
    }
    sha384_update(&summary_st, out, out_len);
  }

  /* 2. All 6 FIPS 202 SHAKE vectors (including 200-byte multi-block squeeze) */
  for (i = 0U; i < 6U; i++) {
    uint32_t req_len = SHAKE_VECTORS[i].out_len;
    if (hex_decode(SHAKE_VECTORS[i].msg_hex, msg, 256U, &msg_len) != 0) {
      return 30;
    }
    if (hex_decode(SHAKE_VECTORS[i].digest_hex, expected, 256U, &exp_len) != 0) {
      return 31;
    }
    if (exp_len != req_len) {
      return 32;
    }
    if (SHAKE_VECTORS[i].is_256 == 0U) {
      shake128(msg, msg_len, out, req_len);
    } else {
      shake256(msg, msg_len, out, req_len);
    }
    if (!bytes_equal(out, expected, req_len)) {
      return 33 + (int)i;
    }
    sha384_update(&summary_st, out, req_len);
  }

  /* 3. All 5 FIPS 180-4 SHA-384 vectors */
  for (i = 0U; i < 5U; i++) {
    if (hex_decode(SHA384_VECTORS[i].msg_hex, msg, 256U, &msg_len) != 0) {
      return 40;
    }
    if (hex_decode(SHA384_VECTORS[i].digest_hex, expected, 256U, &exp_len) != 0) {
      return 41;
    }
    if (exp_len != SHA384_DIGEST_LEN) {
      return 42;
    }
    sha384_hash(msg, msg_len, out);
    if (!bytes_equal(out, expected, SHA384_DIGEST_LEN)) {
      return 43 + (int)i;
    }
    sha384_update(&summary_st, out, SHA384_DIGEST_LEN);
  }

  /* 4. All 7 RFC 4231 HMAC-SHA-384 vectors (including >128-byte keys TC6/TC7) */
  for (i = 0U; i < 7U; i++) {
    if (hex_decode(HMAC_VECTORS[i].key_hex, key, 256U, &key_len) != 0) {
      return 50;
    }
    if (hex_decode(HMAC_VECTORS[i].msg_hex, msg, 256U, &msg_len) != 0) {
      return 51;
    }
    if (hex_decode(HMAC_VECTORS[i].mac_hex, expected, 256U, &exp_len) != 0) {
      return 52;
    }
    if (exp_len != SHA384_DIGEST_LEN) {
      return 53;
    }
    hmac_sha384(key, key_len, msg, msg_len, out);
    if (!bytes_equal(out, expected, SHA384_DIGEST_LEN)) {
      return 54 + (int)i;
    }
    sha384_update(&summary_st, out, SHA384_DIGEST_LEN);
  }

  /* 5. All 4 RFC 5869 HKDF-SHA-384 vectors (extract + expand + combined) */
  for (i = 0U; i < 4U; i++) {
    uint32_t okm_len = HKDF_VECTORS[i].okm_len;
    if (hex_decode(HKDF_VECTORS[i].ikm_hex, msg, 256U, &msg_len) != 0) {
      return 70;
    }
    if (hex_decode(HKDF_VECTORS[i].salt_hex, salt, 256U, &salt_len) != 0) {
      return 71;
    }
    if (hex_decode(HKDF_VECTORS[i].info_hex, info, 256U, &info_len) != 0) {
      return 72;
    }
    if (hex_decode(HKDF_VECTORS[i].prk_hex, expected_prk, SHA384_DIGEST_LEN, &exp_len) != 0 ||
        exp_len != SHA384_DIGEST_LEN) {
      return 73;
    }
    if (hex_decode(HKDF_VECTORS[i].okm_hex, expected, 256U, &exp_len) != 0 ||
        exp_len != okm_len) {
      return 74;
    }

    hkdf_sha384_extract(salt, salt_len, msg, msg_len, prk);
    if (!bytes_equal(prk, expected_prk, SHA384_DIGEST_LEN)) {
      return 75 + (int)i;
    }
    if (hkdf_sha384_expand(prk, info, info_len, out, okm_len) != 0) {
      return 80 + (int)i;
    }
    if (!bytes_equal(out, expected, okm_len)) {
      return 85 + (int)i;
    }
    if (hkdf_sha384(salt, salt_len, msg, msg_len, info, info_len, out2, okm_len) != 0) {
      return 90 + (int)i;
    }
    if (!bytes_equal(out2, expected, okm_len)) {
      return 95 + (int)i;
    }
    sha384_update(&summary_st, prk, SHA384_DIGEST_LEN);
    sha384_update(&summary_st, out, okm_len);
  }

  /* 6. Streaming sponge chunked absorb/squeeze equivalence vs one-shot */
  {
    keccak_state_t ks;
    uint32_t pos = 0U;

    /* 6a. Byte-by-byte streaming SHA3-256 on 200-byte multiblock vector */
    if (hex_decode(SHA3_VECTORS[5].msg_hex, msg, 256U, &msg_len) != 0) {
      return 100;
    }
    if (hex_decode(SHA3_VECTORS[5].digest_hex, expected, 256U, &exp_len) != 0) {
      return 101;
    }
    sha3_256_init(&ks);
    for (pos = 0U; pos < msg_len; pos++) {
      keccak_absorb(&ks, msg + pos, 1U);
    }
    keccak_finalize(&ks);
    keccak_squeeze(&ks, out, SHA3_256_DIGEST_LEN);
    if (!bytes_equal(out, expected, SHA3_256_DIGEST_LEN)) {
      return 102;
    }

    /* 6b. Multi-chunk absorb + multi-chunk squeeze on SHAKE128("abc", 200) */
    if (hex_decode(SHAKE_VECTORS[2].msg_hex, msg, 256U, &msg_len) != 0) {
      return 103;
    }
    if (hex_decode(SHAKE_VECTORS[2].digest_hex, expected, 256U, &exp_len) != 0) {
      return 104;
    }
    shake128_init(&ks);
    keccak_absorb(&ks, msg, 1U);
    keccak_absorb(&ks, msg + 1U, 2U);
    keccak_finalize(&ks);
    keccak_squeeze(&ks, out, 17U);
    keccak_squeeze(&ks, out + 17U, 33U);
    keccak_squeeze(&ks, out + 50U, 150U);
    if (!bytes_equal(out, expected, 200U)) {
      return 105;
    }

    /* 6c. ML-KEM-1024 XOF pattern: 32-byte seed + 2-byte coords, 2x168B squeeze */
    {
      uint8_t seed34[34];
      uint8_t xof_one[336];
      uint8_t xof_stream[336];
      for (i = 0U; i < 34U; i++) {
        seed34[i] = (uint8_t)(0x30U + i);
      }
      shake128(seed34, 34U, xof_one, 336U);
      shake128_init(&ks);
      keccak_absorb(&ks, seed34, 32U);
      keccak_absorb(&ks, seed34 + 32U, 1U);
      keccak_absorb(&ks, seed34 + 33U, 1U);
      keccak_finalize(&ks);
      keccak_squeeze(&ks, xof_stream, 168U);
      keccak_squeeze(&ks, xof_stream + 168U, 168U);
      if (!bytes_equal(xof_one, xof_stream, 336U)) {
        return 106;
      }
      sha384_update(&summary_st, xof_stream, 336U);
    }

    /* 6d. Streaming SHA-384 chunked update vs one-shot on 128-byte boundary */
    {
      sha384_state_t s2;
      if (hex_decode(SHA384_VECTORS[4].msg_hex, msg, 256U, &msg_len) != 0) {
        return 107;
      }
      if (hex_decode(SHA384_VECTORS[4].digest_hex, expected, 256U, &exp_len) != 0) {
        return 108;
      }
      sha384_init(&s2);
      sha384_update(&s2, msg, 1U);
      sha384_update(&s2, msg + 1U, 13U);
      sha384_update(&s2, msg + 14U, 64U);
      sha384_update(&s2, msg + 78U, msg_len - 78U);
      sha384_final(&s2, out);
      if (!bytes_equal(out, expected, SHA384_DIGEST_LEN)) {
        return 109;
      }
    }
  }

  /* 7. sha384_add_bits 64-to-128-bit carry boundary (catches Mutant 6) */
  {
    sha384_state_t carry_st;
    uint8_t carry_bytes[16];
    sha384_init(&carry_st);
    carry_st.len_hi = 0ULL;
    carry_st.len_lo = 0xFFFFFFFFFFFFFFF8ULL;
    sha384_add_bits(&carry_st, 2U);
    if (carry_st.len_hi != 1ULL || carry_st.len_lo != 8ULL) {
      return 110;
    }
    sha384_store_be64(carry_bytes, carry_st.len_hi);
    sha384_store_be64(carry_bytes + 8U, carry_st.len_lo);
    sha384_update(&summary_st, carry_bytes, 16U);
  }

  /* 8. Branchless ct_memeq positive, zero-length, and single-bit negative checks */
  {
    uint8_t tag_a[48];
    uint8_t tag_b[48];
    for (i = 0U; i < 48U; i++) {
      tag_a[i] = (uint8_t)(i * 7U + 3U);
      tag_b[i] = tag_a[i];
    }
    if (ct_memeq(tag_a, tag_b, 48U) != 1U) {
      return 111;
    }
    if (ct_memeq(tag_a, tag_b, 0U) != 1U) {
      return 112;
    }
    tag_b[0] ^= 0x01U;
    if (ct_memeq(tag_a, tag_b, 48U) != 0U) {
      return 113;
    }
    tag_b[0] = tag_a[0];
    tag_b[23] ^= 0x10U;
    if (ct_memeq(tag_a, tag_b, 48U) != 0U) {
      return 114;
    }
    tag_b[23] = tag_a[23];
    tag_b[47] ^= 0x80U;
    if (ct_memeq(tag_a, tag_b, 48U) != 0U) {
      return 115;
    }
  }

  /* 9. secure_zero verification */
  {
    uint8_t secret_buf[64];
    for (i = 0U; i < 64U; i++) {
      secret_buf[i] = (uint8_t)(0xA5U ^ i);
    }
    secure_zero(secret_buf, 64U);
    for (i = 0U; i < 64U; i++) {
      if (secret_buf[i] != 0U) {
        return 116;
      }
    }
  }

  /* 10. HKDF-SHA-384 fail-closed overflow rejection (okm_len == 12241U -> -1) */
  {
    uint8_t okm_small[16];
    uint8_t dummy_in[16];
    for (i = 0U; i < 16U; i++) {
      okm_small[i] = 0U;
      dummy_in[i] = (uint8_t)(i + 1U);
    }
    for (i = 0U; i < SHA384_DIGEST_LEN; i++) {
      prk[i] = (uint8_t)i;
    }
    if (hkdf_sha384_expand(prk, dummy_in, 16U, okm_small, HKDF_MAX_OKM_LEN + 1U) != -1) {
      return 117;
    }
    if (hkdf_sha384(dummy_in, 16U, dummy_in, 16U, dummy_in, 16U, okm_small, HKDF_MAX_OKM_LEN + 1U) != -1) {
      return 118;
    }
    if (hkdf_sha384_expand(prk, dummy_in, 16U, okm_small, 0U) != 0) {
      return 119;
    }
  }

  sha384_final(&summary_st, summary_digest);
  emit_str("KAT_SUMMARY_DIGEST=");
  emit_hex_bytes(summary_digest, SHA384_DIGEST_LEN);
  putchar(10);
  return 0;
}
