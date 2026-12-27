/* Shared pure ISO C99 hex and line-protocol I/O helpers for ACVP conformance runners.
 *
 * Line protocol conventions:
 *   - Commands are single newline-terminated ASCII lines on stdin:
 *       CMD arg1 arg2 ...
 *   - Empty byte strings are represented as the single token "-".
 *   - Non-empty byte strings are represented as even-length hexadecimal strings.
 *   - Output is single newline-terminated ASCII lines on stdout:
 *       OK [field1 field2 ...]
 *       ERR <reason>
 *   - Zero-length buffers always receive a valid non-NULL 1-byte dummy pointer so
 *     every call satisfies ACSL \valid / \valid_read contracts without passing NULL.
 */
#ifndef ACVP_HEX_IO_H
#define ACVP_HEX_IO_H

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint8_t acvp_dummy_byte = 0U;

static int acvp_hex_nibble(char c) {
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

/* Decode hex token (or "-" for empty) into newly allocated buffer (*out_buf).
 * On empty input, *out_len = 0 and *out_buf = NULL (caller should use
 * acvp_nonnull_read/write when passing to verified C APIs).
 * Returns 0 on success, -1 on invalid hex or OOM.
 */
static int acvp_hex_decode_alloc(const char *hex, uint8_t **out_buf, size_t *out_len) {
  size_t slen;
  size_t blen;
  size_t i;
  uint8_t *buf;

  *out_buf = NULL;
  *out_len = 0U;

  if (hex == NULL) {
    return -1;
  }
  if (hex[0] == '-' && hex[1] == '\0') {
    return 0;
  }
  slen = strlen(hex);
  if ((slen & 1U) != 0U) {
    return -1;
  }
  if (slen == 0U) {
    return 0;
  }
  blen = slen / 2U;
  buf = (uint8_t *)malloc(blen);
  if (buf == NULL) {
    return -1;
  }
  for (i = 0U; i < blen; i++) {
    int hi = acvp_hex_nibble(hex[2U * i]);
    int lo = acvp_hex_nibble(hex[2U * i + 1U]);
    if (hi < 0 || lo < 0) {
      free(buf);
      return -1;
    }
    buf[i] = (uint8_t)(((unsigned int)hi << 4U) | (unsigned int)lo);
  }
  *out_buf = buf;
  *out_len = blen;
  return 0;
}

/* Decode hex token into fixed-size buffer of exact length expected_len. */
static int acvp_hex_decode_exact(const char *hex, uint8_t *out, size_t expected_len) {
  size_t slen;
  size_t i;

  if (hex == NULL || out == NULL) {
    return -1;
  }
  if (expected_len == 0U) {
    return (hex[0] == '-' && hex[1] == '\0') ? 0 : -1;
  }
  slen = strlen(hex);
  if (slen != expected_len * 2U) {
    return -1;
  }
  for (i = 0U; i < expected_len; i++) {
    int hi = acvp_hex_nibble(hex[2U * i]);
    int lo = acvp_hex_nibble(hex[2U * i + 1U]);
    if (hi < 0 || lo < 0) {
      return -1;
    }
    out[i] = (uint8_t)(((unsigned int)hi << 4U) | (unsigned int)lo);
  }
  return 0;
}

static void acvp_print_hex(const uint8_t *buf, size_t len) {
  static const char HEX[16] = {
    '0', '1', '2', '3', '4', '5', '6', '7',
    '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'
  };
  size_t i;

  if (len == 0U) {
    putchar('-');
    return;
  }
  for (i = 0U; i < len; i++) {
    uint8_t b = buf[i];
    putchar((int)HEX[(b >> 4U) & 0x0FU]);
    putchar((int)HEX[b & 0x0FU]);
  }
}

static const uint8_t *acvp_nonnull_read(const uint8_t *buf, size_t len) {
  if (len == 0U || buf == NULL) {
    return &acvp_dummy_byte;
  }
  return buf;
}

static uint8_t *acvp_nonnull_write(uint8_t *buf, size_t len) {
  if (len == 0U || buf == NULL) {
    return &acvp_dummy_byte;
  }
  return buf;
}

/* Read an arbitrarily long line from fp into a growable heap buffer.
 * Strips trailing '\n' and '\r'.
 * Returns line length (>= 0) on success, or -1 on EOF / OOM.
 */
static long acvp_read_line(FILE *fp, char **line_buf, size_t *line_cap) {
  size_t len = 0U;
  int ch;

  if (*line_buf == NULL || *line_cap == 0U) {
    *line_cap = 4096U;
    *line_buf = (char *)malloc(*line_cap);
    if (*line_buf == NULL) {
      return -1L;
    }
  }

  for (;;) {
    ch = fgetc(fp);
    if (ch == EOF) {
      if (len == 0U) {
        return -1L;
      }
      break;
    }
    if (ch == '\n') {
      break;
    }
    if (len + 2U > *line_cap) {
      size_t new_cap = (*line_cap) * 2U;
      char *nb = (char *)realloc(*line_buf, new_cap);
      if (nb == NULL) {
        return -1L;
      }
      *line_buf = nb;
      *line_cap = new_cap;
    }
    (*line_buf)[len] = (char)ch;
    len++;
  }

  while (len > 0U && (*line_buf)[len - 1U] == '\r') {
    len--;
  }
  (*line_buf)[len] = '\0';
  return (long)len;
}

/* Split mutable NUL-terminated line in-place on ASCII spaces/tabs. */
static size_t acvp_split_tokens(char *line, char **tokens, size_t max_tokens) {
  size_t count = 0U;
  char *p = line;

  while (*p != '\0' && count < max_tokens) {
    while (*p == ' ' || *p == '\t') {
      p++;
    }
    if (*p == '\0') {
      break;
    }
    tokens[count++] = p;
    while (*p != '\0' && *p != ' ' && *p != '\t') {
      p++;
    }
    if (*p != '\0') {
      *p = '\0';
      p++;
    }
  }
  return count;
}

static int acvp_parse_u64(const char *s, uint64_t *out) {
  uint64_t acc = 0ULL;
  size_t i = 0U;

  if (s == NULL || s[0] == '\0') {
    return -1;
  }
  while (s[i] != '\0') {
    char c = s[i];
    uint64_t digit;
    if (c < '0' || c > '9') {
      return -1;
    }
    digit = (uint64_t)(c - '0');
    if (acc > (UINT64_MAX - digit) / 10ULL) {
      return -1;
    }
    acc = acc * 10ULL + digit;
    i++;
  }
  *out = acc;
  return 0;
}

#endif /* ACVP_HEX_IO_H */
