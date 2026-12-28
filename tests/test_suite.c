#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define KIWI_NOINLINE __attribute__((noinline))
#define KIWI_OBF __attribute__((annotate("kiwi_obf")))
#define KIWI_OBF_CUSTOM __attribute__((annotate("kiwi_obf:cff,mba")))
#define KIWI_NOOBF __attribute__((annotate("kiwi_noobf")))

static inline uint32_t rotl32(uint32_t v, unsigned n) {
  return (v << n) | (v >> (32u - n));
}

KIWI_NOINLINE KIWI_OBF static void chacha_quarter(uint32_t s[16], int a, int b, int c, int d) {
  s[a] += s[b];
  s[d] ^= s[a];
  s[d] = rotl32(s[d], 16);

  s[c] += s[d];
  s[b] ^= s[c];
  s[b] = rotl32(s[b], 12);

  s[a] += s[b];
  s[d] ^= s[a];
  s[d] = rotl32(s[d], 8);

  s[c] += s[d];
  s[b] ^= s[c];
  s[b] = rotl32(s[b], 7);
}

KIWI_NOINLINE KIWI_OBF static uint32_t crc32_buf(const uint8_t *data, size_t len) {
  uint32_t crc = 0xFFFFFFFFu;
  for (size_t i = 0; i < len; ++i) {
    crc ^= data[i];
    for (int bit = 0; bit < 8; ++bit) {
      if (crc & 1u) {
        crc = (crc >> 1) ^ 0xEDB88320u;
      } else {
        crc >>= 1;
      }
    }
  }
  return ~crc;
}

KIWI_NOINLINE KIWI_OBF static uint64_t state_machine_eval(uint32_t seed, int steps) {
  uint64_t acc = 0x9E3779B97F4A7C15ULL ^ (uint64_t)seed;
  uint32_t st = seed % 14u;
  for (int i = 0; i < steps; ++i) {
    switch (st) {
    case 0:
      acc += 0x11223344ULL;
      st = 3;
      break;
    case 1:
      acc ^= 0x5566778899AABBCCULL;
      st = 5;
      break;
    case 2:
      acc = (acc << 3) | (acc >> 61);
      st = 7;
      break;
    case 3:
      acc -= 0xCAFEBABEULL;
      st = (acc & 1u) ? 4 : 6;
      break;
    case 4:
      acc *= 0x100000001B3ULL;
      st = 9;
      break;
    case 5:
      acc += (uint64_t)i * 1337ULL;
      st = 2;
      break;
    case 6:
      acc ^= (acc >> 17);
      st = 8;
      break;
    case 7:
      acc += 0xDEADBEEF12345678ULL;
      st = 10;
      break;
    case 8:
      acc = (acc & 0xFFFFFFFF00000000ULL) | ((acc + 0x4242u) & 0xFFFFFFFFULL);
      st = 11;
      break;
    case 9:
      acc ^= 0x0F0F0F0F0F0F0F0FULL;
      st = 1;
      break;
    case 10:
      acc -= 0x77777777ULL;
      st = 12;
      break;
    case 11:
      acc += (acc >> 9);
      st = 13;
      break;
    case 12:
      acc ^= 0x13579BDF2468ACE0ULL;
      st = 0;
      break;
    case 13:
      acc = (acc ^ 0xABCDEF0123456789ULL) + (uint64_t)(i + 1);
      st = (uint32_t)(acc % 13u);
      break;
    default:
      acc ^= 0xFFu;
      st = 0;
      break;
    }
  }
  return acc;
}

KIWI_NOINLINE KIWI_OBF_CUSTOM static uint64_t fib_iter_and_branch(int n) {
  if (n <= 1) return (uint64_t)n;
  uint64_t a = 0, b = 1;
  for (int i = 2; i <= n; ++i) {
    uint64_t next = a + b;
    a = b;
    b = next;
  }
  return b;
}

KIWI_NOINLINE KIWI_NOOBF static uint32_t excluded_mix(uint32_t x, uint32_t y) {
  return ((x ^ 0xA5A55A5Au) + (y * 17u)) ^ (x >> 3);
}

static const char *kStageTable[2] = {
    "KIWI_STAGE_ALPHA_7710",
    "KIWI_STAGE_BETA_8820",
};

KIWI_NOINLINE KIWI_OBF static uint32_t verify_secret_strings(void) {
  const char *tok = "KIWI_LLVM_SECRET_TOKEN_9421";
  uint32_t c0 = crc32_buf((const uint8_t *)tok, strlen(tok));
  uint32_t c1 = crc32_buf((const uint8_t *)kStageTable[0], strlen(kStageTable[0]));
  uint32_t c2 = crc32_buf((const uint8_t *)kStageTable[1], strlen(kStageTable[1]));
  printf("str=%s|%s|%s\n", tok, kStageTable[0], kStageTable[1]);
  return c0 ^ c1 ^ c2;
}

int main(void) {
  uint32_t st[16];
  for (uint32_t i = 0; i < 16; ++i) {
    st[i] = 0x61707865u + i * 0x01020304u;
  }
  for (int r = 0; r < 10; ++r) {
    chacha_quarter(st, 0, 4, 8, 12);
    chacha_quarter(st, 1, 5, 9, 13);
    chacha_quarter(st, 2, 6, 10, 14);
    chacha_quarter(st, 3, 7, 11, 15);
    chacha_quarter(st, 0, 5, 10, 15);
    chacha_quarter(st, 1, 6, 11, 12);
    chacha_quarter(st, 2, 7, 8, 13);
    chacha_quarter(st, 3, 4, 9, 14);
  }
  uint32_t cc = crc32_buf((const uint8_t *)st, sizeof(st));
  uint64_t sm = state_machine_eval(0x1337C0DEu, 128);
  uint64_t fb = fib_iter_and_branch(40);
  uint32_t ex = excluded_mix(cc, (uint32_t)sm);
  uint32_t sc = verify_secret_strings();

  printf("chacha=%08x\n", cc);
  printf("sm=%016llx\n", (unsigned long long)sm);
  printf("fib=%llu\n", (unsigned long long)fb);
  printf("ex=%08x\n", ex);
  printf("sc=%08x\n", sc);
  return 0;
}
