#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define KIWI_NOINLINE __attribute__((noinline))
#define KIWI_OBF __attribute__((annotate("kiwi_obf")))
#define KIWI_OBF_CUSTOM __attribute__((annotate("kiwi_obf:cff,mba")))
#define KIWI_OBF_VM __attribute__((annotate("kiwi_obf:vm")))
#define KIWI_NOOBF __attribute__((annotate("kiwi_noobf")))

typedef struct {
  uint32_t magic;
  uint16_t flags;
  uint16_t count;
  uint64_t checksum;
  uint32_t payload[4];
} PacketHeader;

typedef struct {
  uint32_t k0;
  uint32_t k1;
  uint32_t rot;
  uint32_t mix;
} RoundSpec;

static const RoundSpec ROUNDS[4] = {
    {0x6A09E667u, 0xBB67AE85u, 7u, 0x3C6EF372u},
    {0xA54FF53Au, 0x510E527Fu, 11u, 0x9B05688Cu},
    {0x1F83D9ABu, 0x5BE0CD19u, 13u, 0x428A2F98u},
    {0x71374491u, 0xB5C0FBCFu, 17u, 0xE9B5DBA5u},
};

static const uint32_t TARGETS[4] = {
    0x7A4E21C3u,
    0x9B15D067u,
    0x3C8F4A2Du,
    0xE62091B5u,
};

static const uint8_t FLAG_CT[16] = {
    0x00, 0x05, 0x11, 0x76, 0x91, 0xA8, 0x03, 0xE3,
    0x19, 0x00, 0x5D, 0x0B, 0x84, 0x9E, 0x07, 0xD2,
};

static const char kLoopDomain[] = "KIWI_LOOP_PERLOAD_DOMAIN_3141";

static inline uint32_t rotl32(uint32_t v, unsigned n) {
  return (v << n) | (v >> (32u - n));
}

KIWI_OBF static uint32_t mix_lane(uint32_t a, uint32_t b) {
  uint32_t t = (a ^ b) + 0x9E3779B9u;
  return rotl32(t, 9u) ^ (b * 0x85EBCA6Bu);
}

KIWI_OBF static uint32_t ks_word(uint32_t s, uint32_t idx) {
  uint32_t v = s + (idx * 0xC2B2AE35u);
  return (v ^ (v >> 13)) * 0x27D4EB2Du;
}

KIWI_NOINLINE KIWI_OBF static uint32_t eval_table_cipher(uint32_t seed, uint32_t steps) {
  uint32_t acc = seed ^ 0x13572468u;
  uint32_t scratch[4] = {seed, seed ^ 0xA5A5u, seed + 17u, seed * 3u};
  for (uint32_t i = 0; i < steps; ++i) {
    uint32_t idx = (i + seed) & 3u;
    uint32_t r0 = ROUNDS[idx].k0 ^ acc;
    uint32_t r1 = ROUNDS[idx].k1 + TARGETS[idx];
    uint32_t m = mix_lane(r0, r1);
    acc = ks_word(m ^ ROUNDS[idx].mix, i) ^ rotl32(acc, ROUNDS[idx].rot & 31u);
    scratch[idx] ^= acc;
  }
  for (uint32_t j = 0; j < 16; ++j) {
    uint32_t fi = (j + seed) & 15u;
    acc = (acc * 33u) ^ (uint32_t)FLAG_CT[fi] ^ scratch[fi & 3u];
  }
  return acc;
}

KIWI_NOINLINE KIWI_OBF_VM static uint64_t vm_cipher_eval(uint64_t seed, int32_t rounds) {
  uint32_t buf[4];
  buf[0] = (uint32_t)seed ^ 0x243F6A88u;
  buf[1] = (uint32_t)(seed >> 32) ^ 0x85A308D3u;
  buf[2] = (buf[0] + buf[1]) * 0x45D9F3Bu;
  buf[3] = rotl32(buf[0] ^ buf[2], 13u);

  int32_t signedAcc = rounds * -7;
  for (int32_t i = 0; i < rounds; ++i) {
    uint32_t a = buf[i & 3];
    uint32_t b = buf[(i + 1) & 3];
    uint32_t c = (a + b) * 0x9E3779B1u;
    uint32_t d = rotl32(c ^ (uint32_t)i, 7u);
    buf[i & 3] = mix_lane(d, b);
    signedAcc = (signedAcc / 3) + (int32_t)(d & 0x7FFu) - (signedAcc >> 2);
  }
  uint64_t hi = (uint64_t)(buf[0] ^ buf[2]);
  uint64_t lo = (uint64_t)(buf[1] + buf[3]) ^ (uint64_t)(uint32_t)signedAcc;
  return (hi << 32) | lo;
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

KIWI_NOINLINE KIWI_OBF static uint64_t packet_digest(const PacketHeader *hdr) {
  uint64_t acc = (uint64_t)hdr->magic ^ ((uint64_t)hdr->flags << 16) ^ ((uint64_t)hdr->count << 32);
  acc += hdr->checksum;
  for (int i = 0; i < 4; ++i) {
    acc = (acc * 0x100000001B3ULL) ^ hdr->payload[i];
  }
  return acc;
}

KIWI_NOINLINE KIWI_OBF static uint32_t compare_dispatch(uint16_t a, uint32_t b, uint64_t c,
                                                        int32_t s) {
  uint32_t score = 0x1234u;
  uint8_t b8 = (uint8_t)(a & 0xFFu);
  if (b8 == 0x4Cu) score ^= 0x707u;
  if (b8 < 0x80u) score += 0x111u;
  if (a == 0x2A4Cu) score ^= 0x10101u;
  if (a != 0x1111u) score += 0x2020u;
  if (a <= 0x3000u) score ^= 0x333u;
  if (b == 0xDEADBEEFu) score ^= 0x303030u;
  if (b != 0x01020304u) score += 0x4040u;
  if (b > 0x10000000u) score ^= 0x4444u;
  if (c == 0x1122334455667788ULL) score ^= 0x5050505u;
  if (c != 0x9988776655443322ULL) score += 0x6060u;
  if (c >= 0x1000000000000000ULL) score ^= 0x5555u;
  if (s < 0) score ^= 0x6666u;
  if (s <= -5) score += 0x777u;
  if (s > 10) score ^= 0x8888u;
  if (s >= 0) score += 0x999u;
  return score;
}

KIWI_NOINLINE KIWI_OBF static uint32_t large_switch_70(uint32_t x) {
  switch (x % 70u) {
  case 0: return x + 11u;
  case 1: return x ^ 23u;
  case 2: return x + 37u;
  case 3: return x * 3u + 5u;
  case 4: return x ^ 0x55u;
  case 5: return x + 101u;
  case 6: return x ^ 0xAAu;
  case 7: return x + 211u;
  case 8: return x * 5u + 17u;
  case 9: return x ^ 0x1234u;
  case 10: return x + 307u;
  case 11: return x ^ 0x4321u;
  case 12: return x + 409u;
  case 13: return x * 7u + 29u;
  case 14: return x ^ 0x5678u;
  case 15: return x + 503u;
  case 16: return x ^ 0x8765u;
  case 17: return x + 601u;
  case 18: return x * 11u + 41u;
  case 19: return x ^ 0x9ABCu;
  case 20: return x + 701u;
  case 21: return x ^ 0xCBA9u;
  case 22: return x + 809u;
  case 23: return x * 13u + 53u;
  case 24: return x ^ 0x1111u;
  case 25: return x + 907u;
  case 26: return x ^ 0x2222u;
  case 27: return x + 1009u;
  case 28: return x * 17u + 67u;
  case 29: return x ^ 0x3333u;
  case 30: return x + 1103u;
  case 31: return x ^ 0x4444u;
  case 32: return x + 1201u;
  case 33: return x * 19u + 79u;
  case 34: return x ^ 0x5555u;
  case 35: return x + 1301u;
  case 36: return x ^ 0x6666u;
  case 37: return x + 1409u;
  case 38: return x * 23u + 89u;
  case 39: return x ^ 0x7777u;
  case 40: return x + 1511u;
  case 41: return x ^ 0x8888u;
  case 42: return x + 1601u;
  case 43: return x * 29u + 97u;
  case 44: return x ^ 0x9999u;
  case 45: return x + 1709u;
  case 46: return x ^ 0xAAAAu;
  case 47: return x + 1801u;
  case 48: return x * 31u + 107u;
  case 49: return x ^ 0xBBBBu;
  case 50: return x + 1901u;
  case 51: return x ^ 0xCCCCu;
  case 52: return x + 2003u;
  case 53: return x * 37u + 113u;
  case 54: return x ^ 0xDDDDu;
  case 55: return x + 2111u;
  case 56: return x ^ 0xEEEEu;
  case 57: return x + 2203u;
  case 58: return x * 41u + 127u;
  case 59: return x ^ 0x1357u;
  case 60: return x + 2309u;
  case 61: return x ^ 0x2468u;
  case 62: return x + 2411u;
  case 63: return x * 43u + 137u;
  case 64: return x ^ 0x3579u;
  case 65: return x + 2503u;
  case 66: return x ^ 0x468Au;
  case 67: return x + 2609u;
  case 68: return x * 47u + 149u;
  case 69: return x ^ 0x579Bu;
  default: return x ^ 0xFFFFu;
  }
}

KIWI_NOINLINE KIWI_OBF static void simd_mix_u32(uint32_t *dst, const uint32_t *a,
                                                const uint32_t *b, size_t n) {
  for (size_t i = 0; i < n; ++i) {
    uint32_t x = a[i] ^ 0x5A3C1E79u;
    uint32_t y = b[i] + 0x13579BDFu;
    dst[i] = (x + y) ^ (x & y) ^ (x | y);
  }
}

KIWI_NOINLINE KIWI_OBF static uint32_t edge_fallbacks(int n) {
  static void *table[3] = {&&l0, &&l1, &&l2};
  uint32_t acc = 0x42u;
  goto *table[n % 3];
l0:
  acc += 0x111u;
  goto done;
l1:
  acc ^= 0x222u;
  goto done;
l2:
  acc += 0x333u;
done: {
  jmp_buf env;
  volatile uint32_t res = acc;
  if (setjmp(env) == 0) {
    res ^= 0x99u;
    longjmp(env, 1);
  }
  return res;
}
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

static const uint16_t kWideSecret[] = u"KIWI_UTF16_SECRET_5519";

KIWI_NOINLINE KIWI_OBF static uint32_t verify_secret_strings(uint32_t salt) {
  const char *tok = "KIWI_LLVM_SECRET_TOKEN_9421";
  const char *aligned_tok = "KIWI_ALIGNED_32BYTE_STACK_SECRET_9911";
  char buf[96];
  snprintf(buf, sizeof(buf), "%s:%d", aligned_tok, (int)memcmp(aligned_tok, "KIWI", 4));
  uint32_t c0 = crc32_buf((const uint8_t *)tok, strlen(tok));
  uint32_t c1 = crc32_buf((const uint8_t *)kStageTable[0], strlen(kStageTable[0]));
  uint32_t c2 = crc32_buf((const uint8_t *)kStageTable[1], strlen(kStageTable[1]));
  uint32_t c3 = crc32_buf((const uint8_t *)buf, strlen(buf));
  uint32_t wacc = salt;
  for (size_t i = 0; i < 22; ++i) {
    size_t wi = (i + salt) % 22;
    wacc = (wacc * 33u) ^ kWideSecret[wi];
  }
  uint32_t dacc = salt;
  for (size_t i = 0; i < 29; ++i) {
    size_t di = (i + salt) % 29;
    dacc = (dacc * 131u) ^ (uint8_t)kLoopDomain[di];
  }
  printf("str=%s|%s|%s|%s|%08x|%08x\n", tok, kStageTable[0], kStageTable[1], buf, wacc, dacc);
  return c0 ^ c1 ^ c2 ^ c3 ^ wacc ^ dacc;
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
  uint32_t sc = verify_secret_strings(cc & 7u);
  uint32_t tc = eval_table_cipher(cc ^ ex, 4u);
  uint64_t vm = vm_cipher_eval(sm ^ (uint64_t)tc, 16);

  PacketHeader hdr = {0x4B495749u, 0x2A4Cu, 4u, sm, {cc, ex, sc, (uint32_t)fb}};
  uint64_t pd = packet_digest(&hdr);
  uint32_t cd = compare_dispatch(0x2A4Cu, 0xDEADBEEFu, 0x1122334455667788ULL, -12) ^
                compare_dispatch(0x1111u, 0x01020304u, 0x9988776655443322ULL, 25);

  uint32_t sw = 0;
  for (uint32_t i = 0; i < 70; ++i) {
    sw = (sw * 31u) ^ large_switch_70(i + cc);
  }

  uint32_t va[32], vb[32], vc[32];
  for (uint32_t i = 0; i < 32; ++i) {
    va[i] = cc + i * 0x1111u;
    vb[i] = ex ^ (i * 0x2222u);
  }
  simd_mix_u32(vc, va, vb, 32);
  uint32_t sv = crc32_buf((const uint8_t *)vc, sizeof(vc));
  uint32_t ef = edge_fallbacks(0) ^ edge_fallbacks(1) ^ edge_fallbacks(2);

  printf("chacha=%08x\n", cc);
  printf("sm=%016llx\n", (unsigned long long)sm);
  printf("fib=%llu\n", (unsigned long long)fb);
  printf("ex=%08x\n", ex);
  printf("sc=%08x\n", sc);
  printf("tc=%08x\n", tc);
  printf("vm=%016llx\n", (unsigned long long)vm);
  printf("pd=%016llx\n", (unsigned long long)pd);
  printf("cd=%08x\n", cd);
  printf("sw=%08x\n", sw);
  printf("sv=%08x\n", sv);
  printf("ef=%08x\n", ef);
  return 0;
}
