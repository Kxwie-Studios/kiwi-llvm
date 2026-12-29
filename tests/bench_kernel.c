#include <stdint.h>
#include <stdio.h>
#include <time.h>

__attribute__((noinline))
static uint64_t bench_step(uint64_t x, uint64_t k) {
  uint64_t s = x ^ k;
  switch (s & 7u) {
  case 0: s = (s + 0x9E3779B97F4A7C15ULL) ^ (s >> 13); break;
  case 1: s = (s * 0x100000001B3ULL) + (k ^ 0x55AA55AAULL); break;
  case 2: s = ((s << 7) | (s >> 57)) ^ 0xDEADBEEFCAFEBABEULL; break;
  case 3: s = (s - 0x123456789ABCDEF0ULL) ^ (k >> 5); break;
  case 4: s = (s + (k * 31ULL)) ^ (s >> 11); break;
  case 5: s = ((s << 11) | (s >> 53)) + 0x42424242ULL; break;
  case 6: s = (s ^ 0x0F0F0F0F0F0F0F0FULL) * 0xBF58476D1CE4E5B9ULL; break;
  default: s = (s + 0x1337C0DEULL) ^ (s >> 17); break;
  }
  return s ^ (s >> 29);
}

int main(void) {
  const uint64_t iters = 400000ULL;
  uint64_t acc = 0x13579BDF2468ACE0ULL;
  for (uint64_t i = 0; i < 4000ULL; ++i) {
    acc = bench_step(acc, i + 1ULL);
  }

  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  for (uint64_t i = 0; i < iters; ++i) {
    acc = bench_step(acc, i ^ 0xA5A5A5A5ULL);
  }
  clock_gettime(CLOCK_MONOTONIC, &t1);

  double ns = (double)(t1.tv_sec - t0.tv_sec) * 1e9 + (double)(t1.tv_nsec - t0.tv_nsec);
  double ns_per_op = ns / (double)iters;
  printf("%.2f %016llx\n", ns_per_op, (unsigned long long)acc);
  return 0;
}
