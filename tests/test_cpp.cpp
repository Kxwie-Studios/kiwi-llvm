#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

#define KIWI_NOINLINE __attribute__((noinline))
#define KIWI_OBF __attribute__((annotate("kiwi_obf")))

static std::string g_banner = "KIWI_CPP_GLOBAL_CTOR_SECRET_4412";

struct ScopeCounter {
  int *target;
  int delta;
  ScopeCounter(int *t, int d) : target(t), delta(d) {}
  ~ScopeCounter() { *target += delta; }
};

template <typename T>
KIWI_NOINLINE static T comdat_accumulate(const std::vector<T> &items, T salt) {
  T acc = salt;
  for (size_t i = 0; i < items.size(); ++i) {
    acc = (acc ^ (items[i] + static_cast<T>(i * 7))) + static_cast<T>(0x1357);
  }
  return acc;
}

KIWI_NOINLINE KIWI_OBF static void nested_rethrow(int level, int *raiiAcc) {
  ScopeCounter guard(raiiAcc, level * 10);
  if (level <= 1) {
    throw std::runtime_error("nested_boom");
  }
  try {
    nested_rethrow(level - 1, raiiAcc);
  } catch (const std::runtime_error &) {
    *raiiAcc += 3;
    throw;
  }
}

KIWI_NOINLINE KIWI_OBF static int checked_divide_sum(int a, int b) {
  try {
    if (b == 0) {
      throw std::runtime_error("div_zero_guard");
    }
    int q = (a * 31 + 0x1234) / b;
    return q ^ 0x5A5A;
  } catch (const std::runtime_error &e) {
    return static_cast<int>(std::string(e.what()).size()) + 0x2000;
  }
}

KIWI_NOINLINE KIWI_OBF static uint64_t non_eh_hash(uint64_t x, int rounds) {
  uint64_t h = x ^ 0xCBF29CE484222325ULL;
  for (int i = 0; i < rounds; ++i) {
    if ((h & 3ULL) == 0) {
      h = (h + 0x9E3779B97F4A7C15ULL) ^ (h >> 13);
    } else if ((h & 3ULL) == 1) {
      h = (h * 0x100000001B3ULL) + 0x424242ULL;
    } else {
      h = ((h << 7) | (h >> 57)) ^ 0xDEADBEEFCAFEBABEULL;
    }
  }
  return h;
}

int main() {
  std::vector<uint32_t> vals = {11, 29, 47, 83, 127, 251, 509};
  uint32_t tmpl = comdat_accumulate<uint32_t>(vals, 0x77112233u);
  int ok = checked_divide_sum(900, 7);
  int caught = checked_divide_sum(900, 0);

  int raiiAcc = 0;
  int nestedCaught = 0;
  try {
    nested_rethrow(3, &raiiAcc);
  } catch (const std::runtime_error &e) {
    nestedCaught = static_cast<int>(std::string(e.what()).size());
  }

  uint64_t threadOut[4] = {0, 0, 0, 0};
  std::vector<std::thread> workers;
  for (int t = 0; t < 4; ++t) {
    workers.emplace_back([&, t]() {
      threadOut[t] = non_eh_hash(0xCAFEBABE12345678ULL ^ static_cast<uint64_t>(t * 997), 64);
    });
  }
  for (auto &w : workers) {
    w.join();
  }
  uint64_t h = threadOut[0] ^ threadOut[1] ^ threadOut[2] ^ threadOut[3];

  std::cout << "banner=" << g_banner << "\n"
            << "tmpl=" << tmpl << "\n"
            << "eh=" << ok << ":" << caught << ":" << raiiAcc << ":" << nestedCaught << "\n"
            << "hash=" << std::hex << h << std::dec << "\n";
  return 0;
}
