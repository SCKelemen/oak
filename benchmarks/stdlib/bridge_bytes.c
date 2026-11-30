#define main oak_bench_unused_main
#include "oak_bytes.c"
#undef main
#include "runner.h"

static uint8_t *records;
static size_t count, width;

static void setup(double scale, size_t length, int index) {
  width = length;
  count = bench_scaled(scale, 4194304 / width);
  records = bench_alloc(count * width);
  memset(records, 0, count * width);
  for (size_t i = 0; i < count; ++i) {
    uint8_t needle = 1 + i % 255;
    uint8_t *row = records + i * width;
    switch (i % 4) {
      case 0: row[width - 1] = needle; break;
      case 1: row[width / 2] = needle; break;
      case 2: row[0] = needle; break;
    }
  }
  bench_workloads[index].items = count;
  bench_workloads[index].bytes = count * width;
}

static void short_setup(double scale) { setup(scale, 17, 0); }
static void long_setup(double scale) { setup(scale, 1025, 1); }
static void teardown(void) { free(records); }

static size_t c_last(const uint8_t *p, size_t n, uint8_t needle) {
  while (n && p[n - 1] != needle) --n;
  return n;
}

static uint64_t run(int backend) {
  uint64_t sum = 0;
  for (size_t i = 0; i < count; ++i) {
    const uint8_t *row = records + i * width;
    uint8_t needle = 1 + i % 255;
    size_t hit = backend ? c_last(row, width, needle)
                         : oak_last_position((oak_view_u8){row, (u32)width}, needle);
    sum = sum * 31 + hit;
  }
  return sum;
}

static uint8_t *pattern;
static size_t offset_for(size_t kind) { return kind == 0 ? 0 : kind == 1 ? 3 : 7; }

static void setup_match(double scale, size_t size, int index) {
  width = size + 7;
  count = bench_scaled(scale, 4194304 / width);
  pattern = bench_alloc(size);
  bench_fill_bytes(pattern, size, 42);
  records = bench_alloc(count * width);
  memset(records, 0, count * width);
  for (size_t i = 0; i < count; ++i) {
    uint8_t *at = records + i * width + offset_for(i % 3);
    memcpy(at, pattern, size);
    if (i % 4 == 2) at[0] ^= 0xff;
    if (i % 4 == 3) at[size - 1] ^= 0xff;
  }
  bench_workloads[index].items = count;
  bench_workloads[index].bytes = count * size;
}
static void match_short(double scale) { setup_match(scale, 9, 2); }
static void match_long(double scale) { setup_match(scale, 257, 3); }
static void teardown_match(void) { free(records); free(pattern); }

static uint64_t match_run(int backend) {
  size_t size = width - 7;
  uint64_t sum = 0;
  for (size_t i = 0; i < count; ++i) {
    const uint8_t *row = records + i * width;
    size_t kind = i % 3;
    oak_view_u8 src = {row, (u32)width}, needle = {pattern, (u32)size};
    int yes;
    if (backend == 0) yes = oak_pattern_match(src, needle, (u32)kind);
    else if (backend == 1) yes = memcmp(row + offset_for(kind), pattern, size) == 0;
    else yes = oak_scalar_pattern_match(src, needle, (u32)kind);
    sum = sum * 31 + yes;
  }
  return sum;
}

BenchWorkload bench_workloads[] = {
  {"bytes/find_last_short", {"oak", "c_loop"}, 2, short_setup, run, teardown, 0, 0},
  {"bytes/find_last_long", {"oak", "c_loop"}, 2, long_setup, run, teardown, 0, 0},
  {"bytes/match_short", {"oak", "c_memcmp", "oak_scalar"}, 3, match_short, match_run, teardown_match, 0, 0},
  {"bytes/match_long", {"oak", "c_memcmp", "oak_scalar"}, 3, match_long, match_run, teardown_match, 0, 0},
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
