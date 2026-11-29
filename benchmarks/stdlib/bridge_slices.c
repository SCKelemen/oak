#define main oak_bench_unused_main
#include "oak_slices.c"
#undef main
#include "runner.h"

enum { width = 40, pattern_len = 32 };
static uint32_t pattern[pattern_len], *records;
static size_t count;

static void setup(double scale) {
  count = bench_scaled(scale, 32768);
  records = bench_alloc(count * width * sizeof *records);
  uint64_t state = 42;
  for (size_t j = 0; j < pattern_len; ++j) pattern[j] = (uint32_t)bench_next(&state);
  for (size_t i = 0; i < count; ++i) {
    uint32_t *at = records + i * width + (i % 9);
    memcpy(at, pattern, sizeof pattern);
    if (i % 4 == 2) at[0] ^= 0x10000;
    if (i % 4 == 3) at[pattern_len - 1] ^= 0x10000;
  }
  bench_workloads[0].items = count;
  bench_workloads[0].bytes = count * sizeof pattern;
}

static uint64_t run(int backend) {
  uint64_t sum = 0;
  oak_view_u32 pat = {pattern, pattern_len};
  for (size_t i = 0; i < count; ++i) {
    uint32_t *row = records + i * width;
    u32 at = (u32)(i % 9);
    int hit;
    if (backend == 0) hit = oak_match_view((oak_view_u32){row, width}, pat, at);
    else if (backend == 1) hit = oak_match_span((oak_span_u32){row, width}, pat, at);
    else hit = memcmp(row + at, pattern, sizeof pattern) == 0;
    sum = 31 * sum + hit;
  }
  return sum;
}

static void teardown(void) { free(records); }

BenchWorkload bench_workloads[] = {
  {"slices/match_u32", {"oak", "oak_span", "c_memcmp"}, 3, setup, run, teardown, 0, 0},
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
