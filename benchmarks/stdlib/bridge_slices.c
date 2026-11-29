#define main oak_bench_unused_main
#include "oak_slices.c"
#undef main
#include "runner.h"

enum { width = 40, pattern_len = 32 };
static uint32_t pattern[pattern_len], *records;
static size_t count;

enum { match_job, equal_job };

static void setup_records(double scale, int job) {
  count = bench_scaled(scale, 32768);
  records = bench_alloc(count * width * sizeof *records);
  uint64_t state = 42;
  for (size_t j = 0; j < pattern_len; ++j) pattern[j] = (uint32_t)bench_next(&state);
  size_t elements = 0;
  for (size_t i = 0; i < count; ++i) {
    uint32_t *at = records + i * width + (i % 9);
    memcpy(at, pattern, sizeof pattern);
    size_t n = job == equal_job ? i % (pattern_len + 1) : pattern_len;
    if (n && i % 4 == 2) at[0] ^= 0x10000;
    if (n && i % 4 == 3) at[n - 1] ^= 0x10000;
    elements += n;
  }
  bench_workloads[job].items = count;
  bench_workloads[job].bytes = elements * sizeof *pattern;
}

static void setup_match(double scale) { setup_records(scale, match_job); }
static void setup_equal(double scale) { setup_records(scale, equal_job); }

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

static uint64_t run_equal(int backend) {
  uint64_t sum = 0;
  for (size_t i = 0; i < count; ++i) {
    uint32_t *left = records + i * width + i % 9;
    u32 n = (u32)(i % (pattern_len + 1));
    u32 m = i % 5 == 0 ? (n + 1) % (pattern_len + 1) : n;
    oak_view_u32 right = {pattern, m};
    int hit;
    if (backend == 0) hit = oak_equal_view((oak_view_u32){left, n}, right);
    else if (backend == 1) hit = oak_equal_span((oak_span_u32){left, n}, right);
    else hit = n == m && memcmp(left, pattern, n * sizeof *left) == 0;
    sum = 31 * sum + hit;
  }
  return sum;
}

BenchWorkload bench_workloads[] = {
  [match_job] = {"slices/match_u32", {"oak", "oak_span", "c_memcmp"}, 3, setup_match, run, teardown, 0, 0},
  [equal_job] = {"slices/equal_u32", {"oak", "oak_span", "c_memcmp"}, 3, setup_equal, run_equal, teardown, 0, 0},
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
