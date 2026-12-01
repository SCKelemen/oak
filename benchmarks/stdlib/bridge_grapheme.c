#include "oak_grapheme.c"
#include "runner.h"

static oak_view_u8 text;
static uint8_t *input;

static void setup(double scale) {
  static const char pattern[] = "ready 12345678\r\n";
  size_t records = bench_scaled(scale, 4096);
  size_t width = sizeof(pattern) - 1;
  input = bench_alloc(records * width);
  for (size_t i = 0; i < records; ++i) memcpy(input + i * width, pattern, width);
  text = (oak_view_u8){input, (u32)(records * width)};
  bench_workloads[0].bytes = bench_workloads[0].items = text.len;
}

static uint64_t count(int backend) {
  (void)backend;
  return oak_bench_count(text);
}

static void teardown(void) {
  free(input);
}

BenchWorkload bench_workloads[] = {
  {"grapheme/count_ascii_crlf", {"oak"}, 1, setup, count, teardown, 0, 0},
};
const int bench_workload_count = 1;
