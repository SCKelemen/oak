#define main oak_bench_unused_main
#include "oak_bufio.c"
#undef main
#include "runner.h"

static uint8_t *data;
static size_t length;

static void setup(double scale, const size_t *widths, size_t n, int index) {
  size_t cycle = 0;
  for (size_t i = 0; i < n; i++) cycle += widths[i];
  size_t repeats = bench_scaled(scale, 4194304 / cycle);
  length = repeats * cycle;
  data = bench_alloc(length);
  memset(data, 'x', length);
  size_t end = 0;
  for (size_t i = 0; i < repeats * n; i++) {
    size_t width = widths[i % n];
    end += width;
    data[end - 1] = '\n';
    if (i % 2 && width > 1) data[end - 2] = '\r';
  }
  bench_workloads[index].items = repeats * n;
  bench_workloads[index].bytes = length;
}

static void short_lines(double scale) { setup(scale, (size_t[]){32}, 1, 0); }
static void long_lines(double scale) { setup(scale, (size_t[]){4096}, 1, 1); }
static void setup_mixed(double scale, int index) {
  static const size_t widths[] = {1, 15, 31, 32, 33, 63, 64, 65, 95, 96, 97, 255, 1025, 4097};
  setup(scale, widths, sizeof widths / sizeof widths[0], index);
}
static void mixed_lines(double scale) { setup_mixed(scale, 2); }
static void mixed_reader(double scale) { setup_mixed(scale, 3); }
static void teardown(void) { free(data); }

static uint64_t scan(int backend) {
  if (backend == 0) return oak_scan((oak_view_u8){data, (u32)length});
  uint64_t sum = 0;
  size_t at = 0;
  while (at < length) {
    const uint8_t *lf = memchr(data + at, '\n', length - at);
    size_t stop = lf ? (size_t)(lf - data) : length;
    sum = sum * 31 + (stop - at) - (stop > at && data[stop - 1] == '\r');
    at = stop + (lf != NULL);
  }
  return sum;
}

static uint64_t buffered(int backend) {
  (void)backend;
  return oak_buffered((oak_view_u8){data, (u32)length});
}

BenchWorkload bench_workloads[] = {
  {"bufio/short", {"oak", "c_memchr"}, 2, short_lines, scan, teardown, 0, 0},
  {"bufio/long", {"oak", "c_memchr"}, 2, long_lines, scan, teardown, 0, 0},
  {"bufio/mixed", {"oak", "c_memchr"}, 2, mixed_lines, scan, teardown, 0, 0},
  {"bufio/reader_mixed", {"oak"}, 1, mixed_reader, buffered, teardown, 0, 0},
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
