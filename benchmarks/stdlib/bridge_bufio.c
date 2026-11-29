#define main oak_bench_unused_main
#include "oak_bufio.c"
#undef main
#include "runner.h"

static uint8_t *data;
static size_t length;

static void setup(double scale, size_t width, int index) {
  size_t count = bench_scaled(scale, 4194304 / width);
  length = count * width;
  data = bench_alloc(length);
  memset(data, 'x', length);
  for (size_t i = 0; i < count; i++) {
    size_t end = (i + 1) * width;
    data[end - 1] = '\n';
    if (i % 2) data[end - 2] = '\r';
  }
  bench_workloads[index].items = count;
  bench_workloads[index].bytes = length;
}

static void short_lines(double scale) { setup(scale, 32, 0); }
static void long_lines(double scale) { setup(scale, 4096, 1); }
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

BenchWorkload bench_workloads[] = {
  {"bufio/short", {"oak", "c_memchr"}, 2, short_lines, scan, teardown, 0, 0},
  {"bufio/long", {"oak", "c_memchr"}, 2, long_lines, scan, teardown, 0, 0},
};
const int bench_workload_count = 2;
