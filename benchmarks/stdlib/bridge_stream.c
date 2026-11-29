#define main oak_bench_unused_main
#include "oak_stream.c"
#undef main
#include "runner.h"

static uint8_t *input;
static size_t length;

static void setup(double scale) {
  size_t frames = bench_scaled(scale, 16384);
  length = frames * 257;
  input = bench_alloc(length);
  bench_fill_bytes(input, length, 42);
  bench_workloads[0].items = frames;
  bench_workloads[0].bytes = length;
}

static size_t limited_read(size_t *pos, uint64_t *left, uint8_t *dst, size_t capacity) {
  size_t n = *left < capacity ? (size_t)*left : capacity;
  if (n > length - *pos) n = length - *pos;
  if (n == 0) return 0;
  memcpy(dst, input + *pos, n);
  *pos += n;
  *left -= n;
  return n;
}

static uint64_t run(int backend) {
  if (backend == 0) return oak_limited_frames((oak_view_u8){input, (u32)length});
  uint8_t chunk[64];
  size_t pos = 0;
  uint64_t sum = 0;
  while (pos < length) {
    uint64_t left = 257;
    size_t n;
    while ((n = limited_read(&pos, &left, chunk, sizeof chunk)) != 0)
      sum = sum * 31 + chunk[0] + chunk[n - 1];
  }
  return sum;
}

static void teardown(void) { free(input); }

BenchWorkload bench_workloads[] = {
  {"stream/limited_frames", {"oak", "c_memcpy"}, 2, setup, run, teardown, 0, 0},
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
