#define main oak_bench_unused_main
#include "oak_bitset.c"
#undef main
#include "runner.h"

static uint8_t *storage;
static size_t byte_count;

static void setup(double scale) {
  byte_count = bench_scaled(scale, 1 << 20);
  storage = bench_alloc(byte_count);
  bench_fill_bytes(storage, byte_count, 42);
  storage[byte_count - 1] |= 0xe0;
  bench_workloads[0].items = byte_count * 8 - 3;
  bench_workloads[0].bytes = byte_count;
}

static uint64_t run_count(int backend) {
  (void)backend;
  return oak_bench_count((oak_view_u8){storage, (u32)byte_count}, (u32)bench_workloads[0].items);
}

static void teardown(void) { free(storage); }

BenchWorkload bench_workloads[] = {
  {"bitset/count", {"oak"}, 1, setup, run_count, teardown, 0, 0},
};
const int bench_workload_count = 1;
