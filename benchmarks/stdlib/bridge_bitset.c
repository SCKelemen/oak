#define main oak_bench_unused_main
#include "oak_bitset.c"
#undef main
#include "runner.h"
#include <stdbool.h>

static uint8_t *storage;
static size_t byte_count;

static void count_setup(double scale) {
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

static void find_setup(size_t index, size_t length, uint8_t empty) {
  byte_count = length;
  storage = bench_alloc(byte_count);
  memset(storage, empty, byte_count);
  // Put one matching bit in every 4 KiB block and set matching padding.
  for (size_t i = 0; i < byte_count; i += 4096)
    storage[i] ^= (uint8_t)(1u << ((i / 4096) % 8));
  storage[byte_count - 1] ^= 0xe0;
  bench_workloads[index].items = byte_count * 8 - 3;
  bench_workloads[index].bytes = byte_count;
}

static void set_setup(double scale) { find_setup(1, bench_scaled(scale, 1 << 20), 0); }
static void clear_setup(double scale) { find_setup(2, bench_scaled(scale, 1 << 20), 255); }

static uint64_t run_set(int backend) {
  (void)backend;
  return oak_bench_find_sum((oak_view_u8){storage, (u32)byte_count}, (u32)bench_workloads[1].items, true);
}

static uint64_t run_clear(int backend) {
  (void)backend;
  return oak_bench_find_sum((oak_view_u8){storage, (u32)byte_count}, (u32)bench_workloads[2].items, false);
}

static void teardown(void) { free(storage); }

BenchWorkload bench_workloads[] = {
  {"bitset/count", {"oak"}, 1, count_setup, run_count, teardown, 0, 0},
  {"bitset/find_set", {"oak"}, 1, set_setup, run_set, teardown, 0, 0},
  {"bitset/find_clear", {"oak"}, 1, clear_setup, run_clear, teardown, 0, 0},
};
const int bench_workload_count = 3;
