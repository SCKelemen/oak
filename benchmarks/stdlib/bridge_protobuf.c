#define main oak_bench_unused_main
#include "oak_protobuf.c"
#undef main
#include "runner.h"

static size_t count, wire_size;
static uint32_t *fields;
static uint64_t *values;
static uint8_t *wire;

static void setup(double scale) {
  static const uint32_t numbers[] = {1, 16, 2048, 262144, 536870911};
  uint64_t state = 71;
  count = bench_scaled(scale, 262144);
  fields = bench_alloc(count * sizeof *fields);
  values = bench_alloc(count * sizeof *values);
  wire_size = 0;
  for (size_t i = 0; i < count; ++i) {
    size_t slot = i % 5;
    fields[i] = numbers[slot];
    values[i] = bench_next(&state);
    wire_size += 9 + slot;
  }
  wire = bench_alloc(wire_size);
  bench_workloads[0].items = count;
  bench_workloads[0].bytes = wire_size;
}

static size_t c_put_fields(uint8_t *dst, size_t capacity) {
  size_t at = 0;
  for (size_t i = 0; i < count; ++i) {
    uint32_t field = fields[i];
    if (!field || field > 536870911) return 0;
    uint32_t tag = (field << 3) | 1;
    uint8_t header[5];
    size_t n = 0;
    while (tag >= 128) {
      header[n++] = (uint8_t)(tag | 128);
      tag >>= 7;
    }
    header[n++] = (uint8_t)tag;
    if (capacity - at < n + 8) return 0;
    memcpy(dst + at, header, n);
    at += n;
    uint64_t value = values[i];
    for (unsigned j = 0; j < 8; ++j) dst[at++] = (uint8_t)(value >> (8 * j));
  }
  return at;
}

static uint64_t run(int backend) {
  size_t n = backend == 0
    ? oak_bench_put_fixed64((oak_span_u8){wire, (u32)wire_size}, (oak_view_u32){fields, (u32)count},
                            (oak_view_u64){values, (u32)count})
    : c_put_fields(wire, wire_size);
  return n == wire_size ? bench_fnv_bytes(wire, n) : 0;
}

static void teardown(void) {
  free(fields);
  free(values);
  free(wire);
}

static void setup_repeated(double scale) {
  size_t records = bench_scaled(scale, 131072);
  wire_size = 9 * records;
  wire = bench_alloc(wire_size);
  for (size_t i = 0; i < records; ++i) {
    uint8_t record[] = {16, 7, 10, 0, 10, 3, (uint8_t)i, (uint8_t)(i >> 8), (uint8_t)(i >> 16)};
    memcpy(wire + 9 * i, record, sizeof record);
  }
  bench_workloads[1].items = 2 * records;
  bench_workloads[1].bytes = wire_size;
}

static uint64_t run_repeated(int backend) {
  (void)backend;
  return oak_bench_next_bytes((oak_view_u8){wire, (u32)wire_size});
}

static void teardown_repeated(void) { free(wire); }

BenchWorkload bench_workloads[] = {
  {"protobuf/put_fixed64", {"oak", "c_loop"}, 2, setup, run, teardown, 0, 0},
  {"protobuf/next_bytes", {"oak"}, 1, setup_repeated, run_repeated, teardown_repeated, 0, 0},
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
