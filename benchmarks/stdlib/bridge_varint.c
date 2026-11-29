/* varint: Oak LEB128 against a plain C loop. */
#define main oak_bench_unused_main
#include "oak_varint.c"
#undef main
#include "runner.h"

static size_t varint_count, varint_encoded_length;
static uint64_t *varint_values;
static uint8_t *varint_bytes, *varint_reference;

static size_t c_encode(uint8_t *dst, const uint64_t *values, size_t count) {
  size_t at = 0;
  for (size_t i = 0; i < count; ++i) {
    uint64_t v = values[i];
    while (v >= 0x80) { dst[at++] = (uint8_t)(v | 0x80); v >>= 7; }
    dst[at++] = (uint8_t)v;
  }
  return at;
}

static uint64_t c_decode(const uint8_t *src, size_t length, size_t count, int zigzag) {
  size_t at = 0;
  uint64_t acc = UINT64_C(14695981039346656037);
  for (size_t i = 0; i < count; ++i) {
    uint64_t v = 0;
    unsigned shift = 0;
    for (;;) {
      if (at >= length) return 0;
      uint8_t b = src[at++];
      if ((shift == 63 && b > 1) || (shift != 0 && b == 0)) return 0;
      v |= (uint64_t)(b & 0x7F) << shift;
      if (!(b & 0x80)) break;
      shift += 7;
    }
    if (zigzag) v = (v >> 1) ^ (UINT64_C(0) - (v & 1));
    acc = (acc ^ v) * UINT64_C(1099511628211);
  }
  return at == length ? acc : 0;
}

static void varint_setup(double scale) {
  varint_count = bench_scaled(scale, 1000000);
  varint_values = bench_alloc(varint_count * sizeof *varint_values);
  varint_bytes = bench_alloc(varint_count * 10);
  varint_reference = bench_alloc(varint_count * 10);
  bench_fill_varints(varint_values, varint_count, 2);
  varint_encoded_length = c_encode(varint_reference, varint_values, varint_count);
  for (int i = 0; i < bench_workload_count; ++i) {
    bench_workloads[i].items = varint_count;
    bench_workloads[i].bytes = varint_encoded_length;
  }
}

static uint64_t run_encode(int backend) {
  size_t written;
  if (backend == 0) {
    oak_view_u64 values = { varint_values, (u32)varint_count };
    oak_span_u8 dst = { varint_bytes, (u32)(varint_count * 10) };
    written = oak_bench_varint_encode(values, dst);
  } else {
    written = c_encode(varint_bytes, varint_values, varint_count);
  }
  if (written != varint_encoded_length) return 0;
  return bench_fnv_bytes(varint_bytes, written);
}

static uint64_t run_decode(int backend) {
  if (backend == 0) {
    oak_view_u8 src = { varint_reference, (u32)varint_encoded_length };
    return oak_bench_varint_decode(src, (u32)varint_count);
  }
  return c_decode(varint_reference, varint_encoded_length, varint_count, 0);
}

static uint64_t run_decode_signed(int backend) {
  if (backend == 0) {
    oak_view_u8 src = { varint_reference, (u32)varint_encoded_length };
    return oak_bench_varint_decode_signed(src, (u32)varint_count);
  }
  return c_decode(varint_reference, varint_encoded_length, varint_count, 1);
}

static void teardown(void) {
  free(varint_values); free(varint_bytes); free(varint_reference);
  varint_values = NULL;
  varint_bytes = varint_reference = NULL;
}

BenchWorkload bench_workloads[] = {
  { "varint/encode", { "oak", "c_loop" }, 2, varint_setup, run_encode, teardown, 0, 0 },
  { "varint/decode", { "oak", "c_loop" }, 2, varint_setup, run_decode, teardown, 0, 0 },
  { "varint/decode_signed", { "oak", "c_loop" }, 2, varint_setup, run_decode_signed, teardown, 0, 0 },
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
