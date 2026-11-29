/* strconv: decimal parsing and formatting of u64 and i64 at an offset. */
#define main oak_bench_unused_main
#include "oak_strconv.c"
#undef main
#include "runner.h"

static size_t decimal_count, decimal_text_length;
static uint8_t *decimal_text, *decimal_out;
static uint64_t *decimal_values;

static void strconv_setup(double scale) {
  decimal_count = bench_scaled(scale, 1000000);
  decimal_values = bench_alloc(decimal_count * sizeof *decimal_values);
  bench_fill_decimals(decimal_values, decimal_count, 9);
  decimal_text = bench_alloc(decimal_count * 21);
  decimal_out = bench_alloc(decimal_count * 21);
  decimal_text_length = bench_write_decimals(decimal_text, decimal_values, decimal_count);
  for (int i = 0; i < 4; i++) {
    bench_workloads[i].items = decimal_count;
    bench_workloads[i].bytes = decimal_text_length;
  }
}

static uint64_t run_parse_u64(int backend) {
  (void)backend;
  oak_view_u8 src = { decimal_text, (u32)decimal_text_length };
  return oak_bench_parse_u64(src);
}

static uint64_t run_parse_i64(int backend) {
  (void)backend;
  oak_view_u8 src = { decimal_text, (u32)decimal_text_length };
  return oak_bench_parse_i64(src);
}

static uint64_t run_format_u64(int backend) {
  (void)backend;
  oak_view_u64 values = { decimal_values, (u32)decimal_count };
  oak_span_u8 dst = { decimal_out, (u32)(decimal_count * 21) };
  u32 n = oak_bench_format_u64(values, dst);
  return bench_fnv_bytes(decimal_out, n);
}

static uint64_t run_format_i64(int backend) {
  (void)backend;
  oak_view_u64 values = { decimal_values, (u32)decimal_count };
  oak_span_u8 dst = { decimal_out, (u32)(decimal_count * 21) };
  u32 n = oak_bench_format_i64(values, dst);
  return bench_fnv_bytes(decimal_out, n);
}

static void teardown(void) {
  free(decimal_text); free(decimal_out); free(decimal_values);
  decimal_text = decimal_out = NULL;
  decimal_values = NULL;
}

BenchWorkload bench_workloads[] = {
  { "strconv/parse_u64", { "oak" }, 1, strconv_setup, run_parse_u64, teardown, 0, 0 },
  { "strconv/parse_i64", { "oak" }, 1, strconv_setup, run_parse_i64, teardown, 0, 0 },
  { "strconv/format_u64", { "oak" }, 1, strconv_setup, run_format_u64, teardown, 0, 0 },
  { "strconv/format_i64", { "oak" }, 1, strconv_setup, run_format_i64, teardown, 0, 0 },
};
const int bench_workload_count = 4;
