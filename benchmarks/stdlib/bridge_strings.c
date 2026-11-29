/* strings: UTF-8 validation and scanning, decimal parsing and formatting. */
#define main oak_bench_unused_main
#include "oak_strings.c"
#undef main
#include "runner.h"

static size_t utf8_length, decimal_count, decimal_text_length;
static uint8_t *utf8_text, *decimal_text, *decimal_out;
static uint64_t *decimal_values;

static void strings_setup(double scale) {
  size_t capacity = bench_scaled(scale, 32u << 20);
  utf8_text = bench_alloc(capacity);
  utf8_length = bench_fill_utf8(utf8_text, capacity, 8);
  decimal_count = bench_scaled(scale, 1000000);
  decimal_values = bench_alloc(decimal_count * sizeof *decimal_values);
  bench_fill_decimals(decimal_values, decimal_count, 9);
  decimal_text = bench_alloc(decimal_count * 21);
  decimal_out = bench_alloc(decimal_count * 21);
  decimal_text_length = bench_write_decimals(decimal_text, decimal_values, decimal_count);
  bench_workloads[0].items = utf8_length; bench_workloads[0].bytes = utf8_length;
  bench_workloads[1].items = utf8_length; bench_workloads[1].bytes = utf8_length;
  bench_workloads[2].items = decimal_count; bench_workloads[2].bytes = decimal_text_length;
  bench_workloads[3].items = decimal_count; bench_workloads[3].bytes = decimal_text_length;
}

static uint64_t run_validate(int backend) {
  (void)backend;
  oak_view_u8 src = { utf8_text, (u32)utf8_length };
  return oak_bench_utf8_validate(src) == oak_Bool_True ? 1 : 0;
}

static uint64_t run_scan(int backend) {
  (void)backend;
  oak_view_u8 src = { utf8_text, (u32)utf8_length };
  return oak_bench_utf8_scan(src);
}

static uint64_t run_parse(int backend) {
  (void)backend;
  oak_view_u8 src = { decimal_text, (u32)decimal_text_length };
  return oak_bench_parse_u64(src);
}

static uint64_t run_append(int backend) {
  (void)backend;
  oak_view_u64 values = { decimal_values, (u32)decimal_count };
  oak_span_u8 dst = { decimal_out, (u32)(decimal_count * 21) };
  u32 n = oak_bench_append_u64(values, dst);
  return bench_fnv_bytes(decimal_out, n);
}

static void teardown(void) {
  free(utf8_text); free(decimal_text); free(decimal_out); free(decimal_values);
  utf8_text = decimal_text = decimal_out = NULL;
  decimal_values = NULL;
}

enum { record_width = 1024 };
static uint8_t end_pattern[] = {0xc3, 0xa9, '/', 'o', 'a', 'k'};
static string *match_rows, match_pattern;
static uint8_t *match_storage;
static size_t match_count;

// The C bridge owns the backing storage. Admit each immutable string once in setup.
static string checked_string(uint8_t *data, size_t len) {
  if (!oak_bench_utf8_validate((oak_view_u8){data, (u32)len})) abort();
  return (string){data, (u32)len};
}

static void match_setup(double scale) {
  match_count = bench_scaled(scale, 16384);
  match_rows = bench_alloc(match_count * sizeof *match_rows);
  match_storage = bench_alloc(match_count * record_width);
  match_pattern = checked_string(end_pattern, sizeof end_pattern);
  for (size_t i = 0; i < match_count; i++) {
    uint8_t *row = match_storage + i * record_width;
    for (size_t j = 0; j < record_width; j += 2) { row[j] = 0xc3; row[j+1] = 0xa9; }
    size_t at = i % 2 ? record_width - sizeof end_pattern : 0;
    memcpy(row + at, end_pattern, sizeof end_pattern);
    if (i % 4 >= 2) row[at + sizeof end_pattern - 1] = 'x';
    match_rows[i] = checked_string(row, record_width);
  }
  bench_workloads[4].items = match_count;
  bench_workloads[4].bytes = match_count * sizeof end_pattern;
}

static uint64_t run_match(int backend) {
  uint64_t sum = 0;
  for (size_t i = 0; i < match_count; i++) {
    Bool suffix = (Bool)(i % 2);
    Bool hit = backend ? oak_bench_checked_end(oak_str_bytes(match_rows[i]), oak_str_bytes(match_pattern), suffix)
                       : oak_bench_match_end(match_rows[i], match_pattern, suffix);
    sum = 31 * sum + hit;
  }
  return sum;
}
static void match_teardown(void) { free(match_rows); free(match_storage); }

BenchWorkload bench_workloads[] = {
  { "strings/utf8_validate", { "oak" }, 1, strings_setup, run_validate, teardown, 0, 0 },
  { "strings/utf8_scan", { "oak" }, 1, strings_setup, run_scan, teardown, 0, 0 },
  { "strings/parse_u64", { "oak" }, 1, strings_setup, run_parse, teardown, 0, 0 },
  { "strings/append_u64", { "oak" }, 1, strings_setup, run_append, teardown, 0, 0 },
  { "strings/match_ends", { "oak", "oak_checked_views" }, 2, match_setup, run_match, match_teardown, 0, 0 },
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
