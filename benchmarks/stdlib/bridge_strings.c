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
  bench_workloads[12].items = match_count;
  bench_workloads[12].bytes = match_count * record_width;
}

static uint64_t run_index_rune(int backend) {
  (void)backend;
  static const u32 targets[] = {'/', 'x', 0xe9, 0xea};
  uint64_t sum = 0;
  for (size_t i = 0; i < match_count; ++i)
    sum = 31 * sum + oak_bench_index_rune(match_rows[i], targets[(i / 4) % 4]);
  return sum;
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

// Rotate through equality, a proper prefix, and early and late differences.
static string order_key;
static void order_setup(double scale, size_t width, BenchWorkload *work) {
  static uint8_t key[257];
  memset(key, 'm', width);
  key[2] = 0xc3;
  key[3] = 0xa9;
  order_key = checked_string(key, width);
  match_count = bench_scaled(scale, 16384);
  match_storage = bench_alloc(match_count * width);
  match_rows = bench_alloc(match_count * sizeof *match_rows);
  size_t bytes = 0;
  for (size_t i = 0; i < match_count; ++i) {
    uint8_t *row = match_storage + i * width;
    memcpy(row, key, width);
    size_t n = width - (i % 4 == 1);
    if (i % 4 == 2) row[0] = 'a';
    if (i % 4 == 3) row[n-1] = 'z';
    match_rows[i] = checked_string(row, n);
    bytes += n;
  }
  work->items = match_count;
  work->bytes = bytes;
}

static void short_order_setup(double scale) { order_setup(scale, 15, &bench_workloads[10]); }
static void long_order_setup(double scale) { order_setup(scale, 257, &bench_workloads[11]); }

static uint64_t run_order(int backend) {
  uint64_t sum = 0;
  for (size_t i = 0; i < match_count; ++i) {
    string row = match_rows[i];
    int sign;
    if (backend == 0) sign = oak_bench_order(row, order_key);
    else if (backend == 1) sign = oak_bench_scalar_order(row, order_key);
    else {
      size_t n = row.len < order_key.len ? row.len : order_key.len;
      int d = memcmp(row.data, order_key.data, n);
      sign = d ? (d > 0) - (d < 0) : (row.len > order_key.len) - (row.len < order_key.len);
    }
    sum = 31 * sum + (uint64_t)(sign + 1);
  }
  return sum;
}

static oak_view_u8 transcode_src;
static oak_span_u16 transcode_dst;
static oak_span_u32 transcode_dst32;
static uint8_t *transcode_storage;
static uint16_t *transcode_units;

static size_t transcode_input(double scale, const char *pattern, BenchWorkload *work) {
  size_t width = strlen(pattern);
  size_t copies = bench_scaled(scale, 128u << 10) / width;
  if (copies == 0) copies = 1;
  size_t bytes = copies * width;
  transcode_storage = bench_alloc(bytes);
  for (size_t i = 0; i < copies; ++i) memcpy(transcode_storage + i*width, pattern, width);
  transcode_src = (oak_view_u8){transcode_storage, (u32)bytes};
  work->items = work->bytes = bytes;
  return copies;
}

static void transcode_setup(double scale, const char *pattern, const uint16_t *units,
                            size_t unit_count, BenchWorkload *work) {
  size_t copies = transcode_input(scale, pattern, work);
  size_t count = copies * unit_count;
  transcode_units = bench_alloc(count * sizeof *transcode_units);
  transcode_dst = (oak_span_u16){transcode_units, (u32)count};
  memset(transcode_units, 0xa5, count * sizeof *transcode_units);
  if (oak_bench_utf16(transcode_dst, transcode_src) != count) abort();
  for (size_t i = 0; i < copies; ++i)
    if (memcmp(transcode_units + i*unit_count, units, unit_count * sizeof *units)) abort();
}

static void ascii_utf16_setup(double scale) {
  static const uint16_t units[] = {'A'};
  transcode_setup(scale, "A", units, 1, &bench_workloads[5]);
}

static void mixed_utf16_setup(double scale) {
  static const uint16_t units[] = {'h','e','l','l','o',' ',0x03bb,0x4e16,0xd83d,0xde42,'!'};
  transcode_setup(scale, "hello λ世🙂!", units, sizeof units / sizeof *units, &bench_workloads[6]);
}

static void short_ascii_utf16_setup(double scale) {
  static const uint16_t units[] = {'a','a',0x03bb};
  transcode_setup(scale, "aaλ", units, sizeof units / sizeof *units, &bench_workloads[9]);
}

static const char supplementary[] = "🙂🚀🧭🌍";

static void supplementary_utf16_setup(double scale) {
  static const uint16_t units[] = {0xd83d,0xde42,0xd83d,0xde80,0xd83e,0xdded,0xd83c,0xdf0d};
  transcode_setup(scale, supplementary, units, sizeof units / sizeof *units, &bench_workloads[7]);
}

static void supplementary_utf32_setup(double scale) {
  static const uint32_t units[] = {0x1f642,0x1f680,0x1f9ed,0x1f30d};
  size_t copies = transcode_input(scale, supplementary, &bench_workloads[8]);
  size_t width = sizeof units / sizeof *units;
  size_t count = copies * width;
  uint32_t *out = bench_alloc(count * sizeof *out);
  transcode_dst32 = (oak_span_u32){out, (u32)count};
  memset(out, 0xa5, count * sizeof *out);
  if (oak_bench_utf32(transcode_dst32, transcode_src) != count) abort();
  for (size_t i = 0; i < copies; ++i)
    if (memcmp(out + i*width, units, sizeof units)) abort();
}

static uint64_t run_utf32(int backend) {
  (void)backend;
  u32 n = oak_bench_utf32(transcode_dst32, transcode_src);
  if (n != transcode_dst32.len) abort();
  return ((uint64_t)n << 32) | transcode_dst32.base[n-1];
}

static void utf32_teardown(void) { free(transcode_storage); free(transcode_dst32.base); }

static uint64_t run_utf16(int backend) {
  (void)backend;
  u32 n = oak_bench_utf16(transcode_dst, transcode_src);
  if (n != transcode_dst.len) abort();
  return ((uint64_t)n << 32) | transcode_units[n-1];
}

static void transcode_teardown(void) { free(transcode_storage); free(transcode_units); }

BenchWorkload bench_workloads[] = {
  { "strings/utf8_validate", { "oak" }, 1, strings_setup, run_validate, teardown, 0, 0 },
  { "strings/utf8_scan", { "oak" }, 1, strings_setup, run_scan, teardown, 0, 0 },
  { "strings/parse_u64", { "oak" }, 1, strings_setup, run_parse, teardown, 0, 0 },
  { "strings/append_u64", { "oak" }, 1, strings_setup, run_append, teardown, 0, 0 },
  { "strings/match_ends", { "oak", "oak_checked_views" }, 2, match_setup, run_match, match_teardown, 0, 0 },
  { "strings/utf16_ascii", { "oak" }, 1, ascii_utf16_setup, run_utf16, transcode_teardown, 0, 0 },
  { "strings/utf16_mixed", { "oak" }, 1, mixed_utf16_setup, run_utf16, transcode_teardown, 0, 0 },
  { "strings/utf16_supplementary", { "oak" }, 1, supplementary_utf16_setup, run_utf16, transcode_teardown, 0, 0 },
  { "strings/utf32_supplementary", { "oak" }, 1, supplementary_utf32_setup, run_utf32, utf32_teardown, 0, 0 },
  { "strings/utf16_short_ascii_runs", { "oak" }, 1, short_ascii_utf16_setup, run_utf16, transcode_teardown, 0, 0 },
  { "strings/order_short", { "oak", "oak_scalar", "c_memcmp" }, 3, short_order_setup, run_order, match_teardown, 0, 0 },
  { "strings/order_long", { "oak", "oak_scalar", "c_memcmp" }, 3, long_order_setup, run_order, match_teardown, 0, 0 },
  { "strings/index_rune", { "oak" }, 1, match_setup, run_index_rune, match_teardown, 0, 0 },
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
