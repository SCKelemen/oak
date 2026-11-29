/* uuid: version 7 generation plus text formatting, format (scalar and over
   the portable vectors) and parse over a random corpus, version 4 and
   monotonic version 7 generation one value at a time and in batches. Each generated or converted workload also runs a
   plain C implementation of the same operation (`c_plain`): the ceiling the
   generated C should reach. The runner requires every backend's checksum to
   agree, so the C references are checked against Oak before any timing. */
#define main oak_bench_unused_main
#include "oak_uuid.c"
#undef main
#include "runner.h"

/* The monotonic generator's state is two words, sixteen bytes: it and the
   xoshiro state (thirty-two bytes) fit one cache line together. */
_Static_assert(sizeof(oak_uuid__UuidV7State) == 16, "UuidV7State is two 64-bit words");

static size_t uuid_count;
static uint8_t *uuid_text, *uuid_raw, *uuid_corpus_text, *uuid_out;

/* ---- the plain C references ---------------------------------------------- */

typedef struct { uint64_t s[4]; } c_xoshiro;

static inline uint64_t c_rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static c_xoshiro c_seed(uint64_t seed) {
  c_xoshiro x;
  for (int i = 0; i < 4; ++i) {
    uint64_t z = seed + (uint64_t)(i + 1) * UINT64_C(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    x.s[i] = z ^ (z >> 31);
  }
  return x;
}

static inline uint64_t c_next(c_xoshiro *x) {
  uint64_t result = c_rotl(x->s[1] * 5, 7) * 9, t = x->s[1] << 17;
  x->s[2] ^= x->s[0]; x->s[3] ^= x->s[1]; x->s[1] ^= x->s[2]; x->s[0] ^= x->s[3];
  x->s[2] ^= t; x->s[3] = c_rotl(x->s[3], 45);
  return result;
}

static inline void c_put_words(uint8_t *dst, uint64_t high, uint64_t low) {
  for (int i = 0; i < 8; ++i) { dst[i] = (uint8_t)(high >> (56 - 8 * i)); dst[8 + i] = (uint8_t)(low >> (56 - 8 * i)); }
}

static const char c_hex[16] = "0123456789abcdef";
static const int c_offsets[16] = { 0, 2, 4, 6, 9, 11, 14, 16, 19, 21, 24, 26, 28, 30, 32, 34 };
static uint8_t c_values[256];

static inline void c_format(uint8_t *dst, const uint8_t *src) {
  for (int i = 0; i < 16; ++i) { dst[c_offsets[i]] = (uint8_t)c_hex[src[i] >> 4]; dst[c_offsets[i] + 1] = (uint8_t)c_hex[src[i] & 15]; }
  dst[8] = dst[13] = dst[18] = dst[23] = '-';
}

static inline int c_parse(uint8_t *dst, const uint8_t *src) {
  unsigned bad = (unsigned)(src[8] ^ '-') | (unsigned)(src[13] ^ '-') | (unsigned)(src[18] ^ '-') | (unsigned)(src[23] ^ '-');
  uint8_t value[16];
  for (int i = 0; i < 16; ++i) {
    unsigned high = c_values[src[c_offsets[i]]], low = c_values[src[c_offsets[i] + 1]];
    bad |= (high | low) & 16;
    value[i] = (uint8_t)(high << 4 | low);
  }
  if (bad) return 0;
  memcpy(dst, value, 16);
  return 1;
}

static uint64_t c_v4(uint64_t seed) {
  c_xoshiro x = c_seed(seed);
  for (size_t i = 0; i < uuid_count; ++i) {
    uint64_t high = c_next(&x), low = c_next(&x);
    c_put_words(uuid_out + i * 16, (high & ~UINT64_C(0xF000)) | UINT64_C(0x4000), (low & (~UINT64_C(0) >> 2)) | (UINT64_C(1) << 63));
  }
  return bench_fnv_bytes(uuid_out, uuid_count * 16);
}

static uint64_t c_v7_monotonic(uint64_t seed, uint64_t start) {
  c_xoshiro x = c_seed(seed);
  uint64_t millis = 0, counter = 0;
  for (size_t i = 0; i < uuid_count; ++i) {
    uint64_t now = start + i / 8, draw = c_next(&x), tail = c_next(&x) >> 32;
    if (now > millis) { millis = now; counter = draw & ((UINT64_C(1) << 41) - 1); }
    else if (counter < (UINT64_C(1) << 42) - 1) counter++;
    else { millis++; counter = draw & ((UINT64_C(1) << 41) - 1); }
    c_put_words(uuid_out + i * 16, millis << 16 | 0x7000 | counter >> 30, UINT64_C(1) << 63 | (counter & ((UINT64_C(1) << 30) - 1)) << 32 | tail);
  }
  return bench_fnv_bytes(uuid_out, uuid_count * 16);
}

/* ---- workloads ------------------------------------------------------------ */

static void uuid_setup(double scale) {
  uuid_count = bench_scaled(scale, 1000000);
  uuid_text = bench_alloc(uuid_count * 36);
  uuid_raw = bench_alloc(uuid_count * 16);
  uuid_corpus_text = bench_alloc(uuid_count * 36);
  uuid_out = bench_alloc(uuid_count * 16);
  bench_fill_bytes(uuid_raw, uuid_count * 16, 8);
  for (int i = 0; i < 256; ++i) c_values[i] = 16;
  for (int i = 0; i < 10; ++i) c_values['0' + i] = (uint8_t)i;
  for (int i = 0; i < 6; ++i) { c_values['a' + i] = (uint8_t)(10 + i); c_values['A' + i] = (uint8_t)(10 + i); }
  oak_view_u8 src = { uuid_raw, (u32)(uuid_count * 16) };
  oak_span_u8 dst = { uuid_corpus_text, (u32)(uuid_count * 36) };
  if (oak_bench_uuid_format(src, (u32)uuid_count, dst) != uuid_count * 36) { fprintf(stderr, "uuid setup failed\n"); exit(1); }
  for (int i = 0; i < bench_workload_count; ++i) {
    bench_workloads[i].items = uuid_count;
    bench_workloads[i].bytes = uuid_count * (i < 3 ? 36 : 16);
  }
}

static uint64_t run_uuid(int backend) {
  (void)backend;
  oak_span_u8 dst = { uuid_text, (u32)(uuid_count * 36) };
  u32 n = oak_bench_uuid_v7_format(7, UINT64_C(1700000000000), (u32)uuid_count, dst);
  return bench_fnv_bytes(uuid_text, n);
}

static uint64_t run_format(int backend) {
  if (backend == 1) {
    for (size_t i = 0; i < uuid_count; ++i) c_format(uuid_text + i * 36, uuid_raw + i * 16);
    return bench_fnv_bytes(uuid_text, uuid_count * 36);
  }
  oak_view_u8 src = { uuid_raw, (u32)(uuid_count * 16) };
  oak_span_u8 dst = { uuid_text, (u32)(uuid_count * 36) };
  u32 n = oak_bench_uuid_format(src, (u32)uuid_count, dst);
  return bench_fnv_bytes(uuid_text, n);
}

static uint64_t run_format_simd(int backend) {
  if (backend == 1) return run_format(1);
  oak_view_u8 src = { uuid_raw, (u32)(uuid_count * 16) };
  oak_span_u8 dst = { uuid_text, (u32)(uuid_count * 36) };
  u32 n = oak_bench_uuid_format_simd(src, (u32)uuid_count, dst);
  return bench_fnv_bytes(uuid_text, n);
}

static uint64_t run_parse(int backend) {
  if (backend == 1) {
    for (size_t i = 0; i < uuid_count; ++i) if (!c_parse(uuid_out + i * 16, uuid_corpus_text + i * 36)) return 0;
    return bench_fnv_bytes(uuid_out, uuid_count * 16);
  }
  oak_view_u8 src = { uuid_corpus_text, (u32)(uuid_count * 36) };
  oak_span_u8 dst = { uuid_out, (u32)(uuid_count * 16) };
  u32 n = oak_bench_uuid_parse(src, (u32)uuid_count, dst);
  return bench_fnv_bytes(uuid_out, n);
}

static uint64_t run_v4(int backend) {
  if (backend == 1) return c_v4(9);
  oak_span_u8 dst = { uuid_out, (u32)(uuid_count * 16) };
  u32 n = oak_bench_uuid_v4(9, (u32)uuid_count, dst);
  return bench_fnv_bytes(uuid_out, n);
}

static uint64_t run_v7_monotonic(int backend) {
  if (backend == 1) return c_v7_monotonic(10, UINT64_C(1700000000000));
  oak_span_u8 dst = { uuid_out, (u32)(uuid_count * 16) };
  u32 n = oak_bench_uuid_v7_monotonic(10, UINT64_C(1700000000000), (u32)uuid_count, dst);
  return bench_fnv_bytes(uuid_out, n);
}

static uint64_t run_v4_batch(int backend) {
  if (backend == 1) return c_v4(9);
  oak_span_u8 dst = { uuid_out, (u32)(uuid_count * 16) };
  u32 n = oak_bench_uuid_v4_batch(9, (u32)uuid_count, dst);
  return bench_fnv_bytes(uuid_out, n);
}

static uint64_t run_v7_monotonic_batch(int backend) {
  if (backend == 1) return c_v7_monotonic(10, UINT64_C(1700000000000));
  oak_span_u8 dst = { uuid_out, (u32)(uuid_count * 16) };
  u32 n = oak_bench_uuid_v7_monotonic_batch(10, UINT64_C(1700000000000), (u32)uuid_count, dst);
  return bench_fnv_bytes(uuid_out, n);
}

static void teardown(void) {
  free(uuid_text); free(uuid_raw); free(uuid_corpus_text); free(uuid_out);
  uuid_text = uuid_raw = uuid_corpus_text = uuid_out = NULL;
}

BenchWorkload bench_workloads[] = {
  { "uuid/v7_format", { "oak" }, 1, uuid_setup, run_uuid, teardown, 0, 0 },
  { "uuid/format", { "oak", "c_plain" }, 2, uuid_setup, run_format, teardown, 0, 0 },
  { "uuid/format_simd", { "oak", "c_plain" }, 2, uuid_setup, run_format_simd, teardown, 0, 0 },
  { "uuid/parse", { "oak", "c_plain" }, 2, uuid_setup, run_parse, teardown, 0, 0 },
  { "uuid/v4", { "oak", "c_plain" }, 2, uuid_setup, run_v4, teardown, 0, 0 },
  { "uuid/v7_monotonic", { "oak", "c_plain" }, 2, uuid_setup, run_v7_monotonic, teardown, 0, 0 },
  { "uuid/v4_batch", { "oak", "c_plain" }, 2, uuid_setup, run_v4_batch, teardown, 0, 0 },
  { "uuid/v7_monotonic_batch", { "oak", "c_plain" }, 2, uuid_setup, run_v7_monotonic_batch, teardown, 0, 0 },
};
const int bench_workload_count = 8;
