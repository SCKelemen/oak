/* bits: Oak's portable bit operations against the C compiler's builtins. */
#define main oak_bench_unused_main
#include "oak_bits.c"
#undef main
#include "runner.h"

static size_t bits_count;
static uint64_t *bits_values;

static void bits_setup(double scale) {
  bits_count = bench_scaled(scale, 4000000);
  bits_values = bench_alloc(bits_count * sizeof *bits_values);
  bench_fill_varints(bits_values, bits_count, 11);
  for (int i = 0; i < bench_workload_count; ++i) {
    bench_workloads[i].items = bits_count;
    bench_workloads[i].bytes = bits_count * sizeof *bits_values;
  }
}

static inline uint64_t c_rotl64(uint64_t x, unsigned k) { k &= 63; return (x << k) | (x >> ((64 - k) & 63)); }
static inline uint32_t c_rotr32(uint32_t x, unsigned k) { k &= 31; return (x >> k) | (x << ((32 - k) & 31)); }
static inline uint64_t c_clz64(uint64_t x) { return x ? (uint64_t)__builtin_clzll(x) : 64; }
static inline uint64_t c_ctz64(uint64_t x) { return x ? (uint64_t)__builtin_ctzll(x) : 64; }

static uint64_t run_count_ones(int backend) {
  if (backend == 0) {
    oak_view_u64 values = { bits_values, (u32)bits_count };
    return oak_bench_bits_count_ones(values);
  }
  uint64_t total = 0;
  for (size_t i = 0; i < bits_count; ++i) total += (uint64_t)__builtin_popcountll(bits_values[i]);
  return total;
}

static uint64_t run_zeros(int backend) {
  if (backend == 0) {
    oak_view_u64 values = { bits_values, (u32)bits_count };
    return oak_bench_bits_zeros(values);
  }
  uint64_t total = 0;
  for (size_t i = 0; i < bits_count; ++i) {
    uint64_t v = bits_values[i];
    total += c_clz64(v) + (c_ctz64(v) << 8) + ((64 - c_clz64(v)) << 16);
  }
  return total;
}

static uint64_t run_reverse(int backend) {
  if (backend == 0) {
    oak_view_u64 values = { bits_values, (u32)bits_count };
    return oak_bench_bits_reverse(values);
  }
  uint64_t acc = UINT64_C(14695981039346656037);
  for (size_t i = 0; i < bits_count; ++i) {
#if defined(__clang__)
    acc = __builtin_bitreverse64(acc ^ bits_values[i]) + __builtin_bswap64(acc);
#else
    uint64_t x = acc ^ bits_values[i];
    x = ((x >> 1) & UINT64_C(0x5555555555555555)) | ((x & UINT64_C(0x5555555555555555)) << 1);
    x = ((x >> 2) & UINT64_C(0x3333333333333333)) | ((x & UINT64_C(0x3333333333333333)) << 2);
    x = ((x >> 4) & UINT64_C(0x0F0F0F0F0F0F0F0F)) | ((x & UINT64_C(0x0F0F0F0F0F0F0F0F)) << 4);
    acc = __builtin_bswap64(x) + __builtin_bswap64(acc);
#endif
  }
  return acc;
}

static uint64_t run_rotate(int backend) {
  if (backend == 0) {
    oak_view_u64 values = { bits_values, (u32)bits_count };
    return oak_bench_bits_rotate(values);
  }
  uint64_t acc = UINT64_C(14695981039346656037);
  for (size_t i = 0; i < bits_count; ++i) {
    uint64_t v = bits_values[i];
    uint32_t count = (uint32_t)v;
    acc = c_rotl64(acc ^ v, count) + c_rotr32((uint32_t)acc, count >> 7);
  }
  return acc;
}

static uint64_t run_carry(int backend) {
  if (backend == 0) {
    oak_view_u64 values = { bits_values, (u32)bits_count };
    return oak_bench_bits_carry(values);
  }
  uint64_t acc = UINT64_C(14695981039346656037);
  unsigned long long carry = 0, borrow = 0;
  for (size_t i = 0; i < bits_count; ++i) {
    uint64_t v = bits_values[i];
    unsigned long long partial, sum, difference;
    unsigned long long c1 = __builtin_uaddll_overflow(acc, v, &partial);
    unsigned long long c2 = __builtin_uaddll_overflow(partial, carry, &sum);
    carry = c1 | c2;
    unsigned long long b1 = __builtin_usubll_overflow(v, sum, &partial);
    unsigned long long b2 = __builtin_usubll_overflow(partial, borrow, &difference);
    borrow = b1 | b2;
    acc = sum ^ (difference >> 1);
  }
  return acc + (carry ? 1 : 0) + (borrow ? 2 : 0);
}

static uint64_t run_mul_wide(int backend) {
  if (backend == 0) {
    oak_view_u64 values = { bits_values, (u32)bits_count };
    return oak_bench_bits_mul_wide(values);
  }
  uint64_t acc = UINT64_C(14695981039346656037);
  for (size_t i = 0; i < bits_count; ++i) {
    unsigned __int128 product = (unsigned __int128)(acc | 1) * (bits_values[i] ^ UINT64_C(11400714819323198485));
    acc = (uint64_t)(product >> 64) ^ (uint64_t)product;
  }
  return acc;
}

static void teardown(void) {
  free(bits_values);
  bits_values = NULL;
}

BenchWorkload bench_workloads[] = {
  { "bits/count_ones", { "oak", "c_builtin" }, 2, bits_setup, run_count_ones, teardown, 0, 0 },
  { "bits/zeros", { "oak", "c_builtin" }, 2, bits_setup, run_zeros, teardown, 0, 0 },
  { "bits/reverse", { "oak", "c_builtin" }, 2, bits_setup, run_reverse, teardown, 0, 0 },
  { "bits/rotate", { "oak", "c_builtin" }, 2, bits_setup, run_rotate, teardown, 0, 0 },
  { "bits/carry", { "oak", "c_builtin" }, 2, bits_setup, run_carry, teardown, 0, 0 },
  { "bits/mul_wide", { "oak", "c_builtin" }, 2, bits_setup, run_mul_wide, teardown, 0, 0 },
};
const int bench_workload_count = 6;
