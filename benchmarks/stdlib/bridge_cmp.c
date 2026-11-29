/* cmp: the cost of the Ordering value. One Oak heapsort ordered by
   cmp.compare ("oak") against the same heapsort ordered by `<`
   ("oak_direct") and libc qsort; the same heapsort over f64 ordered by
   cmp.total_f64 against qsort with a totalOrder comparator; and cmp.clamp
   over a span against a plain C loop. The generated C is kept in this
   translation unit; its main is renamed away. */
#define main oak_bench_unused_main
#include "oak_cmp.c"
#undef main
#include "runner.h"

static size_t cmp_count, clamp_count;
static uint32_t *cmp_input, *cmp_work, *clamp_input, *clamp_work;
static uint64_t *total_input, *total_work;

#define CLAMP_LOW UINT32_C(0x40000000)
#define CLAMP_HIGH UINT32_C(0xC0000000)

static int compare_u32(const void *a, const void *b) {
  uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
  return x < y ? -1 : x > y;
}

/* IEEE 754 totalOrder over the patterns: flip the magnitude of negatives. */
static int64_t total_key(uint64_t pattern) {
  int64_t key = (int64_t)pattern;
  return key < 0 ? (int64_t)(pattern ^ UINT64_C(0x7FFFFFFFFFFFFFFF)) : key;
}

static int compare_total(const void *a, const void *b) {
  int64_t x = total_key(*(const uint64_t *)a), y = total_key(*(const uint64_t *)b);
  return x < y ? -1 : x > y;
}

static void setup_all(double scale) {
  cmp_count = bench_scaled(scale, 100000);
  clamp_count = bench_scaled(scale, 4000000);
  cmp_input = bench_alloc(cmp_count * sizeof *cmp_input);
  cmp_work = bench_alloc(cmp_count * sizeof *cmp_work);
  total_input = bench_alloc(cmp_count * sizeof *total_input);
  total_work = bench_alloc(cmp_count * sizeof *total_work);
  clamp_input = bench_alloc(clamp_count * sizeof *clamp_input);
  clamp_work = bench_alloc(clamp_count * sizeof *clamp_work);
  bench_fill_u32(cmp_input, cmp_count, 21);
  bench_fill_u64(total_input, cmp_count, 22);
  bench_fill_u32(clamp_input, clamp_count, 23);
  bench_workloads[0].items = cmp_count;
  bench_workloads[0].bytes = cmp_count * sizeof(uint32_t);
  bench_workloads[1].items = cmp_count;
  bench_workloads[1].bytes = cmp_count * sizeof(uint64_t);
  bench_workloads[2].items = clamp_count;
  bench_workloads[2].bytes = clamp_count * sizeof(uint32_t);
}

/* The copy of the input is inside the timed region for every backend. */
static uint64_t run_sort_compare(int backend) {
  memcpy(cmp_work, cmp_input, cmp_count * sizeof *cmp_work);
  oak_span_u32 items = { cmp_work, (u32)cmp_count };
  if (backend == 0) oak_bench_sort_compare(items);
  else if (backend == 1) oak_bench_sort_direct(items);
  else qsort(cmp_work, cmp_count, sizeof *cmp_work, compare_u32);
  return bench_fnv_u32(cmp_work, cmp_count);
}

/* The corpus is raw 64-bit patterns, so it holds NaNs of both signs, both
   zeros, infinities, and subnormals; f64 and uint64_t share the storage. */
static uint64_t run_sort_total(int backend) {
  memcpy(total_work, total_input, cmp_count * sizeof *total_work);
  if (backend == 0) {
    oak_span_f64 items = { (f64 *)(void *)total_work, (u32)cmp_count };
    oak_bench_sort_total(items);
  } else {
    qsort(total_work, cmp_count, sizeof *total_work, compare_total);
  }
  return bench_fnv_u64(total_work, cmp_count);
}

static uint64_t run_clamp(int backend) {
  memcpy(clamp_work, clamp_input, clamp_count * sizeof *clamp_work);
  if (backend == 0) {
    oak_span_u32 items = { clamp_work, (u32)clamp_count };
    oak_bench_clamp(items, CLAMP_LOW, CLAMP_HIGH);
  } else {
    for (size_t i = 0; i < clamp_count; ++i) {
      uint32_t x = clamp_work[i];
      x = x < CLAMP_LOW ? CLAMP_LOW : x;
      clamp_work[i] = CLAMP_HIGH < x ? CLAMP_HIGH : x;
    }
  }
  return bench_fnv_u32(clamp_work, clamp_count);
}

static void teardown(void) {
  free(cmp_input); free(cmp_work); free(total_input); free(total_work); free(clamp_input); free(clamp_work);
  cmp_input = cmp_work = clamp_input = clamp_work = NULL;
  total_input = total_work = NULL;
}

BenchWorkload bench_workloads[] = {
  { "cmp/sort_compare", { "oak", "oak_direct", "c_qsort" }, 3, setup_all, run_sort_compare, teardown, 0, 0 },
  { "cmp/sort_total_f64", { "oak", "c_qsort" }, 2, setup_all, run_sort_total, teardown, 0, 0 },
  { "cmp/clamp", { "oak", "c_loop" }, 2, setup_all, run_clamp, teardown, 0, 0 },
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
