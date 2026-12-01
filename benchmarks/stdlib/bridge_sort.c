/* sort: Oak sort_span[u32] against libc qsort on the same corpora. The
   generated C is kept in this translation unit; its main is renamed away. */
#define main oak_bench_unused_main
#include "oak_sort.c"
#undef main
#include "runner.h"

static size_t sort_count;
static uint32_t *sort_random, *sort_sorted, *sort_reversed, *sort_work, *sort_linear;
static uint32_t *sort_records, *sort_ordered_records, *sort_scratch;
static uint32_t sort_scratch_len;

static int compare_u32(const void *a, const void *b) {
  uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
  return x < y ? -1 : x > y;
}

static void sort_setup(double scale) {
  sort_count = bench_scaled(scale, 100000);
  sort_random = bench_alloc(sort_count * sizeof *sort_random);
  sort_sorted = bench_alloc(sort_count * sizeof *sort_sorted);
  sort_reversed = bench_alloc(sort_count * sizeof *sort_reversed);
  sort_work = bench_alloc(sort_count * sizeof *sort_work);
  sort_linear = bench_alloc(sort_count * sizeof *sort_linear);
  for (size_t i = 0; i < sort_count; ++i) sort_linear[i] = (uint32_t)i;
  bench_fill_u32(sort_random, sort_count, 1);
  memcpy(sort_sorted, sort_random, sort_count * sizeof *sort_sorted);
  qsort(sort_sorted, sort_count, sizeof *sort_sorted, compare_u32);
  for (size_t i = 0; i < sort_count; ++i) sort_reversed[i] = sort_sorted[sort_count - 1 - i];
  for (int i = 0; i < bench_workload_count; ++i) {
    bench_workloads[i].items = sort_count;
    bench_workloads[i].bytes = sort_count * sizeof(uint32_t);
  }
}

/* The copy of the input is inside the timed region for every backend. */
static uint64_t sort_run(const uint32_t *input, int backend) {
  memcpy(sort_work, input, sort_count * sizeof *sort_work);
  if (backend == 0) {
    oak_span_u32 items = { sort_work, (u32)sort_count };
    oak_bench_sort(items);
    oak_view_u32 sorted = { sort_work, (u32)sort_count };
    if (oak_bench_is_sorted(sorted) != oak_Bool_True) return 0;
  } else {
    qsort(sort_work, sort_count, sizeof *sort_work, compare_u32);
  }
  return bench_fnv_u32(sort_work, sort_count);
}

static void setup_all(double scale) { sort_setup(scale); }
static uint64_t run_random(int backend) { return sort_run(sort_random, backend); }
static uint64_t run_sorted(int backend) { return sort_run(sort_sorted, backend); }
static uint64_t run_reversed(int backend) { return sort_run(sort_reversed, backend); }

static uint32_t c_lower_bound(const uint32_t *items, uint32_t length, uint64_t key) {
  uint32_t low = 0, high = length;
  while (low < high) {
    uint32_t mid = low + (high - low) / 2;
    if (items[mid] < key) low = mid + 1;
    else high = mid;
  }
  return low;
}

static uint64_t run_index_queries(int backend, int use_predicate) {
  oak_view_u32 items = { sort_sorted, (u32)sort_count };
  for (size_t i = 0; i < sort_count; ++i) {
    uint64_t key = (uint64_t)sort_random[i] + (i & 1u);
    if (backend != 0) sort_work[i] = c_lower_bound(sort_sorted, (uint32_t)sort_count, key);
    else if (use_predicate) sort_work[i] = oak_bench_first_true(items, key);
    else sort_work[i] = oak_bench_lower_bound_by(items, key);
  }
  return bench_fnv_u32(sort_work, sort_count);
}

static uint64_t run_lower_bound(int backend) { return run_index_queries(backend, 0); }
static uint64_t run_first_true(int backend) { return run_index_queries(backend, 1); }

/* Project sorted IDs into duplicate groups. Odd query keys fall in gaps. */
static uint64_t group_key(uint32_t id) { return (uint64_t)(id >> 17) * 2; }

static uint32_t group_bound(uint32_t low, uint32_t high, uint64_t key, int upper) {
  while (low < high) {
    uint32_t mid = low + (high - low) / 2;
    uint64_t group = group_key(sort_sorted[mid]);
    if (upper ? group <= key : group < key) low = mid + 1;
    else high = mid;
  }
  return low;
}

static uint64_t c_equal_range(uint32_t n, uint64_t key) {
  uint32_t first = group_bound(0, n, key, 0), end = first;
  uint32_t limit = n - first <= 8 ? n : first + 8;
  while (end < limit && group_key(sort_sorted[end]) == key) ++end;
  if (end == limit && end < n) end = group_bound(end, n, key, 1);
  return ((uint64_t)first << 32) | end;
}

static uint64_t run_equal_range(int backend) {
  oak_view_u32 items = { sort_sorted, (u32)sort_count };
  uint64_t hash = UINT64_C(14695981039346656037);
  for (size_t i = 0; i < sort_count; ++i) {
    uint64_t key = group_key(sort_random[i]) + (i & 1u);
    uint64_t range = backend == 0 ? oak_bench_equal_range_by(items, key)
                                  : c_equal_range((uint32_t)sort_count, key);
    hash = (hash ^ range) * UINT64_C(1099511628211);
  }
  return hash;
}

static uint64_t run_dedup(int backend, int grouped) {
  memcpy(sort_work, sort_linear, sort_count * sizeof *sort_work);
  size_t kept = 0;
  if (backend == 0) {
    oak_span_u32 span = {sort_work, (u32)sort_count};
    kept = grouped ? oak_bench_dedup_groups(span) : oak_bench_dedup(span);
  } else {
    unsigned shift = grouped ? 3 : 0;
    for (size_t i = 0; i < sort_count; ++i) {
      if (i == 0 || (sort_work[i] >> shift) != (sort_work[i - 1] >> shift)) {
        if (kept != i) sort_work[kept] = sort_work[i];
        ++kept;
      }
    }
  }
  return bench_fnv_u32(sort_work, kept);
}

static uint64_t run_dedup_unique(int backend) { return run_dedup(backend, 0); }
static uint64_t run_dedup_groups(int backend) { return run_dedup(backend, 1); }

static void setup_stable(double scale) {
  sort_setup(scale);
  sort_records = bench_alloc(sort_count * sizeof *sort_records);
  sort_ordered_records = bench_alloc(sort_count * sizeof *sort_ordered_records);
  sort_scratch_len = oak_bench_stable_scratch_len((u32)sort_count);
  sort_scratch = bench_alloc(sort_scratch_len * sizeof *sort_scratch);
  for (size_t i = 0; i < sort_count; ++i)
    sort_records[i] = (sort_random[i] & UINT32_C(0xffc00000)) | (uint32_t)i;
  memcpy(sort_ordered_records, sort_records, sort_count * sizeof *sort_records);
  qsort(sort_ordered_records, sort_count, sizeof *sort_ordered_records, compare_u32);
}

static uint64_t run_stable(const uint32_t *input, int backend) {
  memcpy(sort_work, input, sort_count * sizeof *sort_work);
  if (backend == 0) {
    oak_span_u32 items = {sort_work, (u32)sort_count};
    oak_span_u32 scratch = {sort_scratch, sort_scratch_len};
    if (oak_bench_stable(items, scratch) != sort_count) abort();
  } else {
    /* The low bits are the original position, an explicit tie-breaker for libc. */
    qsort(sort_work, sort_count, sizeof *sort_work, compare_u32);
  }
  return bench_fnv_u32(sort_work, sort_count);
}

static uint64_t run_stable_random(int backend) { return run_stable(sort_records, backend); }
static uint64_t run_stable_sorted(int backend) { return run_stable(sort_ordered_records, backend); }

static void teardown(void) {
  free(sort_records); free(sort_ordered_records); free(sort_scratch);
  sort_records = sort_ordered_records = sort_scratch = NULL;
  free(sort_random); free(sort_sorted); free(sort_reversed); free(sort_work); free(sort_linear);
  sort_random = sort_sorted = sort_reversed = sort_work = sort_linear = NULL;
}

BenchWorkload bench_workloads[] = {
  { "sort/random", { "oak", "c_qsort" }, 2, setup_all, run_random, teardown, 0, 0 },
  { "sort/sorted", { "oak", "c_qsort" }, 2, setup_all, run_sorted, teardown, 0, 0 },
  { "sort/reversed", { "oak", "c_qsort" }, 2, setup_all, run_reversed, teardown, 0, 0 },
  { "sort/lower_bound_by", { "oak", "c_lower_bound" }, 2, setup_all, run_lower_bound, teardown, 0, 0 },
  { "sort/first_true", { "oak", "c_lower_bound" }, 2, setup_all, run_first_true, teardown, 0, 0 },
  { "sort/dedup_unique", { "oak", "c" }, 2, setup_all, run_dedup_unique, teardown, 0, 0 },
  { "sort/dedup_groups", { "oak", "c" }, 2, setup_all, run_dedup_groups, teardown, 0, 0 },
  { "sort/stable_random", { "oak", "c_qsort_ordinal" }, 2, setup_stable, run_stable_random, teardown, 0, 0 },
  { "sort/stable_sorted", { "oak", "c_qsort_ordinal" }, 2, setup_stable, run_stable_sorted, teardown, 0, 0 },
  { "sort/equal_range_by", { "oak", "c_equal_range" }, 2, setup_all, run_equal_range, teardown, 0, 0 },
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
