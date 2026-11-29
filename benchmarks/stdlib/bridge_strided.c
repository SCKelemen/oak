/* strided: chains of movement operations over strided views, reading a
   buffer through a composed view against materializing it first, and
   walking a transposed matrix in view order against memory order at three
   sizes (inside L1, inside L2, beyond L2 on the machine RESULTS.md names).
   The C references are the same algorithms written by hand: a struct of
   ten u32 passed by value, the same checks, the same checksum. */
#define main oak_bench_unused_main
#include "oak_strided.c"
#undef main
#include "runner.h"
#include <stddef.h>

enum { VIEW_OPS_PER_CHAIN = 16 };

/* The layout stdlib/strided.oak documents: ten u32, 40 bytes, alignment 4. */
typedef char view_layout_size[sizeof(oak_strided__Strided) == 40 ? 1 : -1];
typedef char view_layout_last[offsetof(oak_strided__Strided, offset) == 36 ? 1 : -1];
typedef char view_layout_first[offsetof(oak_strided__Strided, s0) == 4 ? 1 : -1];

static size_t view_chains;
static uint32_t *view_data, *view_scratch;
static size_t view_data_count, view_read_count;
static uint32_t *view_walk_data;
static const uint32_t view_walk_n[3] = { 128, 1024, 4096 };
static const uint32_t view_walk_reps[3] = { 256, 4, 1 };

/* The hand-written twin of strided.Strided and the three operations the chain
   uses; each returns 0 and leaves *out alone when it refuses. */
typedef struct { uint32_t rank, s[4], t[4], offset; } CView;

static int c_permute(CView v, const uint8_t *p, CView *out) {
  uint32_t q[4] = { p[0], v.rank > 1 ? p[1] : 1, v.rank > 2 ? p[2] : 2, v.rank > 3 ? p[3] : 3 };
  if (q[0] >= 4 || q[1] >= 4 || q[2] >= 4 || q[3] >= 4) return 0;
  if (((1u << q[0]) | (1u << q[1]) | (1u << q[2]) | (1u << q[3])) != 15u) return 0;
  CView w = v;
  for (int d = 0; d < 4; ++d) { w.s[d] = v.s[q[d]]; w.t[d] = v.t[q[d]]; }
  *out = w;
  return 1;
}

static int c_shrink(CView v, uint32_t axis, uint32_t lo, uint32_t hi, CView *out) {
  if (axis >= v.rank) return 0;
  if (lo >= hi || hi > v.s[axis]) return 0;
  CView w = v;
  w.s[axis] = hi - lo;
  w.offset = v.offset + lo * v.t[axis];
  *out = w;
  return 1;
}

static uint64_t c_clamp(uint64_t n) { return n > UINT64_C(4294967295) ? UINT64_C(4294967296) : n; }

static int c_expand(CView v, const uint32_t *d, CView *out) {
  uint32_t e[4] = { d[0], v.rank > 1 ? d[1] : 1, v.rank > 2 ? d[2] : 1, v.rank > 3 ? d[3] : 1 };
  if (e[0] == 0 || e[1] == 0 || e[2] == 0 || e[3] == 0) return 0;
  for (int k = 0; k < 4; ++k) if (e[k] != v.s[k] && v.s[k] != 1) return 0;
  if (c_clamp(c_clamp(c_clamp((uint64_t)e[0] * e[1]) * e[2]) * e[3]) > UINT64_C(4294967295)) return 0;
  CView w = v;
  for (int k = 0; k < 4; ++k) { w.t[k] = e[k] == v.s[k] ? v.t[k] : 0; w.s[k] = e[k]; }
  *out = w;
  return 1;
}

static const uint8_t c_perms[24][4] = {
  {0,1,2,3},{0,1,3,2},{0,2,1,3},{0,2,3,1},{0,3,1,2},{0,3,2,1},
  {1,0,2,3},{1,0,3,2},{1,2,0,3},{1,2,3,0},{1,3,0,2},{1,3,2,0},
  {2,0,1,3},{2,0,3,1},{2,1,0,3},{2,1,3,0},{2,3,0,1},{2,3,1,0},
  {3,0,1,2},{3,0,2,1},{3,1,0,2},{3,1,2,0},{3,2,0,1},{3,2,1,0},
};

static uint64_t c_compose(uint32_t chains) {
  const CView base = { 4, { 8, 1, 16, 20 }, { 320, 320, 20, 1 }, 0 };
  uint64_t acc = UINT64_C(14695981039346656037);
  for (uint32_t k = 0; k < chains; ++k) {
    CView v = base;
    for (uint32_t r = 0; r < 4; ++r) {
      c_permute(v, c_perms[(k + r) % 24], &v);
      uint32_t axis = (k + r) & 3;
      c_shrink(v, axis, (k >> r) & 1, v.s[axis] - ((k >> (r + 4)) & 1), &v);
      uint32_t grown[4];
      for (uint32_t d = 0; d < 4; ++d) grown[d] = v.s[d] == 1 ? 2 + (k + r + d) % 3 : v.s[d];
      c_expand(v, grown, &v);
      uint32_t half = (k + r + 1) & 3;
      c_shrink(v, half, 0, (v.s[half] + 1) >> 1, &v);
    }
    for (int d = 0; d < 4; ++d) acc = (acc ^ v.s[d]) * UINT64_C(1099511628211);
    for (int d = 0; d < 4; ++d) acc = (acc ^ v.t[d]) * UINT64_C(1099511628211);
    acc = (acc ^ v.offset) * UINT64_C(1099511628211);
  }
  return acc;
}

/* The composed view of the index workloads: (64, 64, 16, 16) permuted by
   (2, 0, 3, 1) and shrunk to [8, 56) on the second axis. */
static const CView c_composed = { 4, { 16, 48, 16, 64 }, { 16, 16384, 1, 256 }, 8 * 16384 };

static uint64_t c_index_view(void) {
  const CView v = c_composed;
  uint64_t acc = 0;
  for (uint32_t i0 = 0; i0 < v.s[0]; ++i0)
    for (uint32_t i1 = 0; i1 < v.s[1]; ++i1)
      for (uint32_t i2 = 0; i2 < v.s[2]; ++i2)
        for (uint32_t i3 = 0; i3 < v.s[3]; ++i3)
          acc += view_data[v.offset + i0 * v.t[0] + i1 * v.t[1] + i2 * v.t[2] + i3 * v.t[3]];
  return acc;
}

static uint64_t c_index_copy(void) {
  const CView v = c_composed;
  size_t k = 0;
  for (uint32_t i0 = 0; i0 < v.s[0]; ++i0)
    for (uint32_t i1 = 0; i1 < v.s[1]; ++i1)
      for (uint32_t i2 = 0; i2 < v.s[2]; ++i2)
        for (uint32_t i3 = 0; i3 < v.s[3]; ++i3)
          view_scratch[k++] = view_data[v.offset + i0 * v.t[0] + i1 * v.t[1] + i2 * v.t[2] + i3 * v.t[3]];
  uint64_t acc = 0;
  for (size_t j = 0; j < k; ++j) acc += view_scratch[j];
  return acc;
}

/* The transpose of an n x n matrix: strides (1, n). */
static uint64_t c_walk(uint32_t n, int memory_order, uint32_t reps) {
  uint64_t acc = 0;
  for (uint32_t rep = 0; rep < reps; ++rep) {
    if (memory_order) {
      for (uint32_t i1 = 0; i1 < n; ++i1)
        for (uint32_t i0 = 0; i0 < n; ++i0) acc += view_walk_data[i0 + i1 * n];
    } else {
      for (uint32_t i0 = 0; i0 < n; ++i0)
        for (uint32_t i1 = 0; i1 < n; ++i1) acc += view_walk_data[i0 + i1 * n];
    }
  }
  return acc;
}

static uint64_t run_walk(int size, int memory_order, int backend) {
  if (backend != 0) return c_walk(view_walk_n[size], memory_order, view_walk_reps[size]);
  oak_view_u32 data = { view_walk_data, 4096u * 4096u };
  return oak_bench_walk(data, view_walk_n[size], memory_order ? oak_Bool_True : oak_Bool_False, view_walk_reps[size]);
}

static uint64_t run_walk_view_l1(int b) { return run_walk(0, 0, b); }
static uint64_t run_walk_memory_l1(int b) { return run_walk(0, 1, b); }
static uint64_t run_walk_view_l2(int b) { return run_walk(1, 0, b); }
static uint64_t run_walk_memory_l2(int b) { return run_walk(1, 1, b); }
static uint64_t run_walk_view_ram(int b) { return run_walk(2, 0, b); }
static uint64_t run_walk_memory_ram(int b) { return run_walk(2, 1, b); }

static void view_setup(double scale) {
  view_chains = bench_scaled(scale, 1000000);
  /* The index corpus is not scaled: the view's shape is the workload. */
  view_data_count = 64 * 64 * 16 * 16;
  view_read_count = 16 * 48 * 16 * 64;
  view_data = bench_alloc(view_data_count * sizeof *view_data);
  view_scratch = bench_alloc(view_read_count * sizeof *view_scratch);
  bench_fill_u32(view_data, view_data_count, 23);
  bench_workloads[0].items = view_chains * VIEW_OPS_PER_CHAIN;
  bench_workloads[0].bytes = view_chains * VIEW_OPS_PER_CHAIN * sizeof(oak_strided__Strided);
  bench_workloads[1].items = view_read_count;
  bench_workloads[1].bytes = view_read_count * sizeof(uint32_t);
  bench_workloads[2].items = view_read_count;
  bench_workloads[2].bytes = view_read_count * sizeof(uint32_t);
  /* The walk corpus is not scaled either: the sizes are the cache levels. */
  view_walk_data = bench_alloc((size_t)4096 * 4096 * sizeof *view_walk_data);
  bench_fill_u32(view_walk_data, (size_t)4096 * 4096, 29);
  for (int size = 0; size < 3; ++size) {
    uint64_t items = (uint64_t)view_walk_n[size] * view_walk_n[size] * view_walk_reps[size];
    bench_workloads[3 + 2 * size].items = bench_workloads[4 + 2 * size].items = items;
    bench_workloads[3 + 2 * size].bytes = bench_workloads[4 + 2 * size].bytes = items * sizeof(uint32_t);
  }
}

static uint64_t run_compose(int backend) {
  return backend == 0 ? oak_bench_compose((u32)view_chains) : c_compose((uint32_t)view_chains);
}

static uint64_t run_index_view(int backend) {
  if (backend != 0) return c_index_view();
  oak_view_u32 data = { view_data, (u32)view_data_count };
  return oak_bench_index_view(data);
}

static uint64_t run_index_copy(int backend) {
  if (backend != 0) return c_index_copy();
  oak_view_u32 data = { view_data, (u32)view_data_count };
  oak_span_u32 scratch = { view_scratch, (u32)view_read_count };
  return oak_bench_index_copy(data, scratch);
}

static void teardown(void) {
  free(view_data); free(view_scratch); free(view_walk_data);
  view_data = view_scratch = view_walk_data = NULL;
}

BenchWorkload bench_workloads[] = {
  { "strided/compose", { "oak", "c_struct" }, 2, view_setup, run_compose, teardown, 0, 0 },
  { "strided/index_view", { "oak", "c_loop" }, 2, view_setup, run_index_view, teardown, 0, 0 },
  { "strided/index_copy", { "oak", "c_loop" }, 2, view_setup, run_index_copy, teardown, 0, 0 },
  { "strided/walk_view_order_64k", { "oak", "c_loop" }, 2, view_setup, run_walk_view_l1, teardown, 0, 0 },
  { "strided/walk_memory_order_64k", { "oak", "c_loop" }, 2, view_setup, run_walk_memory_l1, teardown, 0, 0 },
  { "strided/walk_view_order_4m", { "oak", "c_loop" }, 2, view_setup, run_walk_view_l2, teardown, 0, 0 },
  { "strided/walk_memory_order_4m", { "oak", "c_loop" }, 2, view_setup, run_walk_memory_l2, teardown, 0, 0 },
  { "strided/walk_view_order_64m", { "oak", "c_loop" }, 2, view_setup, run_walk_view_ram, teardown, 0, 0 },
  { "strided/walk_memory_order_64m", { "oak", "c_loop" }, 2, view_setup, run_walk_memory_ram, teardown, 0, 0 },
};
const int bench_workload_count = 9;
