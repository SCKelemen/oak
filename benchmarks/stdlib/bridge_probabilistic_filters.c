/* probabilistic/filters: add, hit-query, miss-query, remove and build for
   each filter at two sizes. `l2` (750,000 keys) keeps every filter inside a
   16 MiB L2; `mem` (24,000,000 keys) puts every filter beyond the last-level
   cache. Keys are SplitMix64 draws (seed 21 for the stored set, seed 22 for
   the absent set). The checksum of a workload is the count its wrapper
   returns: keys newly added, keys reported present (for the miss workloads
   that is the number of false positives), keys removed, keys built over.

   Timed regions: `add` and `build` include clearing the filter storage;
   `remove` includes restoring the filled filter from a snapshot (memcpy);
   the query workloads read a filter built in setup; the `_batch` rows call
   cuckoo_contains_batch once over the whole key array (Oak only). The `legacy_*`
   workloads run the flat `filters` package's Bloom filter at the same
   number of bits and probes. */
#define main oak_bench_unused_main
#include "oak_probabilistic_filters.c"
#undef main
#include "runner.h"

enum { PF_BLOOM, PF_BLOCKED, PF_COUNTING, PF_CUCKOO, PF_QUOTIENT, PF_XOR8, PF_XOR16, PF_FUSE8, PF_LEGACY, PF_LEGACY_BLOCKED };
enum { PF_ADD, PF_HIT, PF_MISS, PF_REMOVE, PF_HIT_BATCH, PF_MISS_BATCH };

#define PF_SEED UINT64_C(0x5eed)
#define PF_BITS_PER_KEY 12
#define PF_PROBES 8

static struct {
  int kind, op;
  size_t n;
  uint64_t *present, *absent, *scratch;
  void *storage, *snapshot;
  uint8_t *out;
  size_t storage_bytes;
  u32 words, blocks, buckets, qbits, block, scratch_words, seg_len, seg_count;
} pf;

static size_t pf_keys(const char *size, double scale) {
  return bench_scaled(scale, strcmp(size, "l2") == 0 ? 750000 : 24000000);
}

static u32 pf_op(int kind, int op, const uint64_t *keys) {
  oak_view_u64 k = { keys, (u32)pf.n };
  oak_span_u64 w = { pf.storage, pf.words };
  oak_view_u64 r = { pf.storage, pf.words };
  oak_span_u8 o = { pf.out, (u32)pf.n };
  if (op == PF_HIT_BATCH || op == PF_MISS_BATCH) return oak_bench_cuckoo_contains_batch(r, pf.buckets, 500, PF_SEED, k, o);
  switch (kind) {
  case PF_BLOOM:
    return op == PF_ADD ? oak_bench_bloom_add(w, pf.words, PF_PROBES, PF_SEED, k) : oak_bench_bloom_contains(r, pf.words, PF_PROBES, PF_SEED, k);
  case PF_BLOCKED:
    return op == PF_ADD ? oak_bench_blocked_add(w, pf.blocks, PF_SEED, k) : oak_bench_blocked_contains(r, pf.blocks, PF_SEED, k);
  case PF_COUNTING:
    if (op == PF_ADD) return oak_bench_counting_add(w, pf.words, PF_PROBES, PF_SEED, k);
    if (op == PF_REMOVE) return oak_bench_counting_remove(w, pf.words, PF_PROBES, PF_SEED, k);
    return oak_bench_counting_contains(r, pf.words, PF_PROBES, PF_SEED, k);
  case PF_CUCKOO:
    if (op == PF_ADD) return oak_bench_cuckoo_add(w, pf.buckets, 500, PF_SEED, k);
    if (op == PF_REMOVE) return oak_bench_cuckoo_remove(w, pf.buckets, 500, PF_SEED, k);
    return oak_bench_cuckoo_contains(r, pf.buckets, 500, PF_SEED, k);
  case PF_QUOTIENT: {
    oak_span_u16 qs = { pf.storage, pf.words };
    oak_view_u16 qv = { pf.storage, pf.words };
    if (op == PF_ADD) return oak_bench_quotient_add(qs, pf.qbits, 13, PF_SEED, k);
    if (op == PF_REMOVE) return oak_bench_quotient_remove(qs, pf.qbits, 13, PF_SEED, k);
    return oak_bench_quotient_contains(qv, pf.qbits, 13, PF_SEED, k);
  }
  case PF_XOR8: {
    oak_span_u8 xs = { pf.storage, pf.words };
    oak_view_u8 xv = { pf.storage, pf.words };
    oak_span_u64 scratch = { pf.scratch, pf.scratch_words };
    return op == PF_ADD ? oak_bench_xor8_build(xs, pf.block, PF_SEED, k, scratch) : oak_bench_xor8_contains(xv, pf.block, PF_SEED, k);
  }
  case PF_FUSE8: {
    oak_span_u8 xs = { pf.storage, pf.words };
    oak_view_u8 xv = { pf.storage, pf.words };
    oak_span_u64 scratch = { pf.scratch, pf.scratch_words };
    return op == PF_ADD ? oak_bench_fuse8_build(xs, pf.seg_len, pf.seg_count, PF_SEED, k, scratch) : oak_bench_fuse8_contains(xv, pf.seg_len, pf.seg_count, PF_SEED, k);
  }
  case PF_XOR16: {
    oak_span_u16 xs = { pf.storage, pf.words };
    oak_view_u16 xv = { pf.storage, pf.words };
    oak_span_u64 scratch = { pf.scratch, pf.scratch_words };
    return op == PF_ADD ? oak_bench_xor16_build(xs, pf.block, PF_SEED, k, scratch) : oak_bench_xor16_contains(xv, pf.block, PF_SEED, k);
  }
  default: {
    oak_span_u8 ls = { pf.storage, (u32)pf.storage_bytes };
    oak_view_u8 lv = { pf.storage, (u32)pf.storage_bytes };
    Bool blocked = kind == PF_LEGACY_BLOCKED ? oak_Bool_True : oak_Bool_False;
    u32 cells = (u32)(pf.storage_bytes * 8);
    return op == PF_ADD ? oak_bench_legacy_bloom_add(ls, cells, PF_PROBES, PF_SEED, blocked, k) : oak_bench_legacy_bloom_contains(lv, cells, PF_PROBES, PF_SEED, blocked, k);
  }
  }
}

static void pf_setup(const char *name, int kind, int op, const char *size, double scale) {
  size_t n = pf_keys(size, scale);
  uint64_t state = 21;
  memset(&pf, 0, sizeof pf);
  pf.kind = kind; pf.op = op; pf.n = n;
  pf.present = bench_alloc(n * sizeof *pf.present);
  pf.absent = bench_alloc(n * sizeof *pf.absent);
  for (size_t i = 0; i < n; ++i) pf.present[i] = bench_next(&state);
  state = 22;
  for (size_t i = 0; i < n; ++i) pf.absent[i] = bench_next(&state);
  switch (kind) {
  case PF_BLOOM: case PF_LEGACY:
    pf.words = (u32)((n * PF_BITS_PER_KEY + 63) / 64);
    pf.storage_bytes = (size_t)pf.words * 8;
    break;
  case PF_BLOCKED: case PF_LEGACY_BLOCKED:
    pf.blocks = (u32)((n * PF_BITS_PER_KEY + 511) / 512);
    pf.words = pf.blocks * 8;
    pf.storage_bytes = (size_t)pf.words * 8;
    break;
  case PF_COUNTING:
    pf.words = (u32)((n * PF_BITS_PER_KEY + 15) / 16);
    pf.storage_bytes = (size_t)pf.words * 8;
    break;
  case PF_CUCKOO:
    pf.buckets = 1;
    while ((((uint64_t)pf.buckets * 4 * 243) >> 8) < n) pf.buckets <<= 1;
    pf.words = pf.buckets + 1;
    pf.storage_bytes = (size_t)pf.words * 8;
    break;
  case PF_QUOTIENT:
    pf.qbits = 1;
    while (((UINT64_C(3) << pf.qbits) >> 2) < n) pf.qbits++;
    pf.words = (UINT32_C(1) << pf.qbits) + 2;
    pf.storage_bytes = (size_t)pf.words * 2;
    break;
  case PF_FUSE8: {
    uint64_t g = oak_bench_fuse_geometry((u32)n);
    pf.seg_len = (u32)g; pf.seg_count = (u32)(g >> 32);
    pf.words = (pf.seg_count + 2) * pf.seg_len;
    pf.storage_bytes = pf.words;
    pf.scratch_words = (u32)((size_t)pf.words * 3 + n * 2);
    pf.scratch = bench_alloc((size_t)pf.scratch_words * 8);
    break;
  }
  case PF_XOR8: case PF_XOR16:
    pf.block = (u32)((32 + (n * 123 + 99) / 100 + 2) / 3);
    pf.words = pf.block * 3;
    pf.storage_bytes = (size_t)pf.words * (kind == PF_XOR8 ? 1 : 2);
    pf.scratch_words = (u32)((size_t)pf.block * 9 + n * 2);
    pf.scratch = bench_alloc((size_t)pf.scratch_words * 8);
    break;
  }
  pf.out = bench_alloc(n);
  pf.storage = bench_alloc(pf.storage_bytes);
  memset(pf.storage, 0, pf.storage_bytes);
  if (op != PF_ADD) {
    if (pf_op(kind, PF_ADD, pf.present) == 0) { fprintf(stderr, "%s: filling the filter failed\n", name); exit(1); }
    if (op == PF_REMOVE) {
      pf.snapshot = bench_alloc(pf.storage_bytes);
      memcpy(pf.snapshot, pf.storage, pf.storage_bytes);
    }
  }
  for (int i = 0; i < bench_workload_count; ++i) {
    if (strcmp(bench_workloads[i].name, name) == 0) {
      bench_workloads[i].items = n;
      bench_workloads[i].bytes = pf.storage_bytes;
    }
  }
}

static uint64_t pf_run(int backend) {
  (void)backend;
  switch (pf.op) {
  case PF_ADD:
    memset(pf.storage, 0, pf.storage_bytes);
    return pf_op(pf.kind, PF_ADD, pf.present);
  case PF_HIT_BATCH:
    return pf_op(pf.kind, PF_HIT_BATCH, pf.present);
  case PF_MISS_BATCH:
    return pf_op(pf.kind, PF_MISS_BATCH, pf.absent);
  case PF_HIT:
    return pf_op(pf.kind, PF_HIT, pf.present);
  case PF_MISS:
    return pf_op(pf.kind, PF_MISS, pf.absent);
  default:
    memcpy(pf.storage, pf.snapshot, pf.storage_bytes);
    return pf_op(pf.kind, PF_REMOVE, pf.present);
  }
}

static void pf_teardown(void) {
  free(pf.present); free(pf.absent); free(pf.scratch); free(pf.storage); free(pf.snapshot); free(pf.out);
  memset(&pf, 0, sizeof pf);
}

#define PF_SETUP(id, name, kind, op, size) static void id(double scale) { pf_setup("probabilistic_filters/" name "_" size, kind, op, size, scale); }
#define PF_SIZES(id, name, kind, op) PF_SETUP(id##_l2, name, kind, op, "l2") PF_SETUP(id##_mem, name, kind, op, "mem")

PF_SIZES(s_bloom_add, "bloom_add", PF_BLOOM, PF_ADD)
PF_SIZES(s_bloom_hit, "bloom_hit", PF_BLOOM, PF_HIT)
PF_SIZES(s_bloom_miss, "bloom_miss", PF_BLOOM, PF_MISS)
PF_SIZES(s_blocked_add, "blocked_add", PF_BLOCKED, PF_ADD)
PF_SIZES(s_blocked_hit, "blocked_hit", PF_BLOCKED, PF_HIT)
PF_SIZES(s_blocked_miss, "blocked_miss", PF_BLOCKED, PF_MISS)
PF_SIZES(s_counting_add, "counting_add", PF_COUNTING, PF_ADD)
PF_SIZES(s_counting_hit, "counting_hit", PF_COUNTING, PF_HIT)
PF_SIZES(s_counting_miss, "counting_miss", PF_COUNTING, PF_MISS)
PF_SIZES(s_counting_remove, "counting_remove", PF_COUNTING, PF_REMOVE)
PF_SIZES(s_cuckoo_add, "cuckoo_add", PF_CUCKOO, PF_ADD)
PF_SIZES(s_cuckoo_hit, "cuckoo_hit", PF_CUCKOO, PF_HIT)
PF_SIZES(s_cuckoo_miss, "cuckoo_miss", PF_CUCKOO, PF_MISS)
PF_SIZES(s_cuckoo_remove, "cuckoo_remove", PF_CUCKOO, PF_REMOVE)
PF_SIZES(s_quotient_add, "quotient_add", PF_QUOTIENT, PF_ADD)
PF_SIZES(s_quotient_hit, "quotient_hit", PF_QUOTIENT, PF_HIT)
PF_SIZES(s_quotient_miss, "quotient_miss", PF_QUOTIENT, PF_MISS)
PF_SIZES(s_quotient_remove, "quotient_remove", PF_QUOTIENT, PF_REMOVE)
PF_SIZES(s_xor8_build, "xor8_build", PF_XOR8, PF_ADD)
PF_SIZES(s_xor8_hit, "xor8_hit", PF_XOR8, PF_HIT)
PF_SIZES(s_xor8_miss, "xor8_miss", PF_XOR8, PF_MISS)
PF_SIZES(s_xor16_build, "xor16_build", PF_XOR16, PF_ADD)
PF_SIZES(s_xor16_hit, "xor16_hit", PF_XOR16, PF_HIT)
PF_SIZES(s_xor16_miss, "xor16_miss", PF_XOR16, PF_MISS)
PF_SIZES(s_cuckoo_hit_batch, "cuckoo_hit_batch", PF_CUCKOO, PF_HIT_BATCH)
PF_SIZES(s_cuckoo_miss_batch, "cuckoo_miss_batch", PF_CUCKOO, PF_MISS_BATCH)
PF_SIZES(s_fuse8_build, "fuse8_build", PF_FUSE8, PF_ADD)
PF_SIZES(s_fuse8_hit, "fuse8_hit", PF_FUSE8, PF_HIT)
PF_SIZES(s_fuse8_miss, "fuse8_miss", PF_FUSE8, PF_MISS)
PF_SIZES(s_legacy_add, "legacy_bloom_add", PF_LEGACY, PF_ADD)
PF_SIZES(s_legacy_hit, "legacy_bloom_hit", PF_LEGACY, PF_HIT)
PF_SIZES(s_legacy_miss, "legacy_bloom_miss", PF_LEGACY, PF_MISS)
PF_SIZES(s_legacy_blocked_add, "legacy_blocked_add", PF_LEGACY_BLOCKED, PF_ADD)
PF_SIZES(s_legacy_blocked_hit, "legacy_blocked_hit", PF_LEGACY_BLOCKED, PF_HIT)
PF_SIZES(s_legacy_blocked_miss, "legacy_blocked_miss", PF_LEGACY_BLOCKED, PF_MISS)

#define PF_ROW(id, name, size) { "probabilistic_filters/" name "_" size, { "oak" }, 1, id, pf_run, pf_teardown, 0, 0 },
#define PF_ROWS(id, name) PF_ROW(id##_l2, name, "l2") PF_ROW(id##_mem, name, "mem")

BenchWorkload bench_workloads[] = {
  PF_ROWS(s_bloom_add, "bloom_add")
  PF_ROWS(s_bloom_hit, "bloom_hit")
  PF_ROWS(s_bloom_miss, "bloom_miss")
  PF_ROWS(s_blocked_add, "blocked_add")
  PF_ROWS(s_blocked_hit, "blocked_hit")
  PF_ROWS(s_blocked_miss, "blocked_miss")
  PF_ROWS(s_counting_add, "counting_add")
  PF_ROWS(s_counting_hit, "counting_hit")
  PF_ROWS(s_counting_miss, "counting_miss")
  PF_ROWS(s_counting_remove, "counting_remove")
  PF_ROWS(s_cuckoo_add, "cuckoo_add")
  PF_ROWS(s_cuckoo_hit, "cuckoo_hit")
  PF_ROWS(s_cuckoo_miss, "cuckoo_miss")
  PF_ROWS(s_cuckoo_remove, "cuckoo_remove")
  PF_ROWS(s_quotient_add, "quotient_add")
  PF_ROWS(s_quotient_hit, "quotient_hit")
  PF_ROWS(s_quotient_miss, "quotient_miss")
  PF_ROWS(s_quotient_remove, "quotient_remove")
  PF_ROWS(s_xor8_build, "xor8_build")
  PF_ROWS(s_xor8_hit, "xor8_hit")
  PF_ROWS(s_xor8_miss, "xor8_miss")
  PF_ROWS(s_xor16_build, "xor16_build")
  PF_ROWS(s_xor16_hit, "xor16_hit")
  PF_ROWS(s_xor16_miss, "xor16_miss")
  PF_ROWS(s_cuckoo_hit_batch, "cuckoo_hit_batch")
  PF_ROWS(s_cuckoo_miss_batch, "cuckoo_miss_batch")
  PF_ROWS(s_fuse8_build, "fuse8_build")
  PF_ROWS(s_fuse8_hit, "fuse8_hit")
  PF_ROWS(s_fuse8_miss, "fuse8_miss")
  PF_ROWS(s_legacy_add, "legacy_bloom_add")
  PF_ROWS(s_legacy_hit, "legacy_bloom_hit")
  PF_ROWS(s_legacy_miss, "legacy_bloom_miss")
  PF_ROWS(s_legacy_blocked_add, "legacy_blocked_add")
  PF_ROWS(s_legacy_blocked_hit, "legacy_blocked_hit")
  PF_ROWS(s_legacy_blocked_miss, "legacy_blocked_miss")
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
