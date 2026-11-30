#define main oak_bench_unused_main
#include "oak_slices.c"
#undef main
#include "runner.h"

enum { width = 40, pattern_len = 32 };
static uint32_t pattern[pattern_len], *records;
static size_t count;

enum { match_job, equal_job, mismatch_job, order_job, first_job, last_job, move_job, copy_job, fill_job };

static void setup_records(double scale, int job) {
  count = bench_scaled(scale, 32768);
  records = bench_alloc(count * width * sizeof *records);
  uint64_t state = 42;
  for (size_t j = 0; j < pattern_len; ++j) pattern[j] = (uint32_t)bench_next(&state);
  size_t elements = 0;
  for (size_t i = 0; i < count; ++i) {
    uint32_t *at = records + i * width + (i % 9);
    memcpy(at, pattern, sizeof pattern);
    size_t n = job == match_job ? pattern_len : i % (pattern_len + 1);
    if (n && i % 4 == 2) at[0] ^= 0x10000;
    if (n && i % 4 == 3) at[n - 1] ^= 0x10000;
    elements += n;
  }
  bench_workloads[job].items = count;
  bench_workloads[job].bytes = elements * sizeof *pattern;
}

static void setup_match(double scale) { setup_records(scale, match_job); }
static void setup_equal(double scale) { setup_records(scale, equal_job); }
static void setup_mismatch(double scale) { setup_records(scale, mismatch_job); }
static void setup_order(double scale) { setup_records(scale, order_job); }

static uint64_t run(int backend) {
  uint64_t sum = 0;
  oak_view_u32 pat = {pattern, pattern_len};
  for (size_t i = 0; i < count; ++i) {
    uint32_t *row = records + i * width;
    u32 at = (u32)(i % 9);
    int hit;
    if (backend == 0) hit = oak_match_view((oak_view_u32){row, width}, pat, at);
    else if (backend == 1) hit = oak_match_span((oak_span_u32){row, width}, pat, at);
    else hit = memcmp(row + at, pattern, sizeof pattern) == 0;
    sum = 31 * sum + hit;
  }
  return sum;
}

static void teardown(void) { free(records); }

static uint64_t run_equal(int backend) {
  uint64_t sum = 0;
  for (size_t i = 0; i < count; ++i) {
    uint32_t *left = records + i * width + i % 9;
    u32 n = (u32)(i % (pattern_len + 1));
    u32 m = i % 5 == 0 ? (n + 1) % (pattern_len + 1) : n;
    oak_view_u32 right = {pattern, m};
    int hit;
    if (backend == 0) hit = oak_equal_view((oak_view_u32){left, n}, right);
    else if (backend == 1) hit = oak_equal_span((oak_span_u32){left, n}, right);
    else hit = n == m && memcmp(left, pattern, n * sizeof *left) == 0;
    sum = 31 * sum + hit;
  }
  return sum;
}

static uint64_t run_mismatch(int backend) {
  uint64_t sum = 0;
  for (size_t i = 0; i < count; ++i) {
    const u32 *row = records + i * width + i % 9;
    u32 n = (u32)(i % (pattern_len + 1));
    u32 m = i % 5 == 0 ? (n + 1) % (pattern_len + 1) : n;
    oak_view_u32 a = {row, n}, b = {pattern, m};
    u32 position;
    if (backend == 0) position = oak_mismatch_words(a, b);
    else if (backend == 1) position = oak_mismatch_words_by(a, b);
    else {
      u32 j = 0, limit = n < m ? n : m;
      while (j < limit && row[j] == pattern[j]) ++j;
      position = j == n && j == m ? 0 : j + 1;
    }
    sum = 31 * sum + position;
  }
  return sum;
}

static uint64_t run_order(int backend) {
  uint64_t sum = 0;
  for (size_t i = 0; i < count; ++i) {
    const u32 *row = records + i * width + i % 9;
    u32 n = (u32)(i % (pattern_len + 1));
    u32 m = i % 5 == 0 ? (n + 1) % (pattern_len + 1) : n;
    oak_view_u32 a = {row, n}, b = {pattern, m};
    int sign;
    if (backend == 0) sign = oak_order_words(a, b);
    else if (backend == 1) sign = oak_order_words_by(a, b);
    else {
      u32 j = 0, limit = n < m ? n : m;
      while (j < limit && row[j] == pattern[j]) ++j;
      sign = j < limit ? (row[j] < pattern[j] ? -1 : 1) : (n > m) - (n < m);
    }
    sum = 31 * sum + (uint64_t)(sign + 1);
  }
  return sum;
}

// Search a runtime-length prefix. The four cases miss, hit the front, hit
// the back, or hit at two interior positions. The key changes on each row.
static void setup_search(double scale) {
  count = bench_scaled(scale, 32768);
  records = bench_alloc(count * width * sizeof *records);
  size_t elements = 0;
  for (size_t i = 0; i < count; ++i) {
    u32 n = i % (width + 1);
    u32 key = 0x80000000u + (u32)i;
    u32 *row = records + i * width;
    for (u32 j = 0; j < n; ++j) row[j] = key ^ (j + 1);
    if (n && i % 4 == 1) row[0] = key;
    if (n && i % 4 == 2) row[n - 1] = key;
    if (n && i % 4 == 3) {
      row[n / 4] = key;
      row[n - 1 - n / 4] = key;
    }
    elements += n;
  }
  bench_workloads[first_job].items = bench_workloads[last_job].items = count;
  bench_workloads[first_job].bytes = bench_workloads[last_job].bytes = elements * sizeof *records;
}

static uint64_t run_search(int backend, int reverse) {
  uint64_t sum = 0;
  for (size_t i = 0; i < count; ++i) {
    u32 *row = records + i * width;
    u32 n = i % (width + 1);
    u32 key = 0x80000000u + (u32)i;
    u32 position = 0;
    oak_view_u32 src = {row, n};
    if (backend == 0) {
      position = reverse ? oak_last_position(src, key) : oak_first_position(src, key);
    } else if (backend == 1) {
      position = reverse ? oak_last_position_by(src, key) : oak_first_position_by(src, key);
    } else if (reverse) {
      for (u32 j = n; j > 0; --j)
        if (row[j - 1] == key) { position = j; break; }
    } else {
      for (u32 j = 0; j < n; ++j)
        if (row[j] == key) { position = j + 1; break; }
    }
    sum = 31 * sum + position;
  }
  return sum;
}

static uint64_t run_first(int backend) { return run_search(backend, 0); }
static uint64_t run_last(int backend) { return run_search(backend, 1); }

enum { move_width = 256 };
typedef struct { u32 dst, src, n; } Move;
static Move *moves;

static void setup_moves(double scale) {
  count = bench_scaled(scale, 32768);
  moves = bench_alloc(count * sizeof *moves);
  uint64_t rng = 42, elements = 0;
  for (size_t i = 0; i < count; ++i) {
    u32 n = 1 + bench_next(&rng) % 128;
    u32 gap = i % 4 < 2 ? 1 : 128;
    u32 lo = bench_next(&rng) % (move_width + 1 - n - gap);
    moves[i] = (Move){lo + (i % 2 ? gap : 0), lo + (i % 2 ? 0 : gap), n};
    elements += n;
  }
  bench_workloads[move_job].items = count;
  bench_workloads[move_job].bytes = elements * sizeof(u32);
  bench_workloads[copy_job].items = count;
  bench_workloads[copy_job].bytes = elements * sizeof(u32);
  bench_workloads[fill_job].items = count;
  bench_workloads[fill_job].bytes = elements * sizeof(u32);
}

static uint64_t run_moves(int backend) {
  u32 row[move_width];
  for (u32 j = 0; j < move_width; ++j) row[j] = j;
  uint64_t sum = 0;
  for (size_t i = 0; i < count; ++i) {
    Move m = moves[i];
    row[m.src] = (u32)i;
    u32 moved = 0;
    if (backend == 0) {
      moved = oak_move_words((oak_span_u32){row, move_width}, m.dst, m.src, m.n);
    } else if (m.src <= move_width && m.n <= move_width - m.src &&
               m.dst <= move_width && m.n <= move_width - m.dst) {
      memmove(row + m.dst, row + m.src, m.n * sizeof *row);
      moved = m.n;
    }
    sum = 31 * sum + moved + row[m.dst + m.n - 1];
  }
  for (u32 j = 0; j < move_width; ++j) sum = 31 * sum + row[j];
  return sum;
}

static void teardown_moves(void) { free(moves); }

static uint64_t run_copies(int backend) {
  u32 src[move_width], dst[move_width] = {0};
  for (u32 j = 0; j < move_width; ++j) src[j] = j + 1;
  uint64_t sum = 0;
  for (size_t i = 0; i < count; ++i) {
    Move m = moves[i];
    src[m.src] = (u32)i;
    u32 copied = 0;
    if (backend == 0) {
      copied = oak_copy_at_words((oak_span_u32){dst, move_width}, m.dst,
                                 (oak_view_u32){src + m.src, m.n});
    } else if (backend == 1) {
      copied = oak_copy_prefix_words((oak_span_u32){dst + m.dst, m.n},
                                     (oak_view_u32){src + m.src, m.n});
    } else if (m.dst <= move_width && m.n <= move_width - m.dst) {
      memcpy(dst + m.dst, src + m.src, m.n * sizeof *dst);
      copied = m.n;
    }
    sum = 31 * sum + copied + dst[m.dst + m.n - 1];
  }
  for (u32 j = 0; j < move_width; ++j) sum = 31 * sum + dst[j];
  return sum;
}

static uint64_t run_fills(int backend) {
  u32 row[move_width] = {0};
  uint64_t sum = 0;
  for (size_t i = 0; i < count; ++i) {
    Move m = moves[i];
    u32 value = (u32)i * 0x9e3779b9u;
    u32 written = 0;
    if (backend == 0) {
      written = oak_fill_at_words((oak_span_u32){row, move_width}, m.dst, m.n, value);
    } else if (backend == 1) {
      oak_fill_words((oak_span_u32){row + m.dst, m.n}, value);
      written = m.n;
    } else if (m.dst <= move_width && m.n <= move_width - m.dst) {
      for (u32 j = 0; j < m.n; ++j) row[m.dst + j] = value;
      written = m.n;
    }
    sum = 31 * sum + written + row[m.src];
  }
  for (u32 j = 0; j < move_width; ++j) sum = 31 * sum + row[j];
  return sum;
}

BenchWorkload bench_workloads[] = {
  [match_job] = {"slices/match_u32", {"oak", "oak_span", "c_memcmp"}, 3, setup_match, run, teardown, 0, 0},
  [equal_job] = {"slices/equal_u32", {"oak", "oak_span", "c_memcmp"}, 3, setup_equal, run_equal, teardown, 0, 0},
  [mismatch_job] = {"slices/mismatch_u32", {"oak", "oak_by", "c_loop"}, 3, setup_mismatch, run_mismatch, teardown, 0, 0},
  [order_job] = {"slices/order_u32", {"oak", "oak_by", "c_loop"}, 3, setup_order, run_order, teardown, 0, 0},
  [first_job] = {"slices/find_u32", {"oak", "oak_by", "c_scalar"}, 3, setup_search, run_first, teardown, 0, 0},
  [last_job] = {"slices/find_last_u32", {"oak", "oak_by", "c_scalar"}, 3, setup_search, run_last, teardown, 0, 0},
  [move_job] = {"slices/move_u32", {"oak", "c_memmove"}, 2, setup_moves, run_moves, teardown_moves, 0, 0},
  [copy_job] = {"slices/copy_u32", {"oak", "oak_prefix", "c_memcpy"}, 3, setup_moves, run_copies, teardown_moves, 0, 0},
  [fill_job] = {"slices/fill_u32", {"oak", "oak_span", "c_loop"}, 3, setup_moves, run_fills, teardown_moves, 0, 0},
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
