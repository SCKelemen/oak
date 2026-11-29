#define main oak_bench_unused_main
#include "oak_stream.c"
#undef main
#include "runner.h"

static uint8_t *input;
static size_t length;

static void setup(double scale) {
  size_t frames = bench_scaled(scale, 16384);
  length = frames * 257;
  input = bench_alloc(length);
  bench_fill_bytes(input, length, 42);
  bench_workloads[0].items = frames;
  bench_workloads[0].bytes = length;
}

static size_t limited_read(size_t *pos, uint64_t *left, uint8_t *dst, size_t capacity) {
  size_t n = *left < capacity ? (size_t)*left : capacity;
  if (n > length - *pos) n = length - *pos;
  if (n == 0) return 0;
  memcpy(dst, input + *pos, n);
  *pos += n;
  *left -= n;
  return n;
}

static uint64_t run(int backend) {
  if (backend == 0) return oak_limited_frames((oak_view_u8){input, (u32)length});
  uint8_t chunk[64];
  size_t pos = 0;
  uint64_t sum = 0;
  while (pos < length) {
    uint64_t left = 257;
    size_t n;
    while ((n = limited_read(&pos, &left, chunk, sizeof chunk)) != 0)
      sum = sum * 31 + chunk[0] + chunk[n - 1];
  }
  return sum;
}

static void teardown(void) { free(input); }

/* Start past a retained prefix and leave the last source block three bytes
   too long. Both backends check the entire destination on their first run. */
static uint8_t *output;
static size_t width;
static int checked[3];

static void setup_write(double scale, size_t block, int slot) {
  width = block;
  size_t blocks = bench_scaled(scale, 4194304 / block);
  length = blocks * block;
  input = bench_alloc(length);
  output = bench_alloc(5 + length - 3);
  bench_fill_bytes(input, length, 42);
  checked[0] = checked[1] = 0;
  bench_workloads[slot].items = blocks;
  bench_workloads[slot].bytes = length - 3;
}

static void setup_small(double scale) { setup_write(scale, 17, 1); }
static void setup_large(double scale) { setup_write(scale, 4096, 2); }

static uint64_t write_blocks(int backend) {
  const u32 capacity = (u32)(5 + length - 3);
  u32 pos = 5;
  uint64_t sum = 0;
  if (!checked[backend]) memset(output, 0xa5, capacity);
  for (size_t off = 0; off < length; off += width) {
    u32 n;
    if (backend == 0) {
      oak_stream__Transfer t = oak_stream__write((oak_span_u32){&pos, 1},
          (oak_span_u8){output, capacity}, (oak_view_u8){input + off, (u32)width});
      n = t.count;
      if (oak_stream__is_uready(t.status) != (off + width < length) || t.cause) abort();
    } else {
      n = (u32)width < capacity - pos ? (u32)width : capacity - pos;
      memcpy(output + pos, input + off, n);
      pos += n;
    }
    if (!n || pos > capacity) abort();
    sum = sum * 31 + output[pos - 1] + n;
  }
  if (!checked[backend]) {
    if (pos != capacity || memcmp(input, output + 5, length - 3)) abort();
    for (size_t i = 0; i < 5; ++i) if (output[i] != 0xa5) abort();
    checked[backend] = 1;
  }
  return sum;
}

static void teardown_write(void) { free(input); free(output); }

static void setup_headers(double scale) {
  size_t frames = bench_scaled(scale, 65536);
  length = frames * 61;
  input = bench_alloc(length);
  output = bench_alloc(length);
  bench_fill_bytes(input, length, 42);
  checked[0] = checked[1] = 0;
  bench_workloads[3].items = frames;
  bench_workloads[3].bytes = frames * 8;
}

static uint64_t headers_run(int backend) {
  uint64_t sum = 0;
  if (!checked[backend]) memset(output, 0, length);
  if (backend == 0) {
    sum = oak_positioned_headers((oak_view_u8){input, (u32)length},
        (oak_span_u8){output, (u32)length});
  } else {
    for (size_t at = 0; at < length; at += 61) {
      uint8_t header[4];
      memcpy(header, input + at + 3, sizeof header);
      memcpy(output + length - 61 - at + 3, header, sizeof header);
      sum = sum * 31 + header[0] + header[3];
    }
  }
  if (!checked[backend]) {
    uint8_t expected[61] = {0};
    for (size_t at = 0; at < length; at += 61) {
      memcpy(expected + 3, input + length - 61 - at + 3, 4);
      if (memcmp(output + at, expected, sizeof expected)) abort();
    }
    checked[backend] = 1;
  }
  return sum;
}

static void setup_limited_writes(double scale) {
  size_t frames = bench_scaled(scale, 65536);
  length = frames * 64;
  input = bench_alloc(length);
  output = bench_alloc(length);
  bench_fill_bytes(input, length, 42);
  memset(checked, 0, sizeof checked);
  uint64_t bytes = 0;
  for (size_t at = 0; at < length; at += 64) bytes += input[at] % 65;
  bench_workloads[4].items = frames;
  bench_workloads[4].bytes = bytes;
}

/* The two fixed-width copies cover [0,n) even when their ends overlap.
   Each record here has separate source and destination storage, and n <= 64. */
static inline void copy_short(uint8_t *dst, const uint8_t *src, size_t n) {
  if (n >= 32) {
    memcpy(dst, src, 32);
    memcpy(dst + n - 32, src + n - 32, 32);
  } else if (n >= 16) {
    memcpy(dst, src, 16);
    memcpy(dst + n - 16, src + n - 16, 16);
  } else if (n >= 8) {
    memcpy(dst, src, 8);
    memcpy(dst + n - 8, src + n - 8, 8);
  } else if (n >= 4) {
    memcpy(dst, src, 4);
    memcpy(dst + n - 4, src + n - 4, 4);
  } else if (n) {
    dst[0] = src[0];
    dst[n / 2] = src[n / 2];
    dst[n - 1] = src[n - 1];
  }
}

static inline uint64_t limited_writes_c(int use_short_copy) {
  uint64_t sum = 0;
  for (size_t at = 0; at < length; at += 64) {
    size_t n = input[at] % 65;
    if (use_short_copy) copy_short(output + at, input + at, n);
    else memcpy(output + at, input + at, n);
    sum = sum * 31 + n + output[at];
  }
  return sum;
}

static uint64_t limited_writes_run(int backend) {
  if (!checked[backend]) memset(output, 0xa5, length);
  uint64_t sum;
  if (backend == 0) {
    sum = oak_limited_writes((oak_view_u8){input, (u32)length},
        (oak_span_u8){output, (u32)length});
  } else {
    sum = backend == 1 ? limited_writes_c(0) : limited_writes_c(1);
  }
  if (!checked[backend]) {
    for (size_t at = 0; at < length; at += 64) {
      size_t n = input[at] % 65;
      if (memcmp(output + at, input + at, n)) abort();
      for (size_t i = n; i < 64; ++i) if (output[at + i] != 0xa5) abort();
    }
    checked[backend] = 1;
  }
  return sum;
}

BenchWorkload bench_workloads[] = {
  {"stream/limited_frames", {"oak", "c_memcpy"}, 2, setup, run, teardown, 0, 0},
  {"stream/write_17", {"oak", "c_memcpy"}, 2, setup_small, write_blocks, teardown_write, 0, 0},
  {"stream/write_4096", {"oak", "c_memcpy"}, 2, setup_large, write_blocks, teardown_write, 0, 0},
  {"stream/positioned_headers", {"oak", "c_memcpy"}, 2, setup_headers, headers_run, teardown_write, 0, 0},
  {"stream/limited_writes", {"oak", "c_memcpy", "c_short"}, 3, setup_limited_writes, limited_writes_run, teardown_write, 0, 0},
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
