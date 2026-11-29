#define main oak_bench_unused_main
#include "oak_path.c"
#undef main
#include "runner.h"

typedef struct {
  char text[64];
  uint32_t size;
} PathName;

static PathName *names;
static size_t count;

static void setup(double scale) {
  const char *suffixes[] = {"/src/main.oak", "/目录/é", "/../other",
    "/../../outside", "//leaf", "/./leaf", "/bad\xff", "/leaf/"};
  count = bench_scaled(scale, 65536);
  names = bench_alloc(count * sizeof(*names));
  size_t bytes = 0;
  for (size_t i = 0; i < count; ++i) {
    int n = snprintf(names[i].text, sizeof(names[i].text), "%04x%s",
        (unsigned)(i & 0xffff), suffixes[i % 8]);
    if (n < 0 || (size_t)n >= sizeof(names[i].text)) abort();
    names[i].size = (uint32_t)n;
    bytes += names[i].size;
  }
  for (int i = 0; i < bench_workload_count; ++i) {
    bench_workloads[i].items = count;
    bench_workloads[i].bytes = bytes;
  }
}

/* Unix lexical locality over counted raw bytes. memchr finds the next
   separator without creating a terminated string or a cleaned path. */
static int c_local(const uint8_t *name, size_t size) {
  if (size == 0 || name[0] == '/') return 0;
  size_t depth = 0;
  for (size_t at = 0; at < size;) {
    const uint8_t *part = name + at;
    const uint8_t *slash = memchr(part, '/', size - at);
    size_t end = slash ? (size_t)(slash - name) : size;
    size_t width = end - at;
    if (width == 2 && part[0] == '.' && part[1] == '.') {
      if (depth == 0) return 0;
      --depth;
    } else if (width && (width != 1 || part[0] != '.')) {
      ++depth;
    }
    at = slash ? end + 1 : end;
  }
  return 1;
}

static uint64_t local_run(int backend) {
  uint64_t sum = 0;
  for (size_t i = 0; i < count; ++i) {
    oak_view_u8 name = {(const uint8_t *)names[i].text, names[i].size};
    sum = sum * 31 + (backend ? c_local(name.base, name.len) : oak_local_name(name));
  }
  return sum;
}

static uint64_t fs_run(int backend) {
  (void)backend;
  uint64_t sum = 0;
  for (size_t i = 0; i < count; ++i) {
    oak_view_u8 name = {(const uint8_t *)names[i].text, names[i].size};
    sum = sum * 31 + oak_fs_name(name);
  }
  return sum;
}

static void teardown(void) { free(names); }

BenchWorkload bench_workloads[] = {
  {"path/is_local", {"oak", "c_memchr"}, 2, setup, local_run, teardown, 0, 0},
  {"path/valid_fs_name", {"oak"}, 1, setup, fs_run, teardown, 0, 0},
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
