#define main oak_bench_unused_main
#include "oak_url.c"
#undef main
#include "runner.h"

typedef struct {
  char text[64];
  uint32_t length;
} URLInput;
static URLInput *urls;
static size_t count;

static void setup(double scale) {
  count = bench_scaled(scale, 1 << 16);
  urls = bench_alloc(count * sizeof(*urls));
  size_t bytes = 0;
  for (size_t i = 0; i < count; ++i) {
    int n = bench_ipv6_url(urls[i].text, sizeof(urls[i].text), i);
    if (n < 0 || (size_t)n >= sizeof(urls[i].text)) abort();
    urls[i].length = (uint32_t)n;
    bytes += urls[i].length;
  }
  bench_workloads[0].items = count;
  bench_workloads[0].bytes = bytes;
}

static uint64_t run_parse(int backend) {
  (void)backend;
  uint64_t checksum = UINT64_C(14695981039346656037);
  for (size_t i = 0; i < count; ++i) {
    oak_view_u8 src = {(const uint8_t *)urls[i].text, urls[i].length};
    checksum = (checksum ^ oak_bench_url_parse(src)) * UINT64_C(1099511628211);
  }
  return checksum;
}

static void teardown(void) { free(urls); }

BenchWorkload bench_workloads[] = {
  {"url/parse_ipv6", {"oak"}, 1, setup, run_parse, teardown, 0, 0},
};
const int bench_workload_count = 1;
