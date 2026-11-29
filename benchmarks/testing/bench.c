/* The testing-library benchmark driver (benchmarks/testing/README.md):
   appended to the C the Oak compiler emits for benchmarks/testing/oak. It
   defines the test reporter hooks `oak test` would supply (a benchmark
   never fails a check; a call aborts), times each Oak workload, and holds
   the plain C form of the scheduler pick loop as the ceiling for
   `sched_pick`. One JSON line per workload. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

void oak_test_host_fail(uint32_t id) { fprintf(stderr, "check %u failed\n", id); abort(); }
void oak_test_host_fail_values(uint32_t id, uint64_t got, uint64_t want, uint32_t kind) { (void)got; (void)want; (void)kind; oak_test_host_fail(id); }
void oak_test_host_discard(void) { abort(); }
void oak_test_host_classify(uint32_t id) { (void)id; }
void oak_test_host_liveness(uint32_t id) { oak_test_host_fail(id); }
void oak_test_host_trace(uint32_t id, uint64_t a, uint64_t b) { (void)id; (void)a; (void)b; }
void oak_test_host_command(uint32_t kind, uint32_t target, uint32_t value) { (void)kind; (void)target; (void)value; }
uint32_t oak_test_host_command_limit(void) { return 0; }

static double now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

/* The ceiling: the bounded-preemption pick of testing/simulation for four
   always-enabled threads and an unbounded budget, written directly in C
   over the same tape (xorshift32 bytes, rewound when fewer than eight
   remain) — one byte decides whether to preempt, a little-endian word
   reduced modulo three picks the other thread. */
static uint8_t c_tape[65536];
static void c_fill_tape(void) {
  uint32_t x = 2463534242u;
  for (uint32_t i = 0; i < 65536; i++) { x ^= x << 13; x ^= x >> 17; x ^= x << 5; c_tape[i] = (uint8_t)(x >> 11); }
}
__attribute__((noinline)) static uint64_t c_sched_pick(uint32_t iters) {
  uint32_t offset = 0, current = 64;
  uint64_t sum = 0;
  for (uint32_t i = 0; i < iters; i++) {
    if (offset + 8 > 65536) offset = 0;
    uint32_t chosen;
    if (current < 4) {
      chosen = current;
      if (c_tape[offset++] >= 192) {
        uint32_t w = (uint32_t)c_tape[offset] | ((uint32_t)c_tape[offset + 1] << 8) | ((uint32_t)c_tape[offset + 2] << 16) | ((uint32_t)c_tape[offset + 3] << 24);
        offset += 4;
        uint32_t k = w % 3;
        chosen = k < current ? k : k + 1;
      }
    } else {
      uint32_t w = (uint32_t)c_tape[offset] | ((uint32_t)c_tape[offset + 1] << 8) | ((uint32_t)c_tape[offset + 2] << 16) | ((uint32_t)c_tape[offset + 3] << 24);
      offset += 4;
      chosen = w % 4;
    }
    current = chosen;
    sum += chosen;
  }
  return sum;
}

typedef struct {
  const char *name;
  const char *unit;
  u64 (*run)(u32);
  u32 iters;
  double per_iter; /* units of work per iteration */
} workload;

static const workload workloads[] = {
  {"draw/test_byte", "draws", oak_bench_test_byte, 20000000, 1},
  {"draw/test_u32", "draws", oak_bench_test_u32, 20000000, 1},
  {"draw/word", "draws", oak_bench_word, 20000000, 1},
  {"draw/range", "draws", oak_bench_range, 20000000, 1},
  {"draw/range_u64", "draws", oak_bench_range_u64, 20000000, 1},
  {"draw/any_u32", "draws", oak_bench_any_u32, 20000000, 1},
  {"draw/any_f64", "draws", oak_bench_any_f64, 20000000, 1},
  {"batch/fill_bytes_256", "bytes", oak_bench_fill_bytes_256, 1000000, 256},
  {"single/test_byte_256", "bytes", oak_bench_single_bytes_256, 1000000, 256},
  {"batch/fill_range_64", "draws", oak_bench_fill_range_64, 1000000, 64},
  {"single/range_64", "draws", oak_bench_single_range_64, 1000000, 64},
  {"fill/permutation_64", "elements", oak_bench_permutation_64, 1000000, 64},
  {"fill/ascending_64", "elements", oak_bench_ascending_64, 500000, 64},
  {"fill/utf8_64", "bytes", oak_bench_utf8_64, 1000000, 64},
  {"property/floor", "cases", oak_bench_property_floor, 20000000, 1},
  {"net/3_nodes", "rounds", oak_bench_net_3, 5000000, 1},
  {"net/16_nodes", "rounds", oak_bench_net_16, 5000000, 1},
  {"net/128_nodes", "rounds", oak_bench_net_128, 5000000, 1},
  {"net/128_nodes_1500_in_flight", "rounds", oak_bench_net_128_loaded, 500000, 1},
  {"queue/sim_next_64", "events", oak_bench_sim_queue_64, 5000000, 1},
  {"sched/pick", "picks", oak_bench_sched_pick, 20000000, 1},
  {"sched/pick_pct", "picks", oak_bench_sched_pick_pct, 20000000, 1},
  {"sched/pick_c_ceiling", "picks", c_sched_pick, 20000000, 1},
  {"sched/schedules_2x6_bound2", "schedules", oak_bench_schedules, 2000, 62}, /* 62 schedules per enumeration */
  {"linearizable/8_ops", "histories", oak_bench_linearizable_8, 200000, 1},
  {"linearizable/32_ops", "histories", oak_bench_linearizable_32, 50000, 1},
  {"linearizable/64_ops", "histories", oak_bench_linearizable_64, 20000, 1},
  /* 60 operations on 6 keys, 54 writes open at once; the checksum is the
     mean steps of one check, with the verdict above bit 40. */
  {"keyed/60_ops_holds_per_key", "histories", oak_bench_keyed_holds_per_key, 200, 1},
  {"keyed/60_ops_holds_whole", "histories", oak_bench_keyed_holds_whole, 2, 1},
  {"keyed/60_ops_violation_per_key", "histories", oak_bench_keyed_violation_per_key, 200, 1},
  {"keyed/60_ops_violation_whole", "histories", oak_bench_keyed_violation_whole, 2, 1},
};

int main(int argc, char **argv) {
  c_fill_tape();
  for (size_t w = 0; w < sizeof workloads / sizeof workloads[0]; w++) {
    if (argc > 1 && strstr(workloads[w].name, argv[1]) == NULL) continue;
    u64 checksum = workloads[w].run(workloads[w].iters / 16 + 1); /* warm up */
    double t0 = now_ns();
    checksum = workloads[w].run(workloads[w].iters);
    double ns = now_ns() - t0;
    double work = (double)workloads[w].iters * workloads[w].per_iter;
    printf("{\"workload\":\"%s\",\"unit\":\"%s\",\"iterations\":%u,\"ns_per_unit\":%.3f,\"units_per_second\":%.0f,\"checksum\":\"%llu\"}\n",
           workloads[w].name, workloads[w].unit, workloads[w].iters, ns / work, work * 1e9 / ns, (unsigned long long)checksum);
    fflush(stdout);
  }
  return 0;
}
