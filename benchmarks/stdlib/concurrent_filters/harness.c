/* Thread-scaling harness for the concurrent Bloom filters; appended to the
   C the Oak compiler emits for oak/main.oak (see run.sh). For each workload
   and each thread count it starts the threads behind a barrier, times the
   region from release to the last join, repeats SAMPLES times and prints
   the minimum as keys per second (all threads together). The filter is
   sized for 12 bits per key at the largest thread count, so the amount of
   memory, and the load factor reached by a given number of threads, is the
   same for every row. */
#define _POSIX_C_SOURCE 200809L
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifndef KEYS
#define KEYS 2000000u /* per thread */
#endif
#ifndef SAMPLES
#define SAMPLES 5
#endif
#define MAXT 12
#define PROBES 8u

static u32 words, blocks;
static _Atomic(u64) *cells;
static u64 *plain;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static int workload, started;
static pthread_mutex_t gate = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t go = PTHREAD_COND_INITIALIZER;

typedef struct { u32 id; u32 result; } arg_t;

static u64 now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (u64)ts.tv_sec * 1000000000ull + (u64)ts.tv_nsec;
}

enum { W_SHARED, W_SKIPPING, W_MIXED, W_BLOCKED, W_MUTEX, W_PLAIN, W_READD, W_READD_SKIPPING, W_READD_CHECKED, W_COUNT };
static const char *names[W_COUNT] = { "shared_add", "shared_add_skipping", "shared_mixed", "blocked_shared_add", "mutex_plain_add", "plain_add_unlocked", "shared_readd", "shared_readd_skipping", "shared_readd_checked" };

static void *run(void *p) {
  arg_t *a = p;
  pthread_mutex_lock(&gate);
  while (!started) pthread_cond_wait(&go, &gate);
  pthread_mutex_unlock(&gate);
  oak_span_Atomic_u64 s = { cells, words };
  switch (workload) {
  case W_SHARED: case W_READD: a->result = oak_shared_add(s, words, PROBES, a->id, KEYS); break;
  case W_SKIPPING: case W_READD_SKIPPING: a->result = oak_shared_add_skipping(s, words, PROBES, a->id, KEYS); break;
  case W_READD_CHECKED: a->result = oak_shared_add_checked(s, words, PROBES, a->id, KEYS); break;
  case W_MIXED: a->result = oak_shared_mixed(s, words, PROBES, a->id, KEYS); break;
  case W_BLOCKED: a->result = oak_blocked_shared_add(s, blocks, a->id, KEYS); break;
  case W_MUTEX:
    for (u32 i = 0; i < KEYS; i++) {
      pthread_mutex_lock(&lock);
      a->result += oak_plain_add_one((oak_span_u64){ plain, words }, words, PROBES, a->id, i);
      pthread_mutex_unlock(&lock);
    }
    break;
  default: a->result = oak_plain_add((oak_span_u64){ plain, words }, words, PROBES, a->id, KEYS); break;
  }
  return 0;
}

static double sample(int w, int threads, u64 *check) {
  pthread_t th[MAXT];
  arg_t args[MAXT];
  workload = w;
  started = 0;
  if (w < W_READD) {
    for (u32 i = 0; i < words; i++) cells[i] = 0;
    memset(plain, 0, (size_t)words * 8);
  }
  for (int i = 0; i < threads; i++) { args[i].id = (u32)i; args[i].result = 0; pthread_create(&th[i], 0, run, &args[i]); }
  pthread_mutex_lock(&gate);
  started = 1;
  u64 t0 = now_ns();
  pthread_cond_broadcast(&go);
  pthread_mutex_unlock(&gate);
  for (int i = 0; i < threads; i++) pthread_join(th[i], 0);
  u64 ns = now_ns() - t0;
  *check = w == W_MUTEX || w == W_PLAIN ? 0 : oak_shared_ones((oak_span_Atomic_u64){ cells, words });
  return (double)threads * KEYS / ((double)ns / 1e9);
}

int main(int argc, char **argv) {
  static const int counts[] = { 1, 2, 4, 8, 12 };
  words = (u32)(((u64)MAXT * KEYS * 12 + 63) / 64);
  blocks = words / 8;
  cells = aligned_alloc(128, ((size_t)words * 8 + 127) / 128 * 128);
  plain = aligned_alloc(128, ((size_t)words * 8 + 127) / 128 * 128);
  if (!cells || !plain) return 1;
  for (int w = 0; w < W_COUNT; w++) {
    if (argc > 1 && strcmp(argv[1], names[w]) != 0) continue;
    for (int c = 0; c < 5; c++) {
      int threads = counts[c];
      if (w == W_PLAIN && threads != 1) continue;
      double best = 0;
      u64 check = 0;
      if (w >= W_READD) { u64 ignored; sample(W_SHARED, threads, &ignored); }
      for (int s = 0; s < SAMPLES; s++) {
        double rate = sample(w, threads, &check);
        if (rate > best) best = rate;
      }
      printf("{\"backend\":\"oak\",\"workload\":\"%s\",\"threads\":%d,\"keys_per_second\":%.0f,\"ones\":%llu}\n", names[w], threads, best, (unsigned long long)check);
      fflush(stdout);
    }
  }
  return 0;
}
