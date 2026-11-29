/* Thread-scaling harness for the shared version 7 generator; appended to the
   C the Oak compiler emits for oak/main.oak (see run.sh). For each workload
   and each thread count it starts the threads behind a gate, times the
   region from release to the last join, repeats SAMPLES times and prints
   the best as values per second over all threads together. Every thread
   draws VALUES values at one fixed clock reading, so the shared generator's
   16-bit counter fills and borrows from the next millisecond throughout:
   the benchmark measures the compare-exchange, not the clock. */
#define _POSIX_C_SOURCE 200809L
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifndef VALUES
#define VALUES 2000000u /* per thread */
#endif
#ifndef SAMPLES
#define SAMPLES 5
#endif
#define MAXT 12
#define NOW 1700000000000ull

/* The shared word alone on a cache line (128 bytes on Apple silicon). */
static _Alignas(128) _Atomic(u64) cell[1];
static _Alignas(128) oak_uuid__UuidV7State locked_gen[1];
static oak_random__Xoshiro locked_state[1];
static _Alignas(128) pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static int workload, started;
static pthread_mutex_t gate = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t go = PTHREAD_COND_INITIALIZER;

typedef struct { u32 id; u64 result; } arg_t;

static u64 now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (u64)ts.tv_sec * 1000000000ull + (u64)ts.tv_nsec;
}

enum { W_SHARED, W_MUTEX, W_OWNED, W_COUNT };
static const char *names[W_COUNT] = { "shared_v7", "mutex_v7_monotonic", "owned_v7_monotonic" };

static void *run(void *p) {
  arg_t *a = p;
  pthread_mutex_lock(&gate);
  while (!started) pthread_cond_wait(&go, &gate);
  pthread_mutex_unlock(&gate);
  switch (workload) {
  case W_SHARED: a->result = oak_shared_draw((oak_span_Atomic_u64){ cell, 1 }, NOW, a->id + 1, VALUES); break;
  case W_MUTEX:
    for (u32 i = 0; i < VALUES; i++) {
      pthread_mutex_lock(&lock);
      a->result ^= oak_locked_one((oak_span_oak_uuid_UuidV7State){ locked_gen, 1 }, NOW, (oak_span_oak_random_Xoshiro){ locked_state, 1 });
      pthread_mutex_unlock(&lock);
    }
    break;
  default: a->result = oak_owned_draw(NOW, a->id + 1, VALUES); break;
  }
  return 0;
}

static double sample(int w, int threads) {
  pthread_t th[MAXT];
  arg_t args[MAXT];
  workload = w;
  started = 0;
  oak_shared_reset((oak_span_Atomic_u64){ cell, 1 });
  oak_locked_reset((oak_span_oak_uuid_UuidV7State){ locked_gen, 1 }, (oak_span_oak_random_Xoshiro){ locked_state, 1 });
  for (int i = 0; i < threads; i++) { args[i].id = (u32)i; args[i].result = 0; pthread_create(&th[i], 0, run, &args[i]); }
  pthread_mutex_lock(&gate);
  started = 1;
  u64 t0 = now_ns();
  pthread_cond_broadcast(&go);
  pthread_mutex_unlock(&gate);
  for (int i = 0; i < threads; i++) pthread_join(th[i], 0);
  u64 ns = now_ns() - t0;
  if (w == W_SHARED) {
    /* Every value came from one compare-exchange: the word advanced once
       per value from the clock reading. */
    u64 word = oak_shared_word((oak_span_Atomic_u64){ cell, 1 });
    if (word != (NOW << 16) + (u64)threads * VALUES - 1) { fprintf(stderr, "shared generator word is wrong\n"); exit(1); }
  }
  return (double)threads * VALUES / ((double)ns / 1e9);
}

int main(int argc, char **argv) {
  static const int counts[] = { 1, 2, 4, 8, 12 };
  for (int w = 0; w < W_COUNT; w++) {
    if (argc > 1 && strcmp(argv[1], names[w]) != 0) continue;
    for (int c = 0; c < 5; c++) {
      int threads = counts[c];
      double best = 0;
      for (int s = 0; s < SAMPLES; s++) {
        double rate = sample(w, threads);
        if (rate > best) best = rate;
      }
      printf("{\"backend\":\"oak\",\"workload\":\"%s\",\"threads\":%d,\"values_per_second\":%.0f}\n", names[w], threads, best);
      fflush(stdout);
    }
  }
  return 0;
}
