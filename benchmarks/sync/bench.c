/* The sync benchmark driver (benchmarks/sync/README.md): appended to the C
   the Oak compiler emits for benchmarks/sync/oak, it owns every primitive,
   runs the loops on pthreads released together, and prints one JSON line
   per (benchmark, implementation, thread count) with the wall time per
   operation. The C references — pthread_mutex_t, pthread_rwlock_t and, on
   Darwin, os_unfair_lock and a three-state futex mutex over __ulock_wait
   in the shape of Zig's std.Thread.Mutex — run the same loop shapes over
   the same data. A last pair of rows measures false sharing itself: two
   threads incrementing two cells 64 and 128 bytes apart.
   Every run checks its result (no lost update, no torn pair, no permit
   over the bound) before its timing counts. */
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef __APPLE__
#include <os/lock.h>
#endif

#ifndef OPS
#define OPS 2000000u
#endif
#ifndef WORK
#define WORK 0u
#endif
#ifndef PERMITS
#define PERMITS 2u
#endif
#ifndef WRITE_EVERY
#define WRITE_EVERY 64u
#endif
#define MAXT 32

static double now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

/* Each thread's private state on its own lines. */
typedef struct { u64 state; u32 result; char pad[116]; } __attribute__((aligned(128))) slot_t;
static slot_t slots[MAXT];
static pthread_t threads[MAXT];

/* A start gate: workers wait for `go`, so thread creation is not timed. */
static _Atomic(int) gate;
static _Atomic(int) ready;
static void wait_gate(void) {
  atomic_fetch_add(&ready, 1);
  while (!atomic_load_explicit(&gate, memory_order_acquire)) { }
}

static u32 per_thread;

/* The shared data, each primitive and its payload on separate lines. */
static struct { oak_sync__Mutex m[1]; char pad[112]; } __attribute__((aligned(128))) oak_mu;
static struct { oak_sync__SpinLock l[1]; char pad[124]; } __attribute__((aligned(128))) oak_sl;
static struct { oak_sync__Semaphore s[1]; char pad[112]; } __attribute__((aligned(128))) oak_sem;
static struct { oak_sync__RwMutex m[1]; } __attribute__((aligned(128))) oak_rw;
static struct { pthread_mutex_t m; } __attribute__((aligned(128))) pt_mu;
static struct { pthread_rwlock_t m; } __attribute__((aligned(128))) pt_rw;
#ifdef __APPLE__
static struct { os_unfair_lock l; } __attribute__((aligned(128))) uf_mu;
#endif
static struct { u64 v[2]; } __attribute__((aligned(128))) shared;
static struct { _Atomic(u32) v[1]; } __attribute__((aligned(128))) held;

#define PRIV(a) (oak_span_u64){ &((slot_t *)(a))->state, 1 }
#define TOTAL (oak_span_u64){ shared.v, 1 }
#define PAIR (oak_span_u64){ shared.v, 2 }

static void c_think(slot_t *s) {
  u64 x = s->state;
  for (u32 i = 0; i < WORK; i++) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; }
  s->state = x;
}

static void *oak_mutex_thread(void *a) { wait_gate(); oak_bench_mutex((oak_span_oak_sync_Mutex){ oak_mu.m, 1 }, TOTAL, PRIV(a), per_thread, WORK); return NULL; }
static void *oak_spin_thread(void *a) { wait_gate(); oak_bench_spin((oak_span_oak_sync_SpinLock){ oak_sl.l, 1 }, TOTAL, PRIV(a), per_thread, WORK); return NULL; }
static void *oak_sem_thread(void *a) {
  wait_gate();
  ((slot_t *)a)->result = oak_bench_sem((oak_span_oak_sync_Semaphore){ oak_sem.s, 1 }, (oak_span_Atomic_u32){ held.v, 1 }, PRIV(a), per_thread, WORK, PERMITS);
  return NULL;
}
static void *oak_rw_read_thread(void *a) { wait_gate(); ((slot_t *)a)->result = oak_bench_rw((oak_span_oak_sync_RwMutex){ oak_rw.m, 1 }, PAIR, PRIV(a), per_thread, WORK, 0); return NULL; }
static void *oak_rw_mixed_thread(void *a) { wait_gate(); ((slot_t *)a)->result = oak_bench_rw((oak_span_oak_sync_RwMutex){ oak_rw.m, 1 }, PAIR, PRIV(a), per_thread, WORK, WRITE_EVERY); return NULL; }
static void *think_thread(void *a) { wait_gate(); oak_bench_think(PRIV(a), per_thread, WORK); return NULL; }

static void *pt_mutex_thread(void *a) {
  wait_gate();
  for (u32 i = 0; i < per_thread; i++) {
    pthread_mutex_lock(&pt_mu.m);
    shared.v[0]++;
    pthread_mutex_unlock(&pt_mu.m);
    c_think(a);
  }
  return NULL;
}
#ifdef __APPLE__
static void *uf_mutex_thread(void *a) {
  wait_gate();
  for (u32 i = 0; i < per_thread; i++) {
    os_unfair_lock_lock(&uf_mu.l);
    shared.v[0]++;
    os_unfair_lock_unlock(&uf_mu.l);
    c_think(a);
  }
  return NULL;
}
#endif
#ifdef __APPLE__
/* The reference a futex realization of the same lock would be: Drepper's
   three states with the kernel comparing the word itself (__ulock_wait,
   the primitive under os_unfair_lock and libc++), spinning as Zig's
   std.Thread.Mutex does (100 hints while the lock is held uncontended). */
extern int __ulock_wait(uint32_t operation, void *addr, uint64_t value, uint32_t timeout);
extern int __ulock_wake(uint32_t operation, void *addr, uint64_t wake_value);
static struct { _Atomic(u32) word; } __attribute__((aligned(128))) fx_mu;
static void fx_lock_slow(void) {
  u32 seen = atomic_load_explicit(&fx_mu.word, memory_order_relaxed);
  for (int spin = 0; spin < 100 && seen == 1; spin++) {
    __asm__ __volatile__("isb");
    seen = atomic_load_explicit(&fx_mu.word, memory_order_relaxed);
    if (seen == 0) {
      u32 expect = 0;
      if (atomic_compare_exchange_strong_explicit(&fx_mu.word, &expect, 1, memory_order_acquire, memory_order_relaxed)) return;
      seen = expect;
    }
  }
  while (atomic_exchange_explicit(&fx_mu.word, 2, memory_order_acquire) != 0) __ulock_wait(1, &fx_mu.word, 2, 0);
}
static void *fx_mutex_thread(void *a) {
  wait_gate();
  for (u32 i = 0; i < per_thread; i++) {
    u32 expect = 0;
    if (!atomic_compare_exchange_strong_explicit(&fx_mu.word, &expect, 1, memory_order_acquire, memory_order_relaxed)) fx_lock_slow();
    shared.v[0]++;
    if (atomic_exchange_explicit(&fx_mu.word, 0, memory_order_release) == 2) __ulock_wake(1, &fx_mu.word, 0);
    c_think(a);
  }
  return NULL;
}
#endif

/* False sharing, measured: two threads, each incrementing its own cell. */
static struct { _Atomic(u64) cell[32]; } __attribute__((aligned(256))) fs;
static u32 fs_stride;
static void *fs_thread(void *a) {
  slot_t *s = a;
  _Atomic(u64) *cell = &fs.cell[(s - slots) * fs_stride];
  wait_gate();
  for (u32 i = 0; i < per_thread; i++) atomic_fetch_add_explicit(cell, 1, memory_order_relaxed);
  return NULL;
}

static u32 pt_rw_loop(slot_t *s, u32 write_every) {
  u32 torn = 0;
  for (u32 i = 0; i < per_thread; i++) {
    if (write_every != 0 && i % write_every == 0) {
      pthread_rwlock_wrlock(&pt_rw.m);
      shared.v[0]++; shared.v[1]++;
      pthread_rwlock_unlock(&pt_rw.m);
    } else {
      pthread_rwlock_rdlock(&pt_rw.m);
      if (shared.v[0] != shared.v[1]) torn++;
      pthread_rwlock_unlock(&pt_rw.m);
    }
    c_think(s);
  }
  return torn;
}
static void *pt_rw_read_thread(void *a) { wait_gate(); ((slot_t *)a)->result = pt_rw_loop(a, 0); return NULL; }
static void *pt_rw_mixed_thread(void *a) { wait_gate(); ((slot_t *)a)->result = pt_rw_loop(a, WRITE_EVERY); return NULL; }

/* run times `t` threads of `fn`, each doing OPS / t operations, and
   returns the wall time per operation. */
static double run(int t, void *(*fn)(void *)) {
  per_thread = OPS / (u32)t;
  shared.v[0] = shared.v[1] = 0;
  atomic_store(&gate, 0);
  atomic_store(&ready, 0);
  for (int i = 0; i < t; i++) {
    slots[i].state = 0x9e3779b97f4a7c15ull * (u64)(i + 1);
    slots[i].result = 0;
    if (pthread_create(&threads[i], NULL, fn, &slots[i]) != 0) { fprintf(stderr, "pthread_create failed\n"); exit(2); }
  }
  while (atomic_load(&ready) != t) { }
  double start = now_ns();
  atomic_store_explicit(&gate, 1, memory_order_release);
  for (int i = 0; i < t; i++) pthread_join(threads[i], NULL);
  double elapsed = now_ns() - start;
  return elapsed / ((double)per_thread * t);
}

static u32 results(int t) { u32 sum = 0; for (int i = 0; i < t; i++) sum += slots[i].result; return sum; }

static void emit(const char *bench, const char *impl, int t, double ns) {
  printf("{\"bench\":\"%s\",\"impl\":\"%s\",\"threads\":%d,\"work\":%u,\"ops\":%u,\"ns_per_op\":%.2f}\n", bench, impl, t, WORK, per_thread * (u32)t, ns);
}

static void fail(const char *what, int t) { fprintf(stderr, "%s failed its check at %d threads\n", what, t); exit(1); }

int main(int argc, char **argv) {
  static const int counts[] = { 1, 2, 4, 8, 12, 16, 32 };
  const char *only = argc > 1 ? argv[1] : "";
  pthread_mutex_init(&pt_mu.m, NULL);
  pthread_rwlock_init(&pt_rw.m, NULL);
  for (unsigned k = 0; k < sizeof counts / sizeof counts[0]; k++) {
    int t = counts[k];
    double ns;
    if (!*only || !strcmp(only, "think")) {
      ns = run(t, think_thread);
      emit("think", "none", t, ns);
    }
    if (!*only || !strcmp(only, "mutex")) {
      ns = run(t, oak_mutex_thread);
      if (shared.v[0] != (u64)per_thread * t) fail("oak mutex", t);
      emit("mutex", "oak", t, ns);
      ns = run(t, pt_mutex_thread);
      if (shared.v[0] != (u64)per_thread * t) fail("pthread mutex", t);
      emit("mutex", "pthread_mutex", t, ns);
#ifdef __APPLE__
      ns = run(t, uf_mutex_thread);
      if (shared.v[0] != (u64)per_thread * t) fail("os_unfair_lock", t);
      emit("mutex", "os_unfair_lock", t, ns);
      ns = run(t, fx_mutex_thread);
      if (shared.v[0] != (u64)per_thread * t) fail("ulock futex mutex", t);
      emit("mutex", "futex3_ulock", t, ns);
#endif
    }
    if (!*only || !strcmp(only, "spin")) {
      ns = run(t, oak_spin_thread);
      if (shared.v[0] != (u64)per_thread * t) fail("oak spin lock", t);
      emit("spinlock", "oak", t, ns);
    }
    if (!*only || !strcmp(only, "sem")) {
      oak_bench_sem_setup((oak_span_oak_sync_Semaphore){ oak_sem.s, 1 }, PERMITS);
      ns = run(t, oak_sem_thread);
      if (results(t) != 0 || oak_sync__sem_uavailable((oak_span_oak_sync_Semaphore){ oak_sem.s, 1 }) != PERMITS) fail("oak semaphore", t);
      emit("semaphore", "oak", t, ns);
    }
    if (!*only || !strcmp(only, "rw")) {
      ns = run(t, oak_rw_read_thread);
      if (results(t) != 0) fail("oak rwmutex read", t);
      emit("rw_read", "oak", t, ns);
      ns = run(t, pt_rw_read_thread);
      if (results(t) != 0) fail("pthread rwlock read", t);
      emit("rw_read", "pthread_rwlock", t, ns);
      ns = run(t, oak_rw_mixed_thread);
      if (results(t) != 0 || shared.v[0] != shared.v[1]) fail("oak rwmutex mixed", t);
      emit("rw_mixed", "oak", t, ns);
      ns = run(t, pt_rw_mixed_thread);
      if (results(t) != 0 || shared.v[0] != shared.v[1]) fail("pthread rwlock mixed", t);
      emit("rw_mixed", "pthread_rwlock", t, ns);
    }
  }
  if (!*only || !strcmp(only, "false_sharing")) {
    fs_stride = 8;
    emit("false_sharing", "cells_64_apart", 2, run(2, fs_thread));
    fs_stride = 16;
    emit("false_sharing", "cells_128_apart", 2, run(2, fs_thread));
  }
  return 0;
}
