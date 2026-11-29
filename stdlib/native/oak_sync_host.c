// Reference host shim for the Oak `syncnative` package
// (stdlib/syncnative.oak): the parking port of stdlib/sync.oak on a hosted
// target. It is an event count keyed by a 64-bit number, not a futex,
// because Oak's FFI cannot pass the address of an atomic cell
// (docs/spec/92-ffi.md section 2.5.1), so the state word a futex would
// compare is out of this file's reach:
//
//   key    = oak_sync_host_key()            a fresh nonzero even key
//   ticket = oak_sync_host_prepare(key)     the key's bucket epoch
//   oak_sync_host_commit(key, ticket)       sleep unless a wake of the
//                                           bucket came after the prepare
//   oak_sync_host_wake(key, count)          advance the epoch; wake up to
//                                           count sleepers of key, oldest
//                                           first (0xffffffff: all)
//   oak_sync_host_relax()                   one spin-wait hint
//   oak_sync_host_yield()                   give up the time slice
//
// The caller's contract (stdlib/sync.oak): a waiter re-reads its
// primitive's state between prepare and commit; a waker changes the state
// before wake. Then either the waiter saw the change and does not commit,
// or the wake's epoch advance follows the prepare and the commit returns
// at once or is woken. Commit may return without a wake of its own key
// (another key shares the bucket): callers loop.
//
// Realization: 256 buckets, each a pthread mutex, an epoch, a count of
// queued sleepers and a FIFO of sleepers; each thread sleeps on its own
// condition variable. The FIFO is intrusive: a sleeper's node is the
// thread's own (thread-local) record, doubly linked into the bucket, so
// parking allocates nothing, a wake unlinks in O(1), and a future timed or
// cancelled wait can unlink itself the same way. A wake still walks the
// bucket to find sleepers of its key (keys that hash together share it). POSIX threads rather than futex(2) or __ulock_wait
// so one file serves Linux, macOS and the BSDs; with the state word out
// of reach the kernel's compare-and-sleep would only be comparing this
// file's epoch, which the bucket mutex already protects. A wake that finds
// no sleeper queued takes no lock: the epoch advance and the queued count
// are a store/load pair on both sides (sequentially consistent, the one
// place this design needs it), so either the waker sees the sleeper
// counted or the sleeper sees the epoch moved.
//
// No allocation, no timeouts, no cancellation. A freestanding target
// defines the same six symbols over its own scheduler.
#define _GNU_SOURCE 1
#define _POSIX_C_SOURCE 200809L
#define _DARWIN_C_SOURCE 1
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>

#define OAK_SYNC_BUCKETS 256u

typedef struct oak_sync_sleeper {
    uint64_t key;
    int woken;
    int ready;
    pthread_cond_t cond;
    struct oak_sync_sleeper *prev;
    struct oak_sync_sleeper *next;
} oak_sync_sleeper;

typedef struct {
    pthread_mutex_t lock;
    _Atomic uint32_t epoch;
    _Atomic uint32_t queued;
    oak_sync_sleeper *head;
    oak_sync_sleeper *tail;
} __attribute__((aligned(128))) oak_sync_bucket;

static oak_sync_bucket oak_sync_buckets[OAK_SYNC_BUCKETS];
static pthread_once_t oak_sync_once = PTHREAD_ONCE_INIT;
static _Atomic uint64_t oak_sync_next_key = 2;
static _Thread_local oak_sync_sleeper oak_sync_self;

static void oak_sync_init(void) {
    for (unsigned i = 0; i < OAK_SYNC_BUCKETS; i++) {
        pthread_mutex_init(&oak_sync_buckets[i].lock, 0);
    }
}

// Keys are even and consecutive; a primitive may also use key + 1. The
// multiplier is the 64-bit golden ratio (Fibonacci hashing), so
// neighboring keys land in different buckets.
static oak_sync_bucket *oak_sync_bucket_of(uint64_t key) {
    pthread_once(&oak_sync_once, oak_sync_init);
    return &oak_sync_buckets[(key * 0x9e3779b97f4a7c15ull) >> 56];
}

uint64_t oak_sync_host_key(void) {
    return atomic_fetch_add_explicit(&oak_sync_next_key, 2, memory_order_relaxed);
}

uint32_t oak_sync_host_prepare(uint64_t key) {
    return atomic_load(&oak_sync_bucket_of(key)->epoch);
}

void oak_sync_host_commit(uint64_t key, uint32_t ticket) {
    oak_sync_bucket *b = oak_sync_bucket_of(key);
    oak_sync_sleeper *self = &oak_sync_self;
    if (!self->ready) {
        pthread_cond_init(&self->cond, 0);
        self->ready = 1;
    }
    pthread_mutex_lock(&b->lock);
    // Count first, then look: the waker advances the epoch first, then
    // looks at the count.
    atomic_fetch_add(&b->queued, 1);
    if (atomic_load(&b->epoch) != ticket) {
        atomic_fetch_sub(&b->queued, 1);
        pthread_mutex_unlock(&b->lock);
        return;
    }
    self->key = key;
    self->woken = 0;
    self->next = 0;
    self->prev = b->tail;
    if (b->tail) b->tail->next = self; else b->head = self;
    b->tail = self;
    while (!self->woken) pthread_cond_wait(&self->cond, &b->lock);
    pthread_mutex_unlock(&b->lock);
}

void oak_sync_host_wake(uint64_t key, uint32_t count) {
    oak_sync_bucket *b = oak_sync_bucket_of(key);
    atomic_fetch_add(&b->epoch, 1);
    if (atomic_load(&b->queued) == 0) return;
    pthread_mutex_lock(&b->lock);
    oak_sync_sleeper *s = b->head;
    while (s && count > 0) {
        oak_sync_sleeper *next = s->next;
        if (s->key == key) {
            if (s->prev) s->prev->next = s->next; else b->head = s->next;
            if (s->next) s->next->prev = s->prev; else b->tail = s->prev;
            s->prev = 0;
            s->next = 0;
            s->woken = 1;
            atomic_fetch_sub(&b->queued, 1);
            pthread_cond_signal(&s->cond);
            if (count != 0xffffffffu) count--;
        }
        s = next;
    }
    pthread_mutex_unlock(&b->lock);
}

void oak_sync_host_relax(void) {
#if defined(__aarch64__) || defined(__arm64__)
    // `yield` is a no-op on most AArch64 cores; `isb` is the delay other
    // runtimes settled on (Rust's core::hint::spin_loop, rust-lang/rust
    // pull request 72515).
    __asm__ __volatile__("isb");
#elif defined(__x86_64__) || defined(__i386__)
    __builtin_ia32_pause();
#elif defined(__riscv)
    __asm__ __volatile__(".insn i 0x0F, 0, x0, x0, 0x010");
#endif
}

void oak_sync_host_yield(void) {
    sched_yield();
}
