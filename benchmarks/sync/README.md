# Sync benchmarks

This harness times the primitives of `stdlib/sync.oak` on threads, through
the blocking calls of `syncnative`, compiled through the C backend and
driven by pthreads. The references are in the same driver —
`pthread_mutex_t`, `pthread_rwlock_t` and, on Darwin, `os_unfair_lock` and
`futex3_ulock`, a three-state futex mutex over `__ulock_wait` spinning as
Zig's `std.Thread.Mutex` does (what a futex realization of the same lock
would be, were the FFI able to pass the word's address) —
and in a Go program using `sync.Mutex`, `sync.RWMutex`, a buffered channel
as a counting semaphore, and a weighted semaphore in the shape of
`golang.org/x/sync/semaphore` written over the standard library (the
harness takes no module dependency). It is separate from
`benchmarks/stdlib` because it needs threads.

Requirements: Python 3, Go (the version in `go.mod`), and a C11 compiler
with pthreads. On this repository's root:

```sh
python3 benchmarks/sync/run.py --output benchmarks/sync/local.json
```

`--ops` sets the operations per run (two million by default, split across
the threads), `--samples` the timed runs (five; medians and minimums are
reported), `--work` the think times to run (`0,100` by default),
`--skip-go` times the C driver alone, `--inspect DIR` keeps the generated C.

## What is measured

One run per (benchmark, implementation, thread count): 1, 2, 4, 8, 12, 16
or 32 threads (the last is oversubscribed on a 16-core machine) are
created, held at a gate, released together, and each performs
`ops / threads` operations; the wall time from the release to the last
join, divided by the operations, is the cost per operation (so with the
total fixed, a lower number at more threads is higher throughput). Thread
creation is not timed. Every run checks its result before its timing
counts: the plain counter under a lock equals the operations, no reader saw
the pair torn, no more permits were held than exist.

An operation is one acquire, a critical section of one plain increment (or
one comparison of the pair, for a reader), one release, and then `work`
rounds of xorshift64 on thread-private state outside the lock. `work = 0`
is back-to-back locking: the thread that releases is the likeliest to
acquire again, so it measures the fast paths and how cheaply waiters stay
out of the way. `work = 100` (a few hundred nanoseconds) lets the lock
change hands, so it measures the handoff: the cache line moving between
cores, spinning against a short hold, parking and waking. The `think` rows
are the work alone.

| Benchmark | Oak (`syncnative`) | References |
| --- | --- | --- |
| `mutex` | `mutex_lock` / `mutex_unlock` | `pthread_mutex_t`, `os_unfair_lock` and `futex3_ulock` (Darwin), Go `sync.Mutex` |
| `spinlock` | `sync.spin_lock` / `spin_unlock` | — |
| `semaphore` | `sem_acquire(1)` / `sem_release(1)`, two permits | Go buffered channel of two; Go weighted semaphore over `sync.Mutex` |
| `rw_read` | `rw_read_lock` / `rw_read_unlock`, readers only | `pthread_rwlock_t`, Go `sync.RWMutex` |
| `rw_mixed` | one write lock in 64 operations, the rest read locks | `pthread_rwlock_t`, Go `sync.RWMutex` |
| `false_sharing` | — (two threads, each incrementing its own atomic cell) | the cells 64 bytes apart against 128 bytes apart |

A parking_lot-style lock (a one-byte lock over an address-keyed hash of
wait queues) was not written for the bridge: `os_unfair_lock` and
`futex3_ulock` already bracket what a word lock over a kernel wait queue
costs here.

The Go runs use goroutines on the Go scheduler, not one thread per
goroutine: a blocked goroutine parks in user space, which is cheaper than
any thread park. The comparison is of what each language's lock costs its
own programs, not of the same mechanism.

Cores are not pinned. Results are in [RESULTS.md](RESULTS.md); raw data
beside it.
