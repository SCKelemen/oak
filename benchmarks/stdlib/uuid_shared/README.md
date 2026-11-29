# Shared version 7 generator thread scaling

```sh
sh benchmarks/stdlib/uuid_shared/run.sh > results.jsonl
sh benchmarks/stdlib/uuid_shared/run.sh shared_v7     # one workload
```

`oak/main.oak` exports worker loops; `harness.c` owns the generator cell
(alone on a 128-byte line), the mutex and the pthreads, starts 1, 2, 4, 8
and 12 threads behind a gate, and reports the best of five samples as values
per second over all threads; `goref/main.go` is the same generator over an
`atomic.Uint64` with `CompareAndSwap` and goroutines. Each thread draws
2,000,000 values at one fixed clock reading, so the shared counter fills and
borrows from the next millisecond throughout and the benchmark measures the
compare-exchange, not the clock. After each shared sample the generator word
must equal the clock reading plus one step per value, or the run fails.

Workloads: `shared_v7` (`uuidshared_v7`, one generator for all threads, each
thread its own xoshiro for the random bits), `mutex_v7_monotonic` (one
`uuid_v7_monotonic` generator and one xoshiro under a mutex),
`owned_v7_monotonic` (a `uuid_v7_monotonic` generator per thread, nothing
shared: the ceiling).

It is separate from `run.py` because that harness times one thread.
Recorded numbers and what they show are in [RESULTS.md](../RESULTS.md).
