# Concurrent Bloom filter thread scaling

```sh
sh benchmarks/stdlib/concurrent_filters/run.sh > results.jsonl
sh benchmarks/stdlib/concurrent_filters/run.sh shared_add     # one workload
```

`oak/main.oak` exports worker loops over `probabilistic/filters`'s shared
functions; `harness.c` owns the storage and the pthreads, starts 1, 2, 4, 8
and 12 threads behind a gate, and reports the best of five samples as keys
per second over all threads; `goref/main.go` is the same workload over
`[]atomic.Uint64` with `Or` and goroutines. Each thread inserts its own
2,000,000 keys; the filter has 12 bits per key at twelve threads, so its
size is the same in every row. Every line carries the number of set bits
afterwards, which must agree between the two backends.

Workloads: `shared_add` (`bloom_add_shared`, new keys), `shared_mixed` (one
insert and three queries per key), `blocked_shared_add`, `mutex_plain_add`
(the plain filter under one mutex), `plain_add_unlocked` (one thread, the
cost of the atomics), `shared_readd` (keys already present),
`shared_readd_checked` (query first, insert if absent), and the
load-and-skip variant the package does not ship (`shared_add_skipping`,
`shared_readd_skipping`), kept here as the measurement behind that choice.

It is separate from `run.py` because that harness times one thread.
Recorded numbers and what they show are in [RESULTS.md](../RESULTS.md).
