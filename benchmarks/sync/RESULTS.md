# Sync benchmark results

## Baseline, 2026-11-29

Apple M4 Max (12 performance and 4 efficiency cores, 64 GB,
`hw.cachelinesize` 128), macOS 26.3.1, Apple clang 21.0.0 `-O2`, Go 1.27.1.
Two million operations per run split across the threads, five samples;
each cell is the **median, with the minimum in parentheses**, in
nanoseconds per operation (wall time). Cores were not pinned, so which
core class a thread ran on is not known. Raw data:
[sync-2026-11-29-m4max.json](sync-2026-11-29-m4max.json), produced by
`python3 benchmarks/sync/run.py` on the tree of this change.

**Read these numbers as rough.** The machine was not idle: other test
suites were running throughout, with load averages between 130 and 300 on
16 cores. Every run was therefore oversubscribed, the single-thread rows
at `work = 100` (which touch no contended lock at all) vary by a factor of
two between implementations, and the 32-thread column is not more
oversubscribed than the rest in any clean sense. Differences under about
2x are not evidence. The minimums are the steadier statistic. The table
should be re-measured on a quiet machine before anyone plans with it.

### work = 0 (back-to-back locking)

| Benchmark | Implementation | 1 | 2 | 4 | 8 | 12 | 16 | 32 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `think` | `none` | 0.0 (0.0) | 0.0 (0.0) | 0.0 (0.0) | 0.1 (0.0) | 0.1 (0.0) | 0.6 (0.1) | 0.2 (0.1) |
| `mutex` | `oak` | 2.8 (2.2) | 4.6 (2.7) | 8.4 (6.2) | 7.2 (6.5) | 7.5 (4.0) | 7.4 (6.5) | 10.5 (7.9) |
| `mutex` | `os_unfair_lock` | 3.5 (2.5) | 13.5 (7.2) | 16.2 (7.5) | 18.4 (14.0) | 14.7 (11.6) | 16.9 (11.2) | 19.6 (14.7) |
| `mutex` | `futex3_ulock` | 2.7 (2.3) | 12.7 (9.3) | 17.2 (7.4) | 20.0 (18.6) | 18.1 (16.7) | 16.8 (14.0) | 23.4 (16.6) |
| `mutex` | `pthread_mutex` | 6.3 (5.1) | 7.9 (6.9) | 13.4 (8.3) | 14.9 (13.3) | 15.1 (13.2) | 17.3 (10.2) | 20.0 (16.5) |
| `mutex` | `go_sync_mutex` | 3.3 (3.1) | 12.0 (9.1) | 12.2 (3.9) | 51.2 (3.5) | 57.5 (3.7) | 46.6 (40.4) | 46.8 (2.9) |
| `spinlock` | `oak` | 2.8 (1.6) | 17.2 (6.2) | 47.5 (23.3) | 147.9 (105.9) | 92.1 (21.0) | 160.8 (111.0) | 239.8 (194.8) |
| `semaphore` | `oak` | 5.9 (5.1) | 26.5 (5.5) | 41.0 (27.6) | 36.0 (22.4) | 60.5 (25.9) | 45.1 (29.4) | 47.6 (46.0) |
| `semaphore` | `go_chan_semaphore` | 47.0 (25.1) | 82.7 (38.1) | 79.7 (35.2) | 193.0 (41.3) | 172.8 (118.1) | 213.8 (151.5) | 150.7 (140.2) |
| `semaphore` | `go_weighted_semaphore` | 10.9 (10.9) | 49.6 (31.1) | 399.2 (125.4) | 560.3 (433.9) | 543.6 (279.4) | 536.1 (446.0) | 479.7 (134.1) |
| `rw_read` | `oak` | 5.1 (4.9) | 13.4 (11.5) | 22.6 (19.9) | 33.5 (23.4) | 37.8 (18.3) | 59.7 (41.4) | 80.4 (54.3) |
| `rw_read` | `pthread_rwlock` | 8.5 (8.0) | 24.4 (19.3) | 41.4 (35.8) | 79.2 (60.5) | 89.3 (52.7) | 95.6 (61.5) | 152.4 (98.0) |
| `rw_read` | `go_sync_rwmutex` | 4.9 (4.9) | 12.8 (5.4) | 24.9 (13.0) | 28.5 (18.6) | 55.1 (45.6) | 44.5 (36.9) | 61.4 (42.6) |
| `rw_mixed` | `oak` | 4.5 (4.0) | 7.2 (5.3) | 16.8 (12.4) | 17.0 (15.6) | 12.3 (10.5) | 21.6 (17.1) | 24.8 (12.3) |
| `rw_mixed` | `pthread_rwlock` | 8.6 (7.9) | 200.0 (112.4) | 332.6 (262.9) | 766.8 (625.1) | 887.5 (792.4) | 921.6 (796.2) | 1623.0 (1369.5) |
| `rw_mixed` | `go_sync_rwmutex` | 5.0 (4.9) | 8.8 (4.9) | 8.5 (5.8) | 8.8 (4.9) | 9.4 (4.6) | 8.0 (5.1) | 5.7 (4.6) |

### work = 100 (about 200 ns of private work between operations)

| Benchmark | Implementation | 1 | 2 | 4 | 8 | 12 | 16 | 32 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `think` | `none` | 711.8 (386.7) | 207.4 (193.7) | 235.7 (61.5) | 104.0 (41.5) | 55.5 (28.9) | 38.4 (33.0) | 43.8 (19.5) |
| `mutex` | `oak` | 610.3 (301.6) | 672.2 (263.9) | 548.5 (229.1) | 282.8 (233.7) | 292.4 (224.7) | 248.6 (219.2) | 302.7 (231.0) |
| `mutex` | `os_unfair_lock` | 728.2 (298.5) | 691.5 (289.4) | 418.2 (273.9) | 397.9 (283.2) | 357.6 (283.0) | 301.3 (277.0) | 279.4 (237.1) |
| `mutex` | `futex3_ulock` | 508.7 (215.4) | 669.7 (177.1) | 438.7 (251.9) | 343.0 (233.7) | 330.8 (252.4) | 296.7 (275.8) | 306.7 (221.0) |
| `mutex` | `pthread_mutex` | 608.9 (337.5) | 573.3 (211.1) | 590.4 (255.8) | 373.2 (297.7) | 374.8 (304.8) | 326.9 (308.6) | 273.1 (244.4) |
| `mutex` | `go_sync_mutex` | 663.6 (446.6) | 469.3 (219.2) | 264.4 (248.0) | 238.6 (160.2) | 229.9 (160.6) | 226.4 (150.5) | 252.8 (185.3) |
| `spinlock` | `oak` | 460.0 (271.4) | 694.7 (187.6) | 416.7 (319.7) | 494.3 (404.1) | 455.0 (332.7) | 653.5 (463.5) | 640.9 (482.8) |
| `semaphore` | `oak` | 489.9 (250.2) | 933.4 (218.7) | 454.1 (288.2) | 287.0 (199.9) | 256.7 (217.8) | 272.0 (258.1) | 207.3 (196.6) |
| `semaphore` | `go_chan_semaphore` | 533.4 (298.2) | 567.1 (266.2) | 510.9 (431.5) | 468.2 (411.0) | 492.5 (406.4) | 645.5 (457.1) | 541.0 (507.6) |
| `semaphore` | `go_weighted_semaphore` | 679.0 (285.2) | 495.5 (309.6) | 476.0 (407.2) | 942.6 (723.1) | 1066.8 (815.0) | 1085.3 (721.8) | 1195.0 (822.4) |
| `rw_read` | `oak` | 713.1 (248.6) | 738.2 (150.2) | 325.5 (130.7) | 167.3 (118.7) | 215.0 (155.5) | 219.5 (151.6) | 155.0 (109.8) |
| `rw_read` | `pthread_rwlock` | 795.5 (312.8) | 494.2 (229.4) | 304.5 (220.0) | 227.7 (207.6) | 245.9 (191.7) | 242.1 (212.8) | 292.4 (262.2) |
| `rw_read` | `go_sync_rwmutex` | 818.1 (246.4) | 282.1 (235.9) | 241.1 (106.7) | 153.4 (118.8) | 169.6 (141.1) | 196.7 (122.6) | 186.5 (145.5) |
| `rw_mixed` | `oak` | 687.0 (288.0) | 772.5 (267.7) | 486.8 (189.9) | 271.8 (202.6) | 277.6 (184.0) | 209.6 (168.2) | 244.4 (180.4) |
| `rw_mixed` | `pthread_rwlock` | 631.9 (378.9) | 990.9 (286.7) | 1545.7 (880.3) | 1308.0 (1157.2) | 1425.1 (1216.5) | 1423.7 (1114.5) | 2108.2 (1863.9) |
| `rw_mixed` | `go_sync_rwmutex` | 739.3 (232.5) | 369.7 (235.6) | 408.6 (284.6) | 358.3 (296.0) | 393.7 (252.2) | 431.3 (248.7) | 474.2 (236.2) |

### False sharing: 64 against 128 bytes

Two threads, each incrementing its own atomic cell (relaxed fetch-add),
the cells 64 bytes apart and 128 bytes apart in one 256-byte-aligned
block; two measurements of each (one per `work` build):

| Cells | ns per increment, median (min) |
| --- | ---: |
| 64 bytes apart | 1.7 (1.3), 1.4 (1.3) |
| 128 bytes apart | 1.4 (1.3), 1.5 (1.2) |

**This run does not show a difference**: the minimums are equal and the
medians cross. `RwMutex` and `Counter` are nevertheless aligned to 128
bytes, because the kernel reports a 128-byte line on this machine and the
cost is 64 bytes per padded record; the measurement neither supports nor
refutes that choice, and it should be repeated on a quiet machine (with
threads pinned to performance cores, where the line size is the one that
matters).

**Later samples (2026-11-29).** Twelve runs of each row on the same machine
under heavier load, taken while measuring the rings' cursor
(`benchmarks/rings/RESULTS.md`, "SPSC cursor line size"): 64 bytes apart
1.21 minimum, 2.27 median, 7.48 maximum; 128 bytes apart 1.21 minimum, 1.36
median, 1.82 maximum. The minimums are still equal; the median and the
spread are not. Together with the ring measurement this supports the
128-byte choice on this machine.

## Reading the tables

- **Uncontended** (1 thread, `work = 0`): lock and unlock together cost
  about 2.5 ns for the Oak mutex — one `casa` and one `swpal` in the
  generated code, no call — the same as `os_unfair_lock` and the futex
  reference, half of `pthread_mutex_t`, and about Go's `sync.Mutex`. A
  semaphore acquire and release is about 5 ns (plus the driver's two
  bookkeeping increments), a read lock and unlock about 5 ns.
- **Back-to-back contention** (`work = 0`): the Oak mutex stays between 5
  and 10 ns per operation from 2 to 32 threads, ahead of `os_unfair_lock`,
  the futex reference and `pthread_mutex_t` (8 to 23 ns) in every column.
  This is the unfair regime: the thread that unlocks usually relocks, and
  waiters spin briefly and then park out of the way. It is throughput,
  bought with fairness — see the starvation trace in `spec/tla/sync`.
- **With work between operations** (`work = 100`): every lock converges on
  the cost of the work plus moving the lock's line between cores, 220 to
  300 ns at 8 threads and above; no implementation is distinguishable from
  another at this noise level.
- **The spin lock collapses under contention**, as documented: 90 to 240
  ns at 8 to 32 threads back-to-back where the mutex is under 11. It is
  kept for targets with no parking realization and sections of a few
  instructions, not as a faster mutex.
- **Semaphore**: with two permits, 36 to 60 ns per acquire and release
  from 4 to 32 threads back-to-back, against 80 to 210 for a Go channel of
  two and 400 to 560 for the weighted semaphore over `sync.Mutex`.
- **RwMutex**: read-only locking tracks Go's `sync.RWMutex` (both are one
  fetch-add each way on one shared line) and is about twice as fast as
  `pthread_rwlock_t`. With one write in 64, back-to-back, it stays at 7
  to 25 ns where `pthread_rwlock_t` is 200 to 1600; Go's is faster still
  there (6 to 9 ns), since a blocked goroutine parks in user space.
- **Oversubscription** (32 threads on 16 cores, on a machine already
  loaded): the parking primitives do not degrade from the 16-thread
  column; the spin lock does.

## Tuning

The spin budgets were set from the driver, patching one constant in the
generated C and timing the Oak primitive alone (medians of 5 to 7 samples;
same machine, same load, so the same caution applies). `MUTEX_SPINS`, ns
per operation at 2 / 4 / 8 threads:

| `MUTEX_SPINS` | `work = 0` | `work = 20` | `work = 100` |
| ---: | --- | --- | --- |
| 0 | 3.4 / 3.6 / 5.2 | 65 / 77 / 90 | 353 / 292 / 283 |
| 10 | 3.2 / 5.3 / 6.9 | 86 / 91 / 104 | 328 / 254 / 242 |
| 40 | 4.7 / 4.8 / 6.0 | 170 / 108 / 110 | 205 / 218 / 229 |
| 100 | 3.6 / 5.3 / 6.4 | 70 / 110 / 95 | 196 / 198 / 225 |
| 400 | 4.4 / 5.6 / 7.5 | 142 / 120 / 103 | 178 / 229 / 237 |

`SEM_SPINS` (two runs) and `RW_SPINS` on `rw_mixed` (two runs), 2 / 4 / 8
threads:

| Constant | Value | `work = 0` | `work = 100` |
| --- | ---: | --- | --- |
| `SEM_SPINS` | 0 | 40 / 26 / 37; 28 / 50 / 57 | 323 / 301 / 238; 341 / 237 / 273 |
| | 10 | —; 30 / 46 / 95 | —; 368 / 291 / 308 |
| | 40 | 36 / 52 / 126; 59 / 94 / 116 | 207 / 223 / 249; 383 / 245 / 280 |
| | 200 | 35 / 175 / 187; — | 226 / 187 / 252; — |
| `RW_SPINS` | 0 | 9.3 / 9.3 / 10.6; 12.4 / 11.7 / 14.6 | 242 / 209 / 211; 218 / 199 / 227 |
| | 10 | —; 13.8 / 16.1 / 14.6 | —; 281 / 212 / 197 |
| | 40 | 23.4 / 18.2 / 18.5; 15.3 / 15.6 / 21.1 | 387 / 247 / 242; 432 / 375 / 280 |
| | 200 | 24.0 / 20.2 / 23.1; — | 292 / 227 / 258; — |

What was chosen, and why:

- `MUTEX_SPINS` stays at its starting value, 40: against 0 it lowered the
  cost of a contended handoff at `work = 100` by 20 to 40 percent at every
  thread count, monotonically through 10; 100 and 400 bought nothing more.
  (`work = 20` points the other way, inside the noise shown by its own
  single-thread rows.)
- `SEM_SPINS` went from 40 to 0: spinning for a permit was up to twice as
  slow back-to-back and no better with work between operations.
- `RW_SPINS` went from 40 to 0 for the same reason on `rw_mixed`.
- The spin lock's backoff limit (1, 16, 64, 1024 reads) showed no signal
  and stays at 64.
- Not tuned: the spin hint itself (`isb`), spinning after a wake, and
  anything on an idle machine. Oversubscription punishes spinning, so
  these choices lean toward parking; a quiet machine may prefer more.

One correctness change altered the semaphore's wake policy after these
tuning runs (a release now wakes every waiter; see `spec/tla/sync`); the
baseline tables above were measured after it.
