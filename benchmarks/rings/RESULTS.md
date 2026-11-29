# Rings benchmark results

## Baseline, 2026-09-13

Measured Oak revision: `b20a56661ca20a24d5bf221d339846809b2bed64` plus the `SeqCell` layout of this
change (one sequence cell per 64-byte line). Apple M4 Max, macOS 26.3.1,
Apple clang 21.0.0 `-O2`, Go 1.27.1; two million items per transfer,
capacity 1024, five samples, medians, cores not pinned and the machine
running other test suites. Raw data:
[rings-2026-09-13-m4max.json](rings-2026-09-13-m4max.json).

| Ring | Threads | Oak spin ns/item | Oak yield ns/item | producer spins (spin) | Go channel ns/item | Oak spin / Go |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `spsc` | 1 producer, 1 consumer | 8.8 | 9.7 | 5729 | 24.7 | 0.36× |
| `mpsc` | 4 producers, 1 consumer | 126.3 | 136.0 | 0 | 35.8 | 3.53× |
| `mpsc_ticket` | 4 producers, 1 consumer | 72.8 | 75.4 | 0 | 35.8 | 2.03× |
| `mpmc` | 4 producers, 4 consumers | 217.5 | 211.5 | 14036242 | 36.7 | 5.93× |
| `mpmc_ticket` | 4 producers, 4 consumers | 99.7 | 104.2 | 10878719 | 36.7 | 2.72× |
| `intrusive` | 4 producers, 1 consumer | 49.0 | 56.1 | 0 | — | — |

"Spin" is the Oak producer loop retrying a refused push at once; "yield" is
a C loop calling the same push and `sched_yield()` when the ring is full.
The Go reference is a buffered `chan uint32` of the same capacity between
the same threads.

## Reading the table

- **SPSC** costs about 10 ns per item end to end — two release/acquire
  handoffs and the cached opposite index — and beats the Go channel by
  more than two to one, since the channel takes a mutex per operation.
- **The multi-producer rings are contention-bound, not spin-bound.** With
  one producer the same code moves an item through the MPSC ring in about
  22 ns, through the MPMC ring in under 8 ns, and through the intrusive
  queue in about 7 ns (measured with `-DP=1`, not tabulated). At four
  producers every claim is a compare-exchange on one cache line contended
  by four cores, and each failed claim re-reads a slot's sequence cell
  another core is publishing. Yielding on a full ring changes nothing,
  which confirms the cost is the claim, not the wait. The Go channel's
  mutex serializes producers cheaply at this saturation and parks them.
- **Tickets are the cheaper claim.** `mpsc_ticket` and `mpmc_ticket` claim
  by fetch-add — one `ldadd` that always succeeds — and then wait for the
  slot: they move an item in roughly half the time of the compare-exchange
  rings at four producers, with or without yielding while a publish waits
  (the wait is short: the consumer is a few slots behind). The price is the
  ticket's obligation: a claimed position must be published or taken, so
  the application decides how to wait. The intrusive queue's
  exchange is the same idea for a linked queue.
- Padding the sequence cells onto their own lines (the `SeqCell` change)
  took about twenty nanoseconds off the MPSC ring and nothing off the MPMC
  ring: neighboring cells were not the problem.

## SPSC cursor line size, 2026-11-29

Not a rerun of the table above (the machine was under heavy load from other
work, load average 60 to 150, so absolute figures are not comparable): a
placement experiment for one question, whether `SpscCursor`'s two indices,
then 64 bytes apart in an unaligned 128-byte record, share a cache line on
Apple silicon (`hw.cachelinesize` 128) and whether it costs anything.
Apple M4 Max, macOS 26.3, Apple clang 21.0.0 `-O2`; one producer and one
consumer, 4·10⁵ items per transfer through 1024 slots, timed from a start
gate to the consumer's last pop, 600 transfers per row, rows of a run
interleaved. The cursor is placed at a chosen offset of a 256-byte-aligned
block.

| Run | Cursor | Offset | Indices on | min | p10 | p25 | median ns/item |
| --- | --- | ---: | --- | ---: | ---: | ---: | ---: |
| 1 | 64-byte sides | 0 | one 128-byte line | 2.72 | 6.36 | 11.85 | 17.64 |
| 1 | 64-byte sides | 128 | one line | 2.59 | 5.25 | 10.27 | 18.51 |
| 1 | 64-byte sides | 64 | two lines | 2.73 | 4.36 | 7.14 | 11.35 |
| 1 | 64-byte sides | 192 | two lines | 2.73 | 4.66 | 7.24 | 11.89 |
| 2 | 64-byte sides | 0 | one line | 2.74 | 5.67 | 9.96 | 16.31 |
| 2 | 64-byte sides | 64 | two lines | 2.71 | 4.77 | 7.26 | 11.70 |
| 2 | 128-byte sides, `align: 128` | 0 | two lines | 2.73 | 4.23 | 7.04 | 11.24 |
| 2 | 128-byte sides, `align: 128` | 128 | two lines | 2.76 | 4.59 | 7.06 | 11.48 |

Two earlier runs of offsets 0 and 64 gave medians of 14.53 against 9.80
(240 transfers each, load average about 260) and 16.87 against 11.09 (1000
each). The shared-line placement is 1.4 to 1.6 times slower at the median
in all four runs; the minimums are equal. `SpscCursor` is now 256 bytes
aligned to 128 (docs/spec/65-machine-memory.md §1, "Line size").

The same experiment on the MPSC ring with one producer and one consumer
showed nothing: medians of 59.19 (one line), 57.62 (two lines) and 58.62
(128-byte record), minimums 32.0, 33.4 and 34.3. `MpscCursor` is
unchanged. The MPMC and intrusive cursors were not measured.

## What would move the multi-producer numbers further

Claiming a batch of positions per fetch-add (one claim per several items)
and core pinning in the harness; each to be measured here before it is
adopted.
