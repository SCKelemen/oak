# Testing-library benchmark results

## Baseline, 2026-11-29

Measured on the worktree at `c659df0b` plus the scheduler fast path and
`testing/stress` (tracked changes present). Apple M4 Max (12 performance
and 4 efficiency cores, 64 GB, 128-byte cache line), macOS 26.3.1, Apple
clang 21.0.0; five samples, medians, one thread, cores not pinned. **The
machine was heavily loaded** (load average above 60: six other test
suites were running), so these are floors on a busy machine, not best
cases; the spread between samples is in the raw data:
[testing-2026-11-29-m4max.json](testing-2026-11-29-m4max.json).

| Workload | Unit | `-O2` ns/unit | `-O2` M units/s | `-O1 -g` ns/unit | `-O1 -g` M units/s |
| --- | --- | ---: | ---: | ---: | ---: |
| `draw/test_byte` | draws | 0.66 | 1519.76 | 1.57 | 637.76 |
| `draw/test_u32` | draws | 0.89 | 1126.13 | 2.84 | 352.61 |
| `draw/word` | draws | 1.38 | 723.07 | 1.62 | 617.67 |
| `draw/range` | draws | 1.51 | 662.69 | 1.65 | 606.06 |
| `draw/range_u64` | draws | 3.43 | 291.63 | 4.66 | 214.68 |
| `draw/any_u32` | draws | 2.70 | 369.82 | 7.55 | 132.36 |
| `draw/any_f64` | draws | 2.50 | 400.64 | 5.05 | 198.06 |
| `batch/fill_bytes_256` | bytes | 0.10 | 9523.81 | 0.45 | 2247.19 |
| `single/test_byte_256` | bytes | 0.42 | 2364.07 | 0.47 | 2141.33 |
| `batch/fill_range_64` | draws | 0.71 | 1414.43 | 0.83 | 1210.65 |
| `single/range_64` | draws | 0.73 | 1360.54 | 0.81 | 1234.57 |
| `fill/permutation_64` | elements | 1.92 | 520.56 | 3.88 | 258.06 |
| `fill/ascending_64` | elements | 14.82 | 67.48 | 13.70 | 72.99 |
| `fill/utf8_64` | bytes | 2.12 | 472.37 | 5.67 | 176.40 |
| `property/floor` | cases | 0.88 | 1140.25 | 0.96 | 1039.50 |
| `net/3_nodes` | rounds | 22.15 | 45.14 | 39.10 | 25.57 |
| `net/16_nodes` | rounds | 41.34 | 24.19 | 63.10 | 15.85 |
| `net/128_nodes` | rounds | 278.78 | 3.59 | 329.75 | 3.03 |
| `net/128_nodes_1500_in_flight` | rounds | 1549.26 | 0.65 | 2127.80 | 0.47 |
| `queue/sim_next_64` | events | 175.44 | 5.70 | 225.95 | 4.43 |
| `sched/pick` | picks | 8.77 | 114.03 | 20.90 | 47.84 |
| `sched/pick_pct` | picks | 5.98 | 167.28 | 14.56 | 68.66 |
| `sched/pick_c_ceiling` | picks | 2.87 | 348.31 | 2.71 | 369.55 |
| `sched/schedules_2x6_bound2` | schedules | 70.61 | 14.16 | 65.66 | 15.23 |
| `linearizable/8_ops` | histories | 404.41 | 2.47 | 561.39 | 1.78 |
| `linearizable/32_ops` | histories | 1461.46 | 0.68 | 3703.80 | 0.27 |
| `linearizable/64_ops` | histories | 4363.15 | 0.23 | 7444.85 | 0.13 |

A network round is one send and one step, so messages per second are the
rounds per second and events per second about the same (a round's step is
an event unless the message was lost).

Process-isolated cases, the same day and load:
`go test ./testrunner -run '^$' -bench 'BenchmarkCampaign$' -benchtime 3x`
gave 305 cases a second through resident workers (the figure recorded on a
quiet machine in `docs/spec/110-testing.md` is 1,080).

## Reading the table

- **The library is not the cost of a case.** A property body with two
  draws and a check runs about a billion times a second in process; the
  runner executes a few hundred to a thousand isolated cases a second.
  Generator speed matters inside a case that draws thousands of values,
  not across cases.
- **Ordered draws cost what the primitive ones do.** `word` reads four
  bytes with one bounds decision; at `-O1` it is faster than `test_u32`,
  which makes four `test_byte` calls (1.6 against 2.8 ns).
- **Batch against single.** `fill_bytes` is four times the single-draw
  loop at `-O2` (the copy becomes a block move) and no faster at the
  `-O1` that `oak test` uses (0.45 against 0.47 ns a byte). `fill_range`
  is the loop it replaces at either level. Both are kept as the one-call
  forms, not as optimizations.
- **The network scan is linear.** With a few messages in flight a round
  costs 22 to 41 ns; at 128 nodes the nemesis's partition actions rewrite
  an N by N link table and the amortized round is about 280 ns; with
  1,500 messages in flight each step scans 1,500 timestamps and a round
  costs 1.5 microseconds. An index heap over the same slots would remove
  that last cost and is the first thing to re-base on the intrusive
  package.
- **The scheduler is three times its C ceiling** at `-O2` (8.8 against
  2.9 ns a pick) and eight times at `-O1`: the Oak pick keeps its state
  behind a bounds-checked span and counts the enabled threads when it
  preempts. Twelve-step schedules enumerate at 14 million a second.
- **The checker** clears a 4,096-entry memo table per history (most of
  the 400 ns of an 8-operation check) and then takes one search step per
  operation on a history with no backtracking.

## Outcomes and keys, 2026-11-29

Same machine, load average about 100 (other suites running), `-O2`.

**Per-key checking.** Sixty register operations on six keys: every one of
the fifty-four writes is invoked before any responds, then each key is
read once. Step counts are deterministic; times are the minimum of three
runs. The whole-history check uses the product model (six registers in one
state word) and a budget of two million steps.

| History | Checked | Verdict | Steps | Time |
| --- | --- | --- | ---: | ---: |
| reads see the first write (linearizable) | key by key | linearizable | 12,450 | 0.25 ms |
| the same | whole | undecided at budget | 2,000,000 | 123 ms |
| reads see a value never written | key by key | violation (first key) | 4,609 | 0.15 ms |
| the same | whole | undecided at budget | 2,000,000 | 158 ms |

Nine writes open on one key are about `2^9` placed sets; fifty-four open
across the history are `2^54`. Partitioning is what decides these; the
64-operation capacity of a history was not what stopped them.

**The witness check.** `witness_valid` compared each placed operation with
every earlier one through `h[0].ops[...]`, which the generated C answers by
copying the history record; it was 95% of a 64-operation check. The check
is now one pass (an operation responded before some earlier-placed one was
invoked exactly when it responded before the latest of their invocations).
Processor time of the `linearizable/*` workloads, before and after, same
step counts:

| Workload | Before | After |
| --- | ---: | ---: |
| `linearizable/8_ops` (212,500 checks) | 0.18 s | 0.07 s |
| `linearizable/32_ops` (53,125 checks) | 0.64 s | 0.06 s |
| `linearizable/64_ops` (21,250 checks) | 1.13 s | 0.10 s |
