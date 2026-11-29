# Testing-library benchmarks

This harness times the machinery of the `testing/*` packages
(`docs/spec/110-testing.md`, "The testing packages"): generator draws, the
simulated network, the scheduler, and the linearizability checker. A test
library runs millions of cases, so its own throughput is a cost every test
pays. There is no Go twin — these are not library functions with a
counterpart — so this sits beside `benchmarks/rings/` rather than in
`benchmarks/stdlib/`; the one comparison is a plain C form of the
scheduler's pick loop as its ceiling.

Requirements: Python 3, Go (the version in `go.mod`), a C11 compiler. From
the repository root:

```sh
python3 benchmarks/testing/run.py --output benchmarks/testing/local.json
```

`--samples` sets the timed runs (five; medians are reported), `--inspect
DIR` keeps the generated C.

## What is measured

Each workload is an Oak function in `oak/main.oak` that takes an iteration
count, owns its state, draws from a fixed 64 KiB pseudo-random tape that is
rewound when it runs out, and returns a checksum. `bench.c` is appended to
the C the compiler emits; it defines the reporter hooks `oak test` would
supply, calls each workload once to warm up and once timed, and prints
nanoseconds per unit of work. Everything is single-threaded. The program is
compiled twice: at `-O2`, the convention of this tree's benchmarks, and at
`-O1 -g`, what `oak test` compiles a test package with.

| Workload | Unit | What it exercises |
| --- | --- | --- |
| `draw/*` | one draw | `test_byte`, `test_u32`, and the ordered draws `word`, `range`, `range_u64`, `any_u32`, `any_f64` |
| `batch/*`, `single/*` | one byte or draw | `fill_bytes` and `fill_range` against the same work as single draws in a loop |
| `fill/*` | one element or byte | `permutation`, `ascending` (draws and a sort), `utf8` into 64 slots |
| `property/floor` | one case | a cursor, two range draws and a check, in process: the library's share of a case |
| `net/N_nodes` | one round | a send and a step among N nodes under every fault kind, few messages in flight |
| `net/128_nodes_1500_in_flight` | one round | the same with 1,500 messages in flight: the timestamp scan at its widest |
| `queue/sim_next_64` | one event | the event queue of `import(testing)` with 64 events queued, for scale |
| `sched/pick`, `sched/pick_pct` | one pick | bounded-preemption and PCT picks among four enabled threads |
| `sched/pick_c_ceiling` | one pick | the same bounded-preemption loop written directly in C over the same tape |
| `sched/schedules_2x6_bound2` | one schedule | exhaustive enumeration of two six-step threads with at most two preemptions (62 schedules) |
| `linearizable/N_ops` | one history | the checker on a linearizable counter history of N overlapping operations |
| `keyed/60_ops_*` | one history | sixty register operations on six keys, fifty-four writes open at once, checked key by key (`linearizable_per_key`) and whole against the product model; the checksum is the search steps with the verdict above bit 40 |

Process-isolated case throughput is the runner's and is measured by
`go test ./testrunner -run '^$' -bench Campaign`.

Results are in [RESULTS.md](RESULTS.md); raw data beside it.
