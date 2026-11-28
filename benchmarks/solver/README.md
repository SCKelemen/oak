# Standalone Oak SAT runtime

Each sample starts five solver processes and reports the mean elapsed time per
process. The timer covers reading the formula, preprocessing, search and writing
the model or LRAT proof to a pipe. Oak reads its word format and CaDiCaL reads
the corresponding DIMACS. Before timing each case, the benchmark checks the SAT
model against the original clauses or passes the UNSAT certificate through the
independent Go LRAT checker. Every timed output must match that checked output.

The table gives medians over twelve rounds on an Apple M5 Max with macOS 26.6.
Each round timed all three solvers, using each of the six orders twice. Oak used
the default hosted C backend at `-O1`. CaDiCaL 3.0.1 used its release build
at `-O3` and emitted text LRAT. Both Oak revisions produced byte-identical
outputs, including search counters and certificates.

| Formula | Outcome | Oak before (ms) | Oak after (ms) | CaDiCaL (ms) | Oak peak RSS before → after (MiB) |
| --- | --- | ---: | ---: | ---: | ---: |
| 1,025-variable implication chain | SAT | 8.16 | 5.63 | 6.36 | 18.09 → 1.98 |
| 96-variable planted 3-SAT, 412 clauses | SAT | 8.01 | 5.63 | 6.29 | 17.20 → 1.91 |
| 7 pigeons, 6 holes | UNSAT | 10.52 | 8.06 | 9.12 | 16.47 → 1.94 |
| 8 pigeons, 7 holes | UNSAT | 41.10 | 38.93 | 30.39 | 16.62 → 2.14 |

Initialization now scales with the variable state and the clauses actually
loaded. Previously it touched pages reserved for future clauses and literals.
The largest pigeonhole case took 11,124 conflicts in both Oak builds. CaDiCaL
finished it about 8.5 ms sooner. These four formulas exercise process startup,
propagation and search on one host. [Raw timings, binary hashes and formula identities](sat-runtime-2026-11-28.json).

Run against the current Oak solver and a CaDiCaL executable on the path:

```sh
go test . -run '^$' -bench '^Benchmark(Oak|CaDiCaL)SAT$' -benchtime=5x -count=12
```

Set `OAK_SAT_BENCH_BINARY` to a previously built Oak solver executable to time
that artifact with the same harness. The raw record compares Oak `c861ccef`
with `5332fa2a`. Peak RSS came from seven separate alternating pairs using
Darwin's `/usr/bin/time -l`.

## Oak native ARM64 SAT runtime

On the same M5 Max, a second run compared the hosted solver with a build that
selected all 53 functions in `prove/solver/sat.oak` for native ARM64 lowering.
Oak emitted 52 of those functions and four additional input, model, and
reporting helpers through its ARM64 backend. The C backend handled
`sat_layout` and the rest of the hosted solver.

| Formula | Hosted Oak median (ms) | Native ARM64 SAT median (ms) |
| --- | ---: | ---: |
| 1,025-variable implication chain | 5.81 | 7.23 |
| 96-variable planted 3-SAT, 412 clauses | 5.98 | 7.54 |
| 7 pigeons, 6 holes | 8.34 | 10.13 |
| 8 pigeons, 7 holes | 38.84 | 46.46 |

Each median covers twelve rounds of five fresh processes. The two builds ran
first in alternating rounds and produced identical model or certificate output
for every formula. The native SAT path took 20–26% longer on these four
end-to-end workloads. [Paired timings, binary hashes and native functions](sat-arm64-runtime-2026-11-28.json).
