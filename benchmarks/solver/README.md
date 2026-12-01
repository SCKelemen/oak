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

## Watched-clause propagation on ARM64 and WASI

The SAT solver now reads the other watched literal from the watch entry and
accumulates visit and hit counts locally. On ARM64, `sat_propagate` shrank
from 317 to 235 instructions and its inner helper call disappeared. All five
models or proofs and their search counters matched byte for byte across the
hosted, native and WASI builds. On the largest case, both the independent Go
checker and the WASI checker accepted 91,239 additions and 80,417 deletions.

The table reports median CPU milliseconds on the M5 Max across twelve rounds.

| Formula | ARM64 before | ARM64 after | Hosted C after | WASI before | WASI after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Implication chain | 2.82 | 2.80 | 2.72 | 4.04 | 0.71 |
| Planted 3-SAT | 2.99 | 3.02 | 2.91 | 2.40 | 1.01 |
| 7 pigeons, 6 holes | 6.24 | 5.82 | 5.76 | 3.61 | 4.97 |
| 8 pigeons, 7 holes | 46.75 | 40.48 | 39.12 | 39.85 | 40.26 |
| 9 pigeons, 8 holes | 968.47 | 807.31 | 779.94 | 763.77 | 798.29 |

The ARM64 columns time fresh solver processes, including startup and writing
stdout. Both revisions use Oak compiler `ff08ec84` with the same native SAT
functions selected. The WASI columns use Node 26.13.0 with default V8 settings.
Each solve starts a fresh Wasm instance inside a running Node process. CPU time
includes V8 worker threads. With eager optimizing compilation before timing,
the largest WASI case measured 732.50 ms before and 731.74 ms after. Other
workloads were active on this host, and wall times varied between rounds.

A separate twelve-round comparison measured 37.57 ms of CPU for optimized
native Oak and 28.23 ms for CaDiCaL 3.0.1 on eight pigeons. On nine pigeons
the respective medians were 792.07 ms and 337.78 ms. Both solvers emitted
independently checked text certificates. [Raw CPU and wall samples, binary hashes and formula identities](sat-propagation-2026-11-28.json).

These commands export the checked inputs and compare two WASI artifacts from the repository root.

```sh
OAK_WASI_SOLVER=build/solver.wasm OAK_SAT_BENCH_FIXTURES=build/solver-fixtures \
  go test . -run '^$' -bench '^BenchmarkWASISAT$' -benchtime=1x
node --no-warnings benchmarks/solver/wasi-pair.mjs before.wasm build/solver.wasm \
  build/solver-fixtures/pigeonhole-9-into-8.frame build/solver-fixtures/pigeonhole-9-into-8.out
```

For the eager comparison, pass `--no-liftoff --no-wasm-lazy-compilation` to Node.

## Circular watch replacement

For inputs containing a clause with at least four distinct literals, each clause resumes its next watch search just past its previous replacement. With only unit, binary and ternary input clauses, every original clause has at most one replacement candidate. The solver uses stable first-fit order for their learned clauses as well. This preserves the checked certificate for `vector_under_literal_bound` within its 644,200-conflict budget.
The cursor reuses the clause remapping word between compactions. Changing
watch order can change the search path. For each build the harness checks its
model against the input clauses or validates its LRAT proof, then requires
every timed result to match that build's checked output. Pass the second
checked output as the final argument to `wasi-pair.mjs` when they differ.

| Nine pigeons, eight holes | Median CPU before | Median CPU after |
| --- | ---: | ---: |
| macOS ARM64, hosted C | 909.6 ms | 801.6 ms |
| Linux ARM64, hosted C | 1046.0 ms | 961.3 ms |
| macOS ARM64, Oak native watch installation and propagation | 951.6 ms | 877.1 ms |
| WASI, Node 26.13 on macOS ARM64 | 1117.9 ms | 1003.2 ms |

Each native median uses eight paired process runs in alternating order. The
WASI median uses twelve paired fresh instances after four warmup rounds.
Smaller cases varied. For eight pigeons, the Oak-native pair measured
45.8 and 48.9 ms. For seven pigeons, the WASI pair measured 5.65 and
7.18 ms. [Timings, formula and checked-output hashes](circular-watch-2026-11-29.json).

## Short clauses in watched-literal propagation

Across five specification proofs on an M5 Max, binary and ternary clauses accounted for 59–90% of visits whose cached blocker was not true. Separate hosted and mixed ARM64 builds specialized binary misses, ternary misses, or both. Every process reproduced its reference stdout and LRAT bytes. Go and Oak independently checked the five certificates.

The production solver keeps the general loop. In a 25-pair confirmation, handling the only ternary replacement directly changed median paired CPU time by −2.05% to +3.74% in hosted builds and −0.69% to +1.70% in mixed builds. The native worker grew from 1,368 to 1,740 bytes. Each timed sample starts a fresh uninstrumented solver process. A separate run collected the visit counts. The record includes the exact source changes, per-proof counts, process samples and hashes. [Short-clause measurements](short-clause-propagation-arm64-2026-11-29.json).

### Traversing watched clauses on ARM64

On the two subtype proofs, 82–83% of blocker hits occurred in runs of at
least two. Giving those runs a dedicated inner loop increased median paired
CPU by 6.69% on subtype completeness and 6.07% on subtype soundness in
the 16-round mixed ARM64 screen. Placing each node's successor beside its
blocker also increased CPU on both proofs in 25 paired rounds. A smaller
change that updated the predecessor directly on a hit looked promising in
the first screen. Across two further batches totaling 80 pairs, it used
1.77% more CPU on completeness and 1.39% more on soundness.

Nonempty lists visited 4.77 nodes on average for subtype completeness and
5.08 for soundness. For both proofs, about 27% of traversals connected
link slots on the same 128-byte cache line. These figures describe slot
addresses. Every timed process reproduced the reference output and LRAT
certificate. [Twelve source variants, paired CPU samples and traversal counts](watch-loop-alternatives-arm64-2026-11-29.json).

Grouping each watch node by its watched literal raised same-cache-line link
traversals from about 27% to 44% on both subtype proofs. On all five proofs
it increased mixed ARM64 process CPU by 2.86–6.78% in a 23-round confirmation.
Keeping both watches of each clause together also increased CPU by 2.84–5.01%.
A separate hosted ARM64 diagnostic replayed 14,129,822 recorded visits.
On the same five proofs, supplying both the successor and blocker saved
4.72–8.44% against a control that streamed the same words and performed the
original arena reads. Recording ran outside the timer and each replay required
its own precomputed trace. [Source patches, paired samples, physical counters and hashes](watch-layout-replay-arm64-2026-11-29.json).

An experiment cached the last watch blocker observed true during each
propagation call. The cached literal matched on 1,121,716 of 14,129,822
visits (7.94%). An instrumented solver checked the live assignment on every
match. Across 32 held-out pairs per proof, caching increased the median
five-request CPU sum by 2.56% on hosted ARM64 and 2.93% with nine native
workers. All 960 timed runs reproduced the reference responses and LRAT
certificates. The experiment was excluded from the solver.
[Candidate patch, counters and paired CPU samples](true-blocker-cache-arm64-2026-11-30.json).

On the two subtype obligations, main-thread sampling placed 41% of completeness
samples and 51% of soundness samples in the native Oak propagation worker.
Across 15 search variants, all 3,144 timed processes reproduced their reference
stdout and LRAT bytes. Skipping redundant minimization scans saved 1.12% median
paired CPU on completeness and 0.00% on soundness in 128 held-out pairs per
proof. Expanding the assignment-code calculation removed a call and eight
register saves and restores from the generated propagation path. In 96 held-out
pairs, completeness used 0.06% more CPU and soundness used 0.08% less. These
measurements support keeping the current search routines.
[ARM64 profile, candidate patches and paired measurements](subtype-search-arm64-2026-11-30.json).

## WASI instruction and memory budgets

The WASI solver job generates five fixed SAT inputs with the Go benchmark.
It checks each model or LRAT certificate against its original formula, then
runs the same module and inputs under Wasmtime 51.0.0. The second engine must
reproduce each checked result within its instruction-fuel budget and 40 MiB
of linear memory. The workloads range from an implication chain to the
nine-pigeon proof. Their budgets allow about 20% more fuel than measured
on the macOS and Linux ARM64 hosts. Fuel measures guest instruction work.
The paired CPU benchmarks above measure elapsed processor time.

A sixth case proves a serialized constant theorem under a 24 MiB limit.
Its worker used 16.75 MiB on ARM64 after source parsing and lowering were
moved into the workers that need them. Clearing the contiguous unique and
operation tables reduced this case from 362,262 to 206,612 Wasmtime 51 fuel
units at the same memory size. CI allows 250,000 units. Each run writes the
fuel and committed guest-memory counts to the workflow artifact.

From the repository root, build the module and export the checked SAT inputs
with the commands above, then run the gate in a Python environment with the
pinned Wasmtime binding.

```sh
python -m pip install wasmtime==51.0.0
python benchmarks/solver/wasmtime_gate.py build/solver.wasm build/solver-fixtures
```

## Root assignments in conflict analysis

Conflict analysis now records whether the initial clause, resolution, or
minimization marked a level-zero assignment. If none did, the backward closure
has no seed and the forward pass has no root hint to emit. The solver proceeds
directly to the first non-root assignment. Lean checks both properties in
`Oak.SolverLaws`. The executable regression exercises an independent root
chain and a chain required by the proof, with both the Oak and Go LRAT checkers.

| Workload on Apple M5 Max | ARM64 lowering | Before (CPU ms) | After (CPU ms) | Median paired CPU change |
| --- | --- | ---: | ---: | ---: |
| 8 pigeons, 7 holes, 4,096 additional fixed variables | Hosted C | 107.06 | 58.33 | −45.7% |
| Same formula | Oak native conflict analysis and propagation | 145.63 | 71.29 | −50.2% |
| 8 pigeons, 7 holes, no additional fixed variables | Oak native conflict analysis and propagation | 45.33 | 43.50 | −0.3% |
| `is_subtype_complete` from `spec/oak/lattice.oak` | Oak native conflict analysis and propagation | 27.99 | 27.24 | −2.7% |
| `is_subtype_sound` from the same file | Oak native conflict analysis and propagation | 36.48 | 36.13 | −2.9% |
| `subtraction_under_bounds` from `spec/oak/extents.oak` | Oak native conflict analysis and propagation | 132.23 | 131.81 | −0.1% |

Before and after columns are separate medians. The last column compares the
two runs within each alternating pair on a shared host. There were 12 pairs
for hosted C and 16 for Oak native. Each prebuilt solver produced identical
output on every timed input. The 4,096-root workload improved in all pairs.
The two subtype obligations improved in 15 and 14 of their 16 pairs.

A separate run used the production clause-engine protocol for the two subtype
obligations. Each prebuilt solver lowered the expression to clauses in Oak,
searched, checked its binary LRAT record in Oak, and wrote the record. Across
32 alternating pairs, `is_subtype_complete` took 40.46 → 38.80 ms median CPU
(3.2% lower within pairs), and `is_subtype_sound` took 44.92 → 43.90 ms (2.1%
lower). For every run, both stdout and the binary certificate matched a result
independently validated against the original clauses. The Oak and Go checkers
agreed on all 6,747 and 7,714 proof additions, respectively.
[Inputs, output hashes and paired timings for all three comparisons](root-hints-arm64-2026-11-29.json).

## Clause-engine runtime on specification obligations

The clause engine now initializes the unique table used to intern gates. At the
normal 2,000,000-node budget this saves writing 64 MiB of diagram-operation
cache per process. Diagram mode still clears both tables on entry. During
conflict analysis the solver keeps the variables it resolved at the current
level and replays their reasons in trail order. Lower-level replay begins at
the earliest decision level touched by minimization.

On an Apple M5 Max, the following runs started a fresh, prebuilt ARM64 process
to lower each theorem's expression to clauses, solve it, check the binary LRAT
record in Oak, and write it. Oak's native backend compiled conflict analysis
and propagation. The hosted C backend compiled clause initialization and the
LRAT checker. Each of the five workloads used less CPU in all 32 alternating
pairs. The independent Go checker accepted each reference record, and every
timed run reproduced its stdout and certificate byte for byte.

| Specification obligation | Before, median CPU ms | After, median CPU ms | Median change within pairs |
| --- | ---: | ---: | ---: |
| Alignment minimality | 11.97 | 7.09 | −38.7% |
| Subtype completeness | 43.29 | 36.70 | −14.2% |
| Subtype soundness | 50.04 | 42.87 | −13.2% |
| Subtraction under bounds | 151.91 | 135.98 | −10.8% |
| Offset under bound | 130.53 | 117.07 | −10.5% |

Peak resident memory for subtype completeness fell from 93.77 to 29.81 MiB
over eight separate pairs. The hosted C build also improved on all five
obligations, with median paired CPU reductions of 10.0–39.9%. Timing just the
LRAT checker in a reused workspace showed 7.5% and 10.2% less CPU on the two
subtype records. Standalone SAT inputs bypass clause initialization and their
changes were smaller. [Paired samples, memory measurements and hashes](clause-engine-arm64-2026-11-29.json).

Run the benchmark from the repository root. Set `OAK_SAT_BENCH_BINARY` to a
prebuilt solver to compare different revisions. The default builds the hosted
solver before timing. The `solver-cpu-ns/op` column measures the child process.

```sh
go test . -run '^$' -bench '^BenchmarkOakClauseEngine$' -benchtime=3x -count=5
```

### Decoding watch words in the native propagation loop

Oak stores the variable or clause index above bit zero. The low bit selects
the literal polarity or watch slot. Reading those bits directly removed four
unsigned divisions from the ARM64 `sat_propagate` body and reduced it from
362 to 350 instructions. The hosted C build emitted identical bytes for this
function before and after the change.

On an Apple M5 Max, the complete native proof requests for subtype completeness,
subtype soundness, subtraction and offset used 3.6–6.2% less CPU in two
independent batches of 20 and 32 pairs. The short alignment proof improved by
0.6% and 1.1%. Hosted changes were within 0.6%. All five proof records and
outputs matched across all four executables. The Lean checks in
`spec/lean/CheckStrengthReduction.lean` establish the quotient and remainder
identities for every unsigned 32-bit word. Verification of the complete native
propagation loop compared its behavior on 92 inputs.
[Paired CPU samples and binary, function and proof hashes](watch-word-decoding-arm64-2026-11-29.json).

To run the same obligations on either revision, use the clause-engine
benchmark above with this native function selection.

```sh
OAK_SOLVER_NATIVE=1 OAK_NATIVE_ONLY=sat_watch,sat_propagate,sat_mark_clause,sat_analyze_from \
  go test . -run '^$' -bench '^BenchmarkOakClauseEngine$' -benchtime=1x -count=20
```

Conflict analysis uses the same unsigned shift to read the variable index
from an encoded literal. This removed ten ARM64 divide instructions from
`sat_mark_clause` and `sat_analyze_from` together. Across 64 native pairs
with the function selection above, median CPU fell 2.78% for subtype soundness,
2.71% for subtraction and 2.26% for offset. Subtype completeness used 1.47%
less CPU overall, with mixed results between batches. The short alignment
proof used 1.06% more CPU. Hosted C emitted identical bytes for both functions.
[Paired CPU samples and artifact hashes](conflict-index-arm64-2026-11-29.json).

### Complete proof runs with literal masks and SAT word decoding

The baseline is `5b0e00f7` and the final revision is `1d5ab0d9`. The
mixed ARM64 build uses the four native
SAT workers above. Each timed process lowered a production obligation,
solved it, checked its LRAT record, and wrote the record to disk.
Every output and every certificate byte matched the baseline. On the
Apple M5 Max, the final column counts faster runs across two independent batches of 48 and 32
alternating pairs per proof. The timing statistic is the median CPU reduction within
each pair.

| Specification proof | Baseline CPU (median ms) | Final CPU (median ms) | Paired CPU reduction | Faster pairs |
| --- | ---: | ---: | ---: | ---: |
| Alignment minimality | 6.07 | 5.93 | 3.8% | 66/80 |
| Subtype completeness | 38.52 | 35.46 | 9.4% | 80/80 |
| Subtype soundness | 46.48 | 42.20 | 8.4% | 79/80 |
| Subtraction under bounds | 154.64 | 142.33 | 8.2% | 78/80 |
| Offset under bound | 136.37 | 122.67 | 8.2% | 79/80 |

The mask fold and propagation changes alone used 6.1–7.7% less CPU on
subtype completeness and 6.4–6.6% less on subtype soundness over two
earlier batches. The final build also decodes literal indices during
conflict analysis and counts learned clauses from the end of the
preprocessed formula. The final hosted C build used 6.4–14.3% less CPU
than the mixed build in 22 direct pairs per proof. Search-heavy pigeonhole
controls used 8.4–9.7% less CPU with the final mixed build. In 200 pairs
per short control, planted 3-SAT used 0.25% less CPU and the unit chain
used 1.25% more. [Paired CPU samples, backend comparisons, SAT controls and executable hashes](clause-proofs-and-watch-decoding-arm64-2026-11-29.json).

### Gate table growth on ARM64

The clause engine starts with at most 8,192 active hash slots and doubles
the table at half occupancy. The node budget still determines the reservation.
On the Apple M5 Max, all five proof records were byte-identical across builds.
The table below gives the median percentage change within 26 alternating CPU
pairs at the same four-function native selection used above.

| Proof | Paired CPU reduction | Faster pairs |
| --- | ---: | ---: |
| Alignment minimality | 16.2% | 26/26 |
| Subtype completeness | 2.8% | 21/26 |
| Subtype soundness | 2.6% | 22/26 |
| Subtraction under bounds | 0.4% | 14/26 |
| Offset under bound | 1.3% | 19/26 |

Over eight separate pairs, median peak RSS fell from 29.75 to 13.80 MiB on
subtype completeness, from 18.48 to 2.50 MiB on alignment and from 24.21
to 8.25 MiB on subtraction. The arithmetic timing differences were small on
this shared host. Lowering generated inputs with 4,000 to 68,000 XOR gates
took 23–30% less CPU, including runs that grew the table several times.
Use the clause benchmark above to repeat the specification workload.
[Raw CPU pairs, peak RSS, inputs and binary hashes](gate-table-arm64-2026-11-29.json).

### Variable-map validation and combined solver measurements

Oak validates large maps of independent variable IDs with a 4 KiB bitmap
for dense ranges and a hash table for wider ranges. The validator alone took
2.2–3.4 microseconds on the five production inputs, down from 344–734
microseconds. Standalone calls on small sparse maps took up to 14 nanoseconds
longer in the recorded run. [Variable-map measurements](variable-map-admission-arm64-2026-11-29.json).

During the first bitmap scan, the validator also tracks whether IDs above
32,767 arrive in strictly increasing or decreasing order. Either condition
establishes uniqueness for those IDs. A change of direction or equality
preserves the full range check. On 65,536 ascending sparse IDs, median
validation time over eleven pairs went from 12.49 to 0.18 ms on macOS ARM64,
15.14 to 0.15 ms on Linux ARM64 and 33.59 to 0.16 ms in Node's Wasm engine.
The low-window bitmap still detects low-ID duplicates across leaves and select
slots. For 8,192 shuffled IDs the fallback used 0.63% more Wasmtime fuel.
The end-to-end benchmark is `BenchmarkOakOrderedVariableMap`.
[Paired samples, frame hashes and Wasmtime fuel](ordered-variable-map-arm64-wasm-2026-12-01.json).

The table compares revision `6d2c86d5` with the growing gate table, variable-map
validator, streaming proof reader and ARM64 inliner changes together. The
native backend compiled the four SAT workers listed above. The times are CPU
for a complete proof request. The last two columns compare each request with
its baseline in each of 66 alternating pairs on the same Apple M5 Max.

| Specification proof | Before, median ms | After, median ms | Paired CPU reduction | Faster pairs |
| --- | ---: | ---: | ---: | ---: |
| Alignment minimality | 6.86 | 5.20 | 23.6% | 66/66 |
| Subtype completeness | 37.61 | 34.85 | 6.8% | 66/66 |
| Subtype soundness | 43.19 | 40.18 | 7.3% | 66/66 |
| Subtraction under bounds | 139.22 | 133.09 | 5.5% | 65/66 |
| Offset under bound | 122.18 | 115.70 | 5.0% | 64/66 |

Subtype completeness peak RSS went from 29.74 to 13.77 MiB. The default
hosted C build was faster than the four-worker native build on each final
workload by median CPU. The short SAT-only controls showed little or
inconsistent change. Each timed proof reproduced the same stdout and
independently checked certificate.
[Two paired batches, backend comparison, SAT controls and memory samples](combined-proof-runtime-arm64-2026-11-29.json).

### Publishing packed constants to CNF term rows

On the M5 Max, writing the packed literal directly into its term row reduced
CNF lowering CPU by 9.0% on subtype completeness and 11.2% on subtype
soundness. Across 82 paired complete proof processes with the publisher
selected for Oak’s ARM64 backend, CPU fell by 1.64% and 0.87% respectively.
The other three specification proofs ranged from 0.05% to 0.94% slower.
The hosted C build and three generated one-bit controls are included in the
[paired timing results](packed-literal-publication-arm64-2026-11-29.json).

### Publishing constant logical shifts to CNF term rows

The subtype completeness and soundness frames contain 3,696 and 1,236
constant left or logical right shifts. On the M5 Max, copying their surviving
literal edges directly between term rows reduced CNF lowering CPU by 8.47%
and 8.17% in a fresh 64-pair confirmation. On the three frames without these
shifts, median paired phase CPU rose by 1.52–1.74% over baseline phases of
65.5–97 microseconds. The complete proof
requests, measured in 36 pairs each with hosted C and eleven Oak ARM64
workers, gave intervals spanning zero for both subtype proofs. All five
frames produced identical binary clauses, stdout and LRAT records.
[Per-frame timings, sample pairs and digests](constant-shift-publication-arm64-2026-11-30.json).

### Skipping matching high lanes in clause-mode equality

On the frozen subtype frames, 78,920 of 83,648 active equality lanes in
completeness and 26,456 of 28,352 in soundness were leading pairs of
identical literal edges. Each such pair contributed true and left the
CNF arena unchanged. Skipping that work reduced lowering CPU by 11.69%
and 9.90% in 60 confirmatory pairs on the M5 Max. The other three frozen
proofs did not enter the equality loop. Two smaller subtype frames generated
from the mask-based DNF coverage implementation reproduced the phase
reductions at 11.00% and 11.26%.

Complete-request measurements included 44 pairs per frozen proof through
hosted C and 56 through the eleven-worker mixed ARM64 backend. Full-process
changes varied with the workload, and the mixed subtype intervals included
zero. Every measurement reproduced its binary clause or full output and
certificate oracle. [Sample pairs, counters and digests](equality-prefix-arm64-2026-11-30.json).

### Combined ARM64 subtype proofs with native heap insertion

An Apple M5 Max ran 80 alternating pairs per proof, comparing revisions
`ea869345` and `1661887a`. Both builds used the Oak ARM64 backend for
`sat_heap_up`, `sat_watch`, `sat_propagate`, `sat_mark_clause` and
`sat_analyze_from`. The later revision also compiled its new literal
publisher, `cnf_store_literal`, through that backend. The remaining solver
functions used the hosted C backend. Each measurement covers a complete
request from reading the input through writing the checked LRAT record.

| Specification obligation | Median paired CPU change | Faster pairs |
| --- | ---: | ---: |
| Subtype completeness | −1.88% | 56/80 |
| Subtype soundness | −1.94% | 62/80 |
| Subtraction under bounds | −0.83% | 49/80 |
| Offset under bound | −0.72% | 47/80 |
| Alignment minimality | +0.70% | 38/80 |

The 48-pair and 32-pair batches began with opposite binary orders. Every
timed process reproduced the reference stdout and certificate byte for byte.
Both the Go and Oak LRAT checkers accepted all five reference records.
[CPU and wall samples, binary hashes and proof identities](packed-terms-and-heap-arm64-2026-11-29.json).

### Native ARM64 certificate writing

The bounded record writer copies each run of learned literals or hints before
publishing its length. On an Apple M5 Max, with the record writer and four SAT
workers compiled by Oak's ARM64 backend, median paired CPU fell 1.01% for
subtype completeness and 0.57% for subtype soundness. The candidate was faster
in 70 and 62 of 110 pairs respectively. Alignment, offset and subtraction used
1.44–1.94% less CPU. Each measurement ran a fresh process on a complete proof
request. All 1,100 outputs and LRAT records matched the baseline oracle.

The native validator checked the new copy loop on 120 inputs and the enclosing
writer on 138. Machine-code equivalence for those loops remains open. Lean also proves equality of the
extracted bulk and scalar writers across the entire arena under the layout
and fuel bounds, including partial writes on overflow. [Configuration, binary hashes and paired CPU samples](native-record-writer-arm64-2026-11-29.json).

With compact root replay enabled as well, subtype completeness used 2.39% less
CPU and soundness used 2.28% less than the pre-writer baseline. They were
faster in 80 and 78 of 110 pairs. Subtraction and offset used 2.06% and 1.64%
less CPU. Alignment changed by 0.16%, with 58 faster pairs.
[Combined samples and executable hashes](native-record-writer-arm64-2026-11-29.json).

### SAT decision heap on ARM64

The Oak solver now moves each parent down one slot while sifting a variable up
the decision heap. It writes the moving variable and its inverse position once.
Passing the three arena offsets directly also removes a 144-byte layout copy
from hosted callers. The native sift shrank from 424 to 236 bytes.

The table gives median paired changes in solver process CPU on an Apple M5 Max.
Each sample ran a complete proof request. The combined change includes compact
root replay, batched certificate writing, and the new sift. The sift columns
compare with the build that already had the first two changes.

| Proof request | Mixed ARM64, combined | Mixed ARM64, sift alone | Hosted, combined | Hosted, sift alone |
| --- | ---: | ---: | ---: | ---: |
| Subtype completeness | −4.07% | −3.79% | −3.25% | −1.53% |
| Subtype soundness | −5.13% | −3.18% | −3.56% | −1.54% |
| Alignment minimality | −2.56% | −2.48% | −2.41% | −2.61% |
| Subtraction under bounds | −6.14% | −4.11% | −1.27% | −1.02% |
| Offset under bound | −5.75% | −3.98% | −2.22% | −1.57% |

Each request ran in 100 matched triples with Oak ARM64 code for the selected
SAT and certificate workers, and 85 with the entire solver compiled through C.
All 2,775 timed processes reproduced the reference output and LRAT certificate
byte for byte. Both the Oak and Go certificate checkers accepted the reference
records. [CPU samples, build configuration and hashes](upward-sift-arm64-2026-11-29.json).

### Activity updates during conflict analysis

The Oak solver passes the arena offsets used for an activity update directly.
On ARM64 this avoids copying the full layout for each marked variable or clause.
The native conflict-analysis function shrank from 3,412 to 3,164 bytes.
Across 84 paired executions per proof, CPU fell by 0.51% for subtype
completeness, 1.30% for subtype soundness, 2.16% for alignment, 1.26% for
subtraction and 2.03% for offset. Hosted changes ranged from a 0.89% reduction
to a 0.20% increase across 72 pairs per proof. Every result and certificate
matched byte for byte. [Paired samples](activity-arguments-arm64-2026-11-29.json).

Lean checks that the old and new activity updates return identical arenas for
every input and fuel in the extracted model, including when an update rescales
all activities and rebuilds the heap. [Executable proof](activity-argument-equivalence.lean).

### Four-child decision heap on ARM64

The solver's downward sift scans up to four consecutive child slots before it
moves the child with the greatest activity rank. The table gives median paired
CPU changes for complete proof requests on an Apple M5 Max. The combined change
includes the narrower activity arguments. The heap-only columns use the binary
heap with those same arguments as their baseline.

| Proof request | Mixed ARM64, combined | Mixed ARM64, heap only | Hosted C, combined | Hosted C, heap only |
| --- | ---: | ---: | ---: | ---: |
| Subtype completeness | −1.51% | −0.96% | −2.25% | −1.07% |
| Subtype soundness | −2.52% | −1.68% | −2.20% | −2.01% |
| Alignment minimality | −0.38% | −0.45% | −1.06% | −0.86% |
| Subtraction under bounds | −4.65% | −3.36% | −5.08% | −4.53% |
| Offset under bound | −4.55% | −2.82% | −4.12% | −3.76% |

Summing one run of each proof per round gave a paired CPU change of −3.93%
for mixed ARM64 and −3.88% for hosted C. Each proof ran in 120
counterbalanced triples per build configuration. On alignment, the combined
change’s 95% intervals include zero in both builds. The mixed executable used
Oak ARM64 code for nine workers, including both heap sifts. The native checker proved the four-child upward and downward sifts
equivalent to their Oak bodies. All 3,600 timed processes reproduced the
reference result and LRAT certificate byte for byte. Both Go and Oak checked
all five certificates. [Paired CPU samples, uncertainty intervals, executable
hashes and fixture hashes](four-child-heap-activity-arm64-2026-11-29.json).

### Downward decision-heap sift on ARM64

The downward sift packs the activity and inverted variable ID into one unsigned
64-bit rank. On equal activity the smaller ID still wins. The sift shifts the
winning child into each vacant slot and writes the saved variable once. Oak's
ARM64 backend proved the resulting 364-byte routine equivalent to the Oak loop,
including every write to the heap arena. The prior routine occupied 672 bytes.

The table gives median paired changes in solver CPU for complete proof requests
on an Apple M5 Max.

| Proof request | Mixed ARM64 | Hosted C |
| --- | ---: | ---: |
| Subtype completeness | −2.26% | −0.93% |
| Subtype soundness | −2.54% | +0.18% |
| Alignment minimality | −2.13% | −1.15% |
| Subtraction under bounds | −6.32% | −1.21% |
| Offset under bound | −4.29% | −0.84% |

Each request ran in 88 native pairs and 82 hosted pairs. Nine SAT and record
workers used Oak's native ARM64 backend in the mixed build. The remaining
functions used hosted C. All 1,700 timed processes matched the reference
result and LRAT certificate byte for byte. Both the Oak and Go checkers
accepted all five certificates. [Samples, build settings and hashes](downward-sift-arm64-2026-11-29.json).

On standalone SAT requests the mixed ARM64 build used 0.64–2.54% less CPU on
the four pigeonhole proofs, 0.45% less on the satisfiable unit chain, and
0.43% more on planted 3-SAT. Hosted C ranged from 0.50% less to 0.68% more
across these controls. Both returned the same checked models and certificates
across 1,520 timed processes. [SAT control samples and fixture hashes](downward-sift-arm64-2026-11-29.json).

A direct comparison against the solver before all four changes (bounded
certificate writes, compact root replay, upward sift, and downward sift) used
the same compiler and identical staged files apart from `sat.oak`. Each proof
ran in 100 paired processes per build configuration.

| Complete proof request | Mixed ARM64, cumulative CPU change | Hosted C, cumulative CPU change |
| --- | ---: | ---: |
| Subtype completeness | −7.00% | −3.35% |
| Subtype soundness | −8.59% | −4.45% |
| Alignment minimality | −4.88% | −1.29% |
| Subtraction under bounds | −12.18% | −3.75% |
| Offset under bound | −10.13% | −2.78% |

All 2,000 processes matched the same checked result and certificate bytes.
[Paired samples for the four changes together](downward-sift-arm64-2026-11-29.json).

## Bounded clause vivification

This experimental pass attempts to drop the last literal of unassigned
input clauses of length 3–32. It assumes the negation of the retained
prefix, propagates, and adds the shorter clause on conflict, with RUP hints
in trail order. The original clause stays available to the solver and
checker. A budget of 16,384 limits the sum of clause visits and trial trail
entries. The benchmark links the pass into a standalone solver and runs
the same executable with the pass off and on. Production uses the existing
preprocessing configuration. [Benchmark pass](vivification.oak) · [2025 vivification study](https://ceur-ws.org/Vol-4008/POS_paper05.pdf)

On an Apple M4 Max with Go 1.27.1, each time is the median of three batches
of three fresh processes. Wall time includes solver startup, solving, output
parsing and independent Go LRAT replay or SAT model checking against the
original clauses. RSS is the process high-water mark in MiB from an
additional run, with replay measured in a fresh Go process including its
runtime. In each cell the first value is the baseline and the second has
vivification enabled.

| Formula | Solve + replay (s) | LRAT bytes | Solver peak (MiB) | Replay peak (MiB) |
| --- | ---: | ---: | ---: | ---: |
| Alignment minimality | 4.041 / 4.047 | 99,152 / 165,993 | 2.02 / 2.03 | 28.78 / 28.77 |
| Subtype completeness | 4.101 / 4.090 | 693,658 / 781,218 | 2.64 / 2.66 | 33.80 / 34.73 |
| Offset under bound | 4.369 / 4.707 | 3,792,965 / 4,162,567 | 2.72 / 2.53 | 54.44 / 49.98 |
| Seven pigeons, six holes | 4.169 / 4.242 | 104,776 / 89,778 | 1.80 / 1.80 | 28.11 / 28.20 |
| Satisfiable unit chain | 4.140 / 4.137 | 0 / 0 | 1.86 / 1.86 | 27.39 / 27.16 |

All three compiler obligations produced larger proofs. The pigeonhole proof
shrank by 14%. Wall times on this shared host varied between batches, and
the trial did not establish an end-to-end speedup.

```sh
go test . -run '^$' -bench '^BenchmarkOakVivification$' -benchtime=3x -count=3
```

## Scalar translation preparation

The scalar checker can build the equivalence obligation directly from the
independently read source terms. The earlier path exported a standalone
source CNF, then used only its term roots to construct the same obligation.
The benchmark compares both paths in one process. Before timing each
theorem it checks for identical DIMACS text and identical constant-fold
results. Type checking, SAT search, and certificate replay are outside the
timed region.

| Theorem | Export first (ms) | Direct (ms) | Export first (bytes/op) | Direct (bytes/op) |
| --- | ---: | ---: | ---: | ---: |
| Wide addition | 3.948 | 0.237 | 571,076 | 254,209 |
| Guarded shift | 0.257 | 0.072 | 102,382 | 49,968 |
| Mixed-width mask roundtrip | 6.829 | 3.518 | 4,093,865 | 1,761,836 |

These are medians of five runs on a shared Apple M4 Max running Go 1.27.1.
Elapsed times varied with load. Direct preparation used 51–57% fewer
allocated bytes across the three fixtures.

```sh
go test ./prove -run '^$' -bench '^BenchmarkScalarTranslationPreparation$' -benchtime=300ms -count=5
```

## Shortening unsuccessful subsumption scans

The preprocessing pass now stops reading a candidate at the first mismatch
where too few literals remain to subsume or strengthen the clause. It still
charges the original candidate width against its work budget. For every
candidate with enough fuel for the full scan, Lean proves that the two scans
choose the same action and strengthening pivot, charge the same work and
produce the same changes to the solver arena.

Each wide workload has 10,000 planted clauses over 768 variables. The solver
runs from a framed request to a complete model, which the benchmark checks
against every input clause. On the Apple M5 Max, the following medians cover
40 paired runs of each workload.

| Clause width | Baseline CPU (ms) | Candidate CPU (ms) | Median paired CPU change |
| --- | ---: | ---: | ---: |
| 8 | 23.37 | 11.81 | −49.63% |
| 16 | 21.85 | 9.40 | −57.90% |
| 32 | 22.84 | 10.28 | −54.01% |

The standard SAT workloads ranged from 0.30% less CPU on planted 3-SAT
to 2.05% more on the unit chain. Across 44 pairs per proof, subtype
completeness used 1.57% less CPU and subtype soundness used 1.84% more.
Every timed process matched its checked model or LRAT output.
[Build settings, corpus hashes, CPU and wall measurements](subsumption-suffix-arm64-2026-11-30.json).

Repeating the comparison on the branch containing the raw-input proof gave
47.4%, 56.1% and 53.9% lower CPU at widths 8, 16 and 32 across eight pairs
per width. A further 40 pairs per subtype proof gave 0.13% more CPU on
completeness and 0.32% less on soundness. Those two compiler obligations
showed no consistent speedup across builds.

The wide benchmark accepts a prebuilt solver.

```sh
OAK_SAT_BENCH_BINARY=/path/to/solver go test . -run '^$' \
  -bench '^BenchmarkOakSAT$/^planted-(8|16|32)sat$' -benchtime=1x
```

## BDD unique-table fingerprints

The Oak BDD interner puts a node's ID and the upper bits of its key hash in
the same table word. On a collision it can reject a different fingerprint
before reading the node's variable and two child edges. A matching fingerprint
still requires checking all three fields. The table occupies the same number
of words and probes the same slots in the same order.

On an Apple M5 Max, 48 balanced pairs of complete source-to-verdict requests
used 6.39% less CPU for subtype completeness and 6.01% less for subtype
soundness. Selecting the interner itself for Oak's AArch64 emitter gave
reductions of 5.71% and 4.21% across another 16 pairs per law. All pairs
produced the exact verdict and certificate step count from the Go-cross-checked
oracle. Three layout and extent laws ranged from 0.16% to 0.99% less CPU.
[Build configurations, paired samples and probe counts](bdd-unique-fingerprint-arm64-2026-11-30.json)

## Signed literal state during propagation

The Oak solver keeps one word per literal for its current assignment status.
A watch can test its blocker or a replacement candidate with a single indexed
read. Enqueue updates both signs and backtracking clears both. The table
occupies existing arena space. Failed-literal probing uses the occurrence
offset workspace after preprocessing has finished with it.

On an Apple M5 Max, median paired process CPU fell 2.53% for subtype
completeness and 2.56% for soundness across 80 pairs per proof. A second
encoding of the same two laws gave reductions of 1.81% and 2.73% across
another 80 pairs each. Each process lowered the input, ran the Oak SAT solver,
checked the certificate and wrote the complete LRAT record. All timed public
outputs and certificate bytes matched their references.

Across 36 pairs per standalone SAT case, the three larger pigeonhole
workloads took 4.59% to 6.08% less CPU. Planted 32-SAT took 3.01% more CPU
and the unit chain took 1.05% more. The measurement file includes all nine
cases, input hashes and native worker selections. [ARM64 measurements](signed-literal-state-arm64-2026-11-30.json)

## Model reconstruction after variable elimination

The solver reserves space for all positive parents before eliminating a
variable. During model reconstruction it starts that variable false, which
already satisfies its negative parents. The stack therefore stores only
positive parents. If they do not fit, the solver keeps the original clauses.

| Complete proof request | Previous stack (words) | New stack (words) | Median paired CPU change |
| --- | ---: | ---: | ---: |
| Alignment minimality | 5,914 | 2,848 | +3.24% |
| Subtype completeness | 20,314 | 9,390 | +0.98% |
| Subtype soundness | 19,902 | 9,208 | −0.81% |
| Subtraction under bounds | 9,659 | 4,668 | +0.09% |
| Offset under bound | 7,939 | 3,830 | +0.15% |

The stack counts measure 32-bit words used within the solver's reserved
arena. CPU measurements cover 32 balanced pairs of complete requests per
proof on an Apple M5 Max. Each timed solver emitted the expected public
result and identical LRAT bytes. Across nine standalone SAT workloads, 16 pairs each,
CPU changes ranged from −4.18% on planted 3-SAT to +4.15% on the unit chain.
With direct constant-shift publication also enabled, 48 further pairs per subtype
proof gave −0.08% on completeness and +0.27% on soundness.

In a separate instrumented baseline build, median SAT search took 22.12 ms
for subtype completeness and 27.57 ms for soundness. Loading and
preprocessing took 1.29 ms and 1.31 ms respectively. [Build settings,
phase measurements and paired samples](elimination-parents-arm64-2026-11-30.json).

## Subtype decisions in the bounded Oak lattice

The executable three-atom lattice stores a DNF as eight clause bits. Three
mask-and-shift steps find all clauses that a right-hand DNF covers. A compiled
Oak program evaluated the decision and first countermodel on every ordered
pair of DNFs. Its 65,536 output bytes matched an independent oracle that
enumerated the eight valuations.

| Workload on Apple M5 Max | Baseline CPU (ms) | Candidate CPU (ms) | Median paired change |
| --- | ---: | ---: | ---: |
| All DNF pairs, Oak native build | 8.71 | 2.63 | −70.39% |
| All DNF pairs, Oak hosted C build | 4.63 | 2.38 | −49.06% |
| Clause engine, subtype completeness | 27.78 | 24.55 | −11.42% |
| Clause engine, subtype soundness | 30.10 | 30.14 | −0.44% |

The table reports 64 balanced pairs per workload, using the solver with the
clause equality optimization. Three earlier batches (32, 64 and 64 pairs)
showed the same pattern.
The native build inlines the new decision into the hosted driver and emits
verified ARM64 for the countermodel. Both proof requests use the same Oak
solver binary on the obligations produced by each lattice implementation.
Oak and Go checked each version's LRAT against its own formula. Starting the self-hosted
prover from Oak source also includes parsing, lowering and the BDD decision.
In two batches of 16 and 24 pairs, its complete source-to-verdict CPU fell
0.98% and 3.39% for completeness and rose 0.63% and 0.68% for soundness.
The production Go type checker uses a separate, unbounded representation.
[Raw timings, source and certificate identities](bounded-lattice-arm64-2026-11-30.json).

Run the exhaustive compiled comparison from the repository root with an
earlier lattice source and the version under test.

```sh
python3 benchmarks/solver/lattice_pairs.py /path/to/baseline-lattice.oak \
  spec/oak/lattice.oak --oak /path/to/oak --native --pairs 64
```

### Exact three-atom DNF product

For each present left clause, the product worker adds its atoms to every right
clause using three conditional shifts and masks. It then unions the resulting
word into the output. The Lean theorem for the extracted loop proves equality
to the exact word obtained by merging every pair of present clauses, including
redundant clauses. A separate nested-loop oracle checked all 65,536 inputs in
both compiled implementations.

On an M5 Max, 24 alternating pairs of 32 complete native sweeps used 89.57%
less process CPU and 88.59% fewer instructions. The compiler expanded the
eight-row loop and the proven ARM64 body grew from 224 to 1,140 bytes.

In 16 paired full source-to-verdict runs, the 33-law lattice suite used 8.43%
less CPU with twelve native solver workers (95% sign interval 5.95–9.87%
less) and 9.35% less CPU through the hosted solver. Go agreed on all 33 rows.
Total clause formula bytes fell from 324,448 to 308,728, and checked binary
LRAT bytes fell from 3,279,780 to 2,549,292. The completeness record grew by
12,700 bytes. Commutativity changed from word normalization to a BDD decision
with a 967-step certificate. With one permitted conflict, the BDD still
decided that law and the optional certificate search gave no verdict.
[Paired measurements and per-law certificate checks](dnf-product-arm64-2026-12-01.json).

### First countermodel selection

The selector returns zero for an empty uncovered mask or a set bit at index
zero. For the other inputs it tests the lower group of indices first. Its
verified ARM64 body shrank from 424 to 208 bytes. On an Apple M5 Max, the
repository benchmark returned the same 65,536 oracle bytes and used 15.08%
less CPU across 64 balanced pairs.

| Workload, 24 independent pairs | Median paired CPU change (95% sign interval) | Median paired instruction change |
| --- | ---: | ---: |
| All DNF pairs | −15.28% (−19.99% to −11.48%) | −18.80% |
| All pairs with the row loop also emitted by Oak | −17.91% (−20.93% to −13.64%) | −17.38% |
| Subtype completeness, source to verdict | +1.98% (−0.11% to +3.18%) | +0.33% |
| All 33 lattice laws, source to verdict | +0.86% (−0.44% to +3.99%) | +0.04% |

All 33 public verdicts agreed with the independent Go solver. Three proof
rows changed their work counts. Each of their serialized formulas and LRAT
records shrank. The subtype completeness record fell from 614,372 to 592,080
bytes while its LRAT step count rose from 12,773 to 12,785. Oak and Go
replayed the records against their respective source formulas.
[Builds, certificates and paired samples](countermodel-selection-arm64-2026-12-01.json).

## BDD scheduling inside subtype proofs

Each transition of the BDD apply, ITE and restriction loops polls the
scheduler. Passing the scheduler's arena offset eliminates a 68-byte
layout copy at the call site on ARM64. The helper still polls for
cancellation once per transition.

| Single-law source-to-verdict workload | Baseline CPU (ms) | Candidate CPU (ms) | Median paired change |
| --- | ---: | ---: | ---: |
| Subtype completeness | 1193.58 | 1168.34 | −3.11% |
| Subtype soundness | 596.55 | 582.11 | −2.26% |

The table covers 48 balanced pairs on an Apple M5 Max. A fresh build
with the specification branch compiler reduced CPU time by 3.16% and
2.14% in 24 additional pairs. The mixed ARM64 solver builds the
scheduling helper with the hosted C backend. The all-hosted solver used
1.99% and 2.89% less CPU in 16 pairs. Selecting
the helper for Oak native code generation as well gave −3.48% and −3.54%
over 24 pairs. Both native helper bodies use the verifier's trusted path
for the cancellation hook. The median CPU changes for three layout and
extent controls ranged from −0.55% to +1.16%.
[Build settings, inputs and paired CPU and wall samples](bdd-state-offset-arm64-2026-11-30.json).

To reproduce the scheduling proof, supply the two versions of
`prove/solver/bdd.oak` and put Lean on the path. The script checks all
three caller substitutions, extracts both Oak step bodies with the same
arbitrary poll result, and checks equality of the returned Boolean and
entire updated arena in Lean.

```sh
offset_dir=$(mktemp -d)
git show ba3fba5f^:prove/solver/bdd.oak > "$offset_dir/before.oak"
git show ba3fba5f:prove/solver/bdd.oak > "$offset_dir/after.oak"
python3 benchmarks/solver/bdd_tick_projection.py "$offset_dir/before.oak" \
  "$offset_dir/after.oak" --oak /path/to/oak
```

## Cancellation bitmap reads

Each active solver poll now reads the host's cancellation flag into a one-byte
local array. On a two-theorem worker stream with the first flag set, forcing
every one-byte heap allocation to fail made the previous worker report both
theorems. The updated worker made both reads and reported only the live second
theorem. The source-compiled test checks all 256 flag bytes for a read error,
EOF, a one-byte read and an unexpected return length. It also checks the
descriptor, offset, poll cadence and latched state.

On ARM64, both serialized subtype workers made 2,219 bitmap reads and removed
2,219 allocations per request. Median CPU changed +0.35% for completeness and
−1.13% for soundness across 16 paired runs. Both diagram workers exhausted
their two-million-node budget. The separate complete source-to-verdict requests
with cancellation disabled changed CPU by +0.17% and −0.86%. A stream of 32,768
settled rows followed by one live row used 4.06% less CPU and retired 5.45%
fewer instructions. After the upstream BDD apply and sum-lowering changes, ten
additional pairs measured −0.43% and −3.92% CPU for the two active subtype
workers and −4.01% for the settled-row stream. The baseline again skipped the read under allocation
failure, and the candidate observed the set flag. [Inputs, fault controls and paired samples](cancellation-byte-arm64-2026-11-30.json).

## BDD scheduling with cancellation disabled

The prover accounts for each BDD transition against its quantum. When external
cancellation is disabled and the flag is clear, the cancellation hook leaves
the counter and the solver state untouched. The scheduler now executes the
quantum check directly on that path. An enabled poll or a previously set
cancellation flag follows the existing order of arena updates and polling.

| Whole request on Apple M5 Max | Subtype completeness CPU | Subtype soundness CPU |
| --- | ---: | ---: |
| Mixed ARM64 solver, 32 pairs | −6.41% | −5.67% |
| All-hosted solver, 24 pairs | −4.68% | −5.71% |

Each timed request starts from Oak source and returns the cross-checked verdict
and certificate statistics. The three layout and extent controls changed by
−0.96% to +0.49% CPU. [Build identities and paired timings](bdd-disabled-cancellation-arm64-2026-11-30.json).

Formal CI extracts the Oak workers and proves equality of the returned Boolean
and entire arena for every schedule, fuel value, and admissible poll result.
It also proves that a disabled hook preserves the tick counter and never calls
the external poll. To check the active path's exact poll and write order
against the previous source, run this with Lean on the path.

```sh
python3 benchmarks/solver/bdd_tick_dispatch.py prove/solver \
  --baseline /path/to/previous/bdd.oak --oak /path/to/oak
```

## Combined subtype proof performance

The BDD scheduling and signed SAT lookup changes together reduced CPU time
for complete source-to-verdict requests by 2.46% on subtype completeness
and 2.89% on soundness. Wall time fell 3.69% and 3.54%. The Apple M5 Max
comparison used 18 randomized blocks per law, with all six execution orders
represented equally. All three solvers used the same compiler, source and
ARM64 worker selection, and returned the expected verdict and certificate
statistics.

Holding the BDD improvement fixed, adding the signed cache changed whole-request
CPU by +0.78% on completeness and −0.68% on soundness. This measurement includes
the BDD work that precedes the SAT solver. [Build identities, three-way comparisons
and paired timings](combined-subtype-arm64-2026-11-30.json).

## BDD apply child results on ARM64

The binary BDD apply worker now carries a completed child's edge in its existing
result register. The parent saves the low result when starting the high child
and passes the returning high edge directly to node construction. The scheduler
already saves the register across a pause.

| Source-to-verdict confirmation | Pairs | Median paired CPU change | Median paired instruction change |
| --- | ---: | ---: | ---: |
| Subtype completeness, direct Oak ARM64 apply | 12 | −6.82% | −5.21% |
| Subtype soundness, direct Oak ARM64 apply | 12 | −9.45% | −5.94% |
| Subtype completeness, hosted apply in the 11-worker solver | 20 | −0.69% | −1.94% |
| Subtype soundness, hosted apply in the 11-worker solver | 20 | −2.54% | −2.35% |

Both direct ARM64 workloads used less CPU in all 12 confirmation pairs. Wall
time on the shared M5 Max rose 3.00% for completeness and fell 18.04% for
soundness. With hosted apply, the corresponding wall changes were +9.94% and
−2.87%. Three shorter layout and extent controls changed CPU use by +0.89%,
−1.65% and +2.44%. Each run matched its Go-corroborated verdict, BDD node
count and LRAT step count. The direct worker retained its existing trusted
native verdict for the cancellation FFI. [Builds, oracles and raw pairs](bdd-apply-return-arm64-2026-11-30.json).

The Lean proof compares the two child-return protocols at every finite
transition boundary, allowing arbitrary effectful lookup and node publication.
It preserves the return value, callback state and live stack depth. The compiled
differential checks the production workers on all 768 binary operations over
two-variable Boolean functions under 13 schedules, including varying fuel and
cancellation. At each boundary it compares the result, poll count, live frame
fields, scheduler words, node tables and cache. [Continuation theorem](../../spec/lean/Oak/BddApplyReturn.lean).

To repeat the comparison, save the baseline worker and run the differential with
the current Oak compiler. On ARM64, add `--native` to select the candidate apply
worker for direct code generation.

```sh
apply_dir=$(mktemp -d)
git show 14719197^:prove/solver/bdd.oak > "$apply_dir/before.oak"
git show 14719197:prove/solver/bdd.oak > "$apply_dir/after.oak"
git show 14719197:prove/solver/cnf.oak > "$apply_dir/cnf.oak"
python3 benchmarks/solver/bdd_apply_return_check.py "$apply_dir/before.oak" \
  "$apply_dir/after.oak" --oak /path/to/oak
```

## Integrated BDD changes on ARM64

The Oak solver carries child results through BDD apply, checks a stored hash
fingerprint before fetching a node, and skips cancellation polling when it is
disabled and clear. Enabled workers read the cancellation bitmap into a local
byte. Each measurement starts a fresh process on the Oak source of one subtype
law and includes certificate checking.

| ARM64 build | Completeness CPU | Soundness CPU | Completeness instructions | Soundness instructions |
| --- | ---: | ---: | ---: | ---: |
| Oak compiled through C | −12.99% | −12.75% | −8.83% | −9.57% |
| 11 Oak-native SAT and certificate workers | −12.96% | −13.34% | −8.74% | −9.32% |
| 13 Oak-native workers, including BDD apply and node interning | −14.18% | −13.83% | −8.28% | −8.54% |

The comparisons use 24 balanced CPU pairs per law and build on an Apple M5 Max.
Retired instructions come from eight additional balanced pairs. The sources
span specification revisions `69d33c94` to `7a42c5a5`. Rebuilding with the
merged compiler reproduced every byte of all six timed executables. Each verdict
and its BDD node and LRAT step counts matched the independent Go cross-check.
A fresh 16-pair mixed-build replay measured 13.66% less CPU for completeness
and 12.42% less for soundness.
The direct ARM64 verifier classified both BDD workers as trusted. Its loop
budget limits the interner proof and its cancellation foreign call limits the
apply proof.

With the updated sources on both sides, selecting the Oak ARM64 backend for
`bdd_apply` and `mk` increased CPU by 20.32% for completeness and 22.67%
for soundness against compiling those two functions through C. The mixed build
used less CPU in all 16 pairs per law. An eight-pair counter run measured
26.22% and 30.64% more retired instructions with the two directly emitted
workers. Both configurations run ARM64 machine code.

In a separate 36-pair mixed-build run, offset and subtraction proofs used
0.61% and 1.65% less CPU. The short alignment proof used 1.55% more CPU
(a median paired increase of 0.095 ms). For 64 separately named copies of that
law in one source file, CPU fell 0.91% across 24 pairs and retired instructions
fell 0.96%, with fewer instructions in every pair. The paired CPU interval
included zero. Go and Oak independently checked all 64 LRAT certificates.
[Build identities, hardware counters and individual runs](bdd-integrated-arm64-2026-11-30.json).

Repeat the paired subtype timings with the two solver executables and an Oak
compiler for the independent cross-check.

```sh
python3 benchmarks/solver/proof_pairs.py /path/to/baseline-solver \
  /path/to/candidate-solver --oak /path/to/oak --pairs 24 --seed 381743
```

The independent Boolean oracle generates 512 formulas on two to seven
variables and evaluates all assignments. It checks every returned refuting
assignment, exhausted rows and suppressed rows at five node budgets, with
and without a cancellation bitmap. To compare built solvers, pass their
hosted-protocol executables to the replay script.

```sh
python3 benchmarks/solver/bdd_boolean_differential.py /path/to/baseline-solver \
  /path/to/candidate-solver
```

## Cost of emitting individual BDD workers on ARM64

On the same Oak source at `2679a3c4`, four solver builds shared eleven native
SAT and certificate workers. The other workers compiled through C. Each row
adds the named BDD functions to Oak's ARM64 emitter. The table gives the
median paired increase against the eleven-worker build on an Apple M5 Max.

| Additional Oak-native functions | Completeness CPU | Soundness CPU | Completeness instructions | Soundness instructions |
| --- | ---: | ---: | ---: | ---: |
| `mk` | +1.73% | +1.16% | +3.31% | +3.25% |
| `bdd_apply` | +18.68% | +24.16% | +22.95% | +27.73% |
| Both | +21.52% | +27.37% | +26.08% | +30.87% |

Each law ran in 16 balanced four-build rounds. Selecting `bdd_apply` alone
increased CPU in all 16 rounds for each law. Every timed public verdict
matched. All four builds also reproduced the exact proof records from the
shell's SAT fallback, and the independent Go checker verified 12,773 LRAT
steps for completeness and 13,713 for soundness against the captured formulas.
[Build selections, checked certificates and individual samples](bdd-worker-placement-arm64-2026-11-30.json).

## Terminal folds and cofactor selection in BDD apply

The original completeness proof reached the BDD apply loop body 22,966,225
times. Of 2,052,768 worker entries, 2,034,244 folded on the root operands.
A fresh, foldable scheduled operation now publishes its initial frame and
charges one ordinary scheduler tick before returning. Inside the iterative
worker, distinct nonterminal node IDs bypass terminal classification, and
each top-variable comparison selects both children of its operand.

| Fixed compiler and ARM64 placement | Completeness CPU | Soundness CPU | Completeness instructions | Soundness instructions |
| --- | ---: | ---: | ---: | ---: |
| Oak compiled through C, 20 pairs | −4.21% | −3.53% | −2.72% | −3.61% |
| Oak compiled through C with the updated shell, 20 pairs | −2.58% | −3.59% | −2.95% | −3.63% |
| 13 Oak-native workers including apply and interning, 16 pairs | −3.19% | −4.08% | −6.35% | −7.90% |

Each pair varies only the Oak solver source. All three comparisons use compiler
`2679a3c4`. The updated-shell pair stages the remaining solver files from
`66e271eb`. The 13-worker build retired fewer instructions in all
16 pairs per law and used less CPU time in 15 of those pairs for each law. The
Go checker accepted both exact certificates and rejected their truncated forms.
[Source and binary identities, raw measurements and paired intervals](bdd-phase-zero-arm64-2026-11-30.json).

Changing the solver and the compiler together reduced CPU by 5.69% for
completeness and 7.45% for soundness in a separate 16-pair run on the original
13-worker package. The linked ARM64 body of `bdd_apply` shrank from 524 to 479
instructions and its stack frame from 560 to 352 bytes. Eight builds spanning
the source, compiler, shell and worker placements reproduced the same public
verdicts, checked proof bytes, and truth-table results at five node budgets
with cancellation enabled and disabled.

The cofactor projection checks the folded value, child edges, the order of
arena reads, and the first out-of-bounds index. Run it from the repository root
with the project's Lean toolchain on PATH.

```sh
python3 benchmarks/solver/bdd_apply_cofactors.py prove/solver/bdd.oak --oak /path/to/oak
```

The scheduled-operation proof compares the complete extracted `scheduled_binary`
and `bdd_apply` functions. It assumes four initial frame words before the
sixteen scheduler words, with the scheduler area in bounds and no index
wraparound. It preserves the result, arena, cancellation latch, polling
cadence and read count for every runtime fuel value. With the batched inner
loop, a completed terminal iteration and its empty-stack exit require three
units of Lean extraction recursion capacity.
A pending frame or nonterminal request has fallback equivalence at every
extraction fuel. The compiled checks run all 768 operator/operand pairs on
two-variable Boolean functions under seven schedules, including a real
cancellation bitmap on file descriptor 3.

```sh
python3 benchmarks/solver/bdd_scheduled_binary_check.py prove/solver --oak /path/to/oak --native
```

### Batching binary BDD transitions

After the first successful scheduler tick, `bdd_apply` can process frames up to
the remaining fuel or the next bitmap read. A short operation charges only
the transitions it used. Lean checks the production tick, window and final
charge with the three scheduler cells projected onto independent words. The
first tick must clear the latch. Every prefix inside the window preserves
the scalar pause flag, latch, poll count, cadence and remaining fuel, for
arbitrary incoming counters and an arbitrary bitmap signal at each step.
Applying the result to the arena assumes the live frames, nodes and caches
are within their assigned areas. The finite executable comparison checks all
arena words at every pause.

Run the scheduler proof and compiled comparison with the project's Lean
toolchain on PATH. The optional baseline points at the previous scalar
`bdd.oak` and checks that every frame transition is identical. The ARM64
run uses Oak's emitter for `bdd_apply` and `mk`.

```sh
python3 benchmarks/solver/bdd_apply_batch_check.py prove/solver --oak /path/to/oak --native
```

On an Apple M5 Max, balanced pairs of complete source-to-verdict requests
gave these median changes for batching alone. Each comparison kept the
compiler and the native worker selection fixed.

| ARM64 configuration | Pairs per law | Completeness CPU | Soundness CPU | Completeness instructions | Soundness instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| C-backed Oak solver | 20 | −4.66% | −5.90% | −5.13% | −6.16% |
| Oak-native `bdd_apply` and `mk` | 16 | −1.09% | −1.40% | −4.66% | −5.40% |
| Those two plus ten Oak-native SAT and certificate workers | 24 | −1.94% | −1.36% | −4.62% | −5.45% |

With twelve native workers, median CPU changed by −0.46% for alignment,
−0.14% for offset and +0.92% for subtraction. The emitted `bdd_apply`
grew from 479 to 590 instructions and its frame from 352 to 384 bytes.
The compiler still classifies the complete `bdd_apply` and `mk` machine
bodies as trusted. Both captured clause formulas and both certificate
streams matched the baseline byte for byte. Go replay checked 12,773 and
13,713 LRAT steps and rejected each truncated certificate.
[Binary identities, paired samples and certificate replay](bdd-apply-batches-arm64-2026-11-30.json).

## Integrated ARM64 solver after the stream changes

On solver revision `060b2745`, the stream decoder had removed `lrat_words_at`.
The original list of eleven workers now emits ten. Selecting both `bdd_apply`
and `mk` emits twelve. Each comparison here holds that placement fixed and
changes both the solver's BDD source and the compiler's aggregate handling.

| Full source-to-verdict measurement | Subtype completeness | Subtype soundness |
| --- | ---: | ---: |
| 10 Oak-native workers, median paired CPU | −3.74% | −4.33% |
| 12 Oak-native workers, median paired CPU | −6.64% | −8.62% |
| 12 Oak-native workers, median paired elapsed | −7.23% | −11.76% |
| 12 Oak-native workers, median paired retired instructions | −7.86% | −9.63% |

The experiment ran five laws across 24 four-build rounds on an Apple M5 Max.
Every execution order appeared once per law. All 480 source-to-verdict runs
matched their reference. An untimed hosted solver captured each version’s
five exact formulas and proof records. Go independently replayed all ten
records, and each pair was byte-identical. The alignment, offset, and subtraction controls
used 0.42–1.55% less CPU on the ten-worker build and 0.91–1.63% less on the
twelve-worker build. The short alignment control took 5.83% more elapsed
time on the ten-worker build on this shared machine.

With both changes present, the twelve-worker build still used 18.86% more
CPU for completeness and 22.54% more for soundness than the ten-worker
build. The corresponding gaps before these changes were 23.25% and 28.19%.
[Compiler and solver identities, worker placement, confidence intervals and all samples](bdd-native-integration-arm64-2026-11-30.json).

A second comparison uses the exact solver trees from the `38cfc732` merge and
its first parent `9b1187e9`, with the merged compiler on both sides. This
isolates the solver source change after the constant-lowering and Lean-projection
changes landed. Across 16 balanced pairs per law, CPU fell 3.31% and 4.66%
for completeness and soundness with the C-backed build. With twelve native
workers CPU fell 5.41% and 5.68%, and retired instructions fell 6.44% and
7.87%. All four binaries matched both public verdicts, produced the expected
proof records on the serialized requests, and passed the ten Boolean
truth-table settings. Constants, lattice laws and the Lean projection file
also matched on the merged twelve-worker binary. The same
[measurement file](bdd-native-integration-arm64-2026-11-30.json) includes
the source manifests, compiler digest, actual placements and sample pairs.


## Scalar witness graph on ARM64

The concrete witness pass evaluates as many as 580 assignments before the
BDD and certificate stages. Sharing repeated scalar rows for later inputs
reduced the completeness witness graph from 32,875 to 6,939 terms and the
soundness graph from 11,267 to 2,561. Six paired hosted process-clock runs
put median witness time at 81.0 → 22.4 ms and 26.3 → 7.8 ms respectively.

| Full source request, median paired change | Completeness | Soundness |
| --- | ---: | ---: |
| Hosted CPU | −5.671% | −2.981% |
| Hosted retired instructions | −17.538% | −11.221% |
| Twelve native workers, CPU | −4.929% | −2.94% |
| Twelve native workers, retired instructions | −14.561% | −9.239% |

The original graph handles the first assignment. Across 48 hosted pairs,
first-assignment refutation and trap CPU rose 1.55% and 1.93%, with retired
instructions within 0.02% of the baseline. A 3,076-term source with every
row distinct cost 1.18% more CPU and 0.62% more instructions. A later
refutation saved 1.63% CPU. Each public row, trap and witness matched. The
Go checker replayed the unchanged 12,773- and 13,713-step LRAT records
against the exact original ordered formulas. The measurement record contains
the 12 hosted and 16 mixed ARM64 proof pairs, all 48 stress pairs per case,
build commands, source and binary hashes, phase samples and oracle details.
[ARM64 witness graph measurements](scalar-witness-graph-arm64-2026-11-30.json).

## Integrated ARM64 solver and BDD cache runtime

On an Apple M5 Max, the complete subtype proofs used less CPU in all 24
pairs after three changes. The ARM64 backend reuses incoming argument
registers after moving their values to local storage. The Oak solver passes
the cache row to its writer and batches eligible conditional and pointwise
BDD operations. Both builds placed the same twelve workers on Oak's native
backend. Each timed process read Oak source and finished checking its proof.

| Oak proof | Median CPU before | Median CPU after | Median paired CPU change | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Subtype completeness | 1,099.3 ms | 990.6 ms | −9.80% | −10.97% |
| Subtype soundness | 573.1 ms | 511.2 ms | −10.48% | −11.61% |
| Alignment | 8.6 ms | 8.5 ms | −0.04% | −0.81% |
| Offset | 153.1 ms | 146.6 ms | −4.40% | −3.31% |
| Subtraction | 296.3 ms | 287.6 ms | −4.06% | −2.78% |

The 95% sign intervals for paired CPU change were −10.46% to −8.35% for
completeness and −11.97% to −8.54% for soundness. The alignment interval
included zero. In a separate 16-pair comparison using the optimized solver,
switching only `bdd_apply` and `mk` from C-backed to native increased CPU
by 17.73% and 20.72% on the two subtype proofs.

Both subtype proofs reproduced their clause formulas and exact LRAT records.
The twelve-worker solver matched the public Go-cross-checked shell's exit
status, output and Lean projection on all 22 specification files. The full
native BDD workers retain their trusted machine-verifier verdicts.
After the outer cancellation changes landed, 16 further pairs measured just
the ITE and pointwise changes on the merged allocator and cache writer.
They reduced retired instructions by 6.10% and 6.28%. Median paired CPU
fell by 2.71% and 2.34% respectively. The soundness CPU interval included
zero. Both executables passed the updated cancellation and proof controls.
[Build identities, raw measurements, and certificate checks](integrated-bdd-runtime-arm64-2026-12-01.json).

## ARM64 binary BDD cache publication

The binary cache writer takes a word offset into the arena. Oak can then inline
the three stores into `bdd_apply`, removing a call and a 68-byte solver layout
copy from every completed cache miss. The native worker's stack frame shrank
from 384 to 304 bytes. Lean checks the slot and key from the production apply
and restrict calls against the cache read-after-write theorem.

| Full Oak proof | Median paired CPU change | 95% sign interval | Retired instructions |
| --- | ---: | ---: | ---: |
| Subtype completeness | −3.79% | −5.40% to −2.47% | −2.63% |
| Subtype soundness | −5.53% | −6.80% to −3.13% | −2.86% |

Each row covers 24 pairs on an Apple M5 Max with twelve native workers.
Both proofs reproduced their clause and LRAT bytes. On the hosted C build,
the CPU intervals included zero and instruction counts moved by less than
0.02% in 20 pairs.

Sixteen separate four-way rounds measured worker placement before the change.
Holding the ten native SAT and certificate workers fixed, moving only
`bdd_apply` to native code cost 21.80% CPU for completeness and 23.45% for
soundness. Moving only `mk` cost 5.43% and 2.12%. Moving both cost 26.00%
and 29.97%. Each contrast uses the same ten-worker baseline.
[Raw samples, build identities, and certificate checks](bdd-cache-slot-arm64-2026-12-01.json).

## Last use of ARM64 scalar parameters in BDD apply

Oak's native AArch64 emitter can reuse a scalar parameter's callee-saved
register after the last enclosing statement that mentions it. An input
read inside a loop keeps its register through the entire loop. On the
`0dd8313e` solver, BDD apply drops from 548 to 535 instructions, from 56
to 42 stack accesses and from a 272-byte to a 240-byte frame.

Across 72 paired complete proof requests per law with twelve native
workers, the median CPU change was -1.14% for subtype completeness
and -0.79% for soundness. Retired instructions fell
0.89% and 1.02%, respectively. The 95% sign intervals
for CPU were -2.03% to +0.26% and -2.50% to +0.93%.
The exact printed verdicts, BDD node counts and binary LRAT records matched.
[Worker placement, sample distributions and raw measurements](scalar-parameter-lifetimes-arm64-2026-12-01.json).

## Reusing ARM64 argument registers in BDD apply

Oak's native AArch64 emitter can assign scalar locals to x2–x7 after the
prologue has read its incoming arguments. On the `ed2f4ecb` solver, BDD
apply falls from 575 to 541 instructions and from 108 to 71 stack accesses
in its machine body. Its frame shrinks from 384 to 352 bytes.

Across 56 paired complete proof requests per law on an Apple M5 Max, the
twelve-worker build used 4.67% less CPU for subtype completeness and
6.18% less for soundness. Retired instructions fell 3.12% and
3.45%, respectively. Every request reproduced the Go-cross-checked
public row, including its BDD node count and Oak-checked LRAT certificate
length. Both production BDD workers retained their trusted machine verdicts.
[Worker placements, controls and raw samples](argument-register-homes-arm64-2026-12-01.json).

### BDD ITE transitions and pointwise bit-vector operations

Across 20 paired complete source requests on Apple M5 Max, the hosted solver
used 3.65% less CPU for subtype completeness and 2.86% less for soundness.
With twelve selected ARM64-native workers the reductions were 1.96% and
1.11%. Retired instructions fell 5.80% and 5.90% in that placement. The
three smaller alignment, offset and subtraction controls changed CPU by
−0.66% to +1.55% across both placements. Both subtype results reproduced
their byte-identical LRAT records and passed independent Go replay.
[Inputs, compiler and executable hashes, treatment order and raw pairs](bdd-ite-vectors-arm64-2026-12-01.json).

The ITE worker carries each child result to its parent and charges transitions
up to the next quantum or bitmap read. The pointwise bit-vector worker batches
fresh terminal lanes and still appends every result to the transcript. Lean
checks the actual terminal scan, the exact transcript writes and the final
frame, cursor and charge for admitted widths. The executable controls compare
all 4,096 two-variable ITE truth-table triples at each pause under 27
schedules and exercise 2,207 pointwise cases, including all arena words and
real bitmap reads. Run `python3 benchmarks/solver/bdd_vector_check.py prove/solver`
with `oak` and the repository's Lean toolchain on `PATH`.

## Witness checking, BDD batching and ARM64 span stores

The baseline and candidate both execute twelve Oak-native solver workers on
an Apple M5 Max. The candidate deduplicates scalar witness terms after checking
the first assignment, batches BDD stack transitions between scheduling boundaries,
and lets checked span stores use an existing source register. Each timing covers
one full Oak source-to-verdict request, including witness checking and certificate
generation. The compiler runs before timing.

| Full Oak request | Median paired CPU | Median paired elapsed | Retired instructions |
| --- | ---: | ---: | ---: |
| Subtype completeness | −5.94% | −7.96% | −20.03% |
| Subtype soundness | −4.38% | −4.88% | −15.54% |
| Alignment | +2.22% | +1.37% | −0.57% |
| Offset | −0.16% | −0.77% | −2.42% |
| Subtraction | −0.89% | −1.73% | −1.59% |

Each subtype proof used less CPU in all 20 pairs. The 95% sign intervals
for the median CPU change were −7.86% to −4.98% for completeness and
−5.41% to −3.18% for soundness. The three smaller workloads' CPU intervals
included zero. Both subtype proofs produced byte-identical clause formulas
and LRAT records. The candidate matched the public Go-cross-checked shell's
output, exit status, and Lean projection bytes on all 22 specification files.

A separate 16-pair comparison kept all source and the ten SAT and certificate
workers fixed and changed how the two BDD functions were compiled. Using
Oak-native `bdd_apply` and `mk` increased CPU by 25.77% for completeness
and 31.09% for soundness. The native `bdd_apply` occupied 575 instructions
and a 384-byte frame. The C-backed function occupied 454 instructions and
a 192-byte frame. The machine verifier still marks both full native BDD
workers as trusted.

After the division-lowering changes at `8ed9c788`, twelve further pairs
against the original baseline used 3.59% and 3.88% less CPU for completeness
and soundness, respectively. Both subtype node counts, exact proof records
and machine-verifier verdicts matched the initial integrated build.
[Solver binaries, worker selection, paired samples and correctness checks](witness-bdd-span-stores-arm64-2026-12-01.json).

Two standalone programs also exercised the emitter. In 128 paired runs, the
indexed-store workload used 3.16% less median CPU (95% sign interval 2.01–5.70%
less). Each process checked 4,096 words and both canaries after 6,291,456
stores. Instruction count was essentially flat. The standard-library slice-fill
program had identical native objects and both entry paths matched the independent
C and Go checksum. The final compiler produced the same linked code for both
programs as the compiler used for the timings.
[Standalone program samples and code identities](../native/results/span-store-runtime-arm64-2026-11-30.json).

## Packed syntax parameter tables

Looking up a type or node in the Oak proof frontend used to sum every function's
arity to locate the next table. Both source serializers store each function's
starting parameter index. The last row's start plus its arity gives the same
size in constant time, including when its arity is zero. The checked extraction
proves equality with the sum for every packed directory. The Go and Oak
serializers' actual output is checked against the packing premise on the
specification corpus.

On the M5 Max, the two full subtype requests previously visited 37,198,480 and
12,033,273 function rows. Median hosted lowering CPU, with its nested witness
phase subtracted within each measurement, fell from 16.38 to 5.49 ms for
completeness and from 6.22 to 1.90 ms for soundness. Across 20 alternating
full-process pairs with twelve native workers, median CPU fell 2.84% and 0.22%.
The soundness CPU interval included zero. Retired instructions fell 4.29% and
2.44%. The complete bit problems, clause formulas and independently replayed
LRAT records matched byte for byte.

In 16 hosted pairs the specification's pattern laws used 6.09% less median
CPU. Generated theorems with 64, 128 and 255 reachable helpers used 15.23%,
38.34% and 69.32% less. The 256-helper input retained the existing decline at
the directory capacity. The reader runs through the C backend on both measured
ARM64 placements. [Raw pairs, input hashes and certificate checks](syntax-parameter-directory-arm64-2026-12-01.json).

## Parameter-table lookup and register reuse on ARM64

The Oak solver's constant-time parameter-table lookup and the native scalar
register allocator were measured together on an Apple M5 Max. Both builds
used the same twelve Oak-native solver workers. Each fresh process read
Oak source and checked its certificates. The 22 specification files produced
the same verdicts, witnesses where requested, and Lean projections.

| Full request | Paired median CPU change | Paired median retired instructions |
| --- | ---: | ---: |
| All 33 type-lattice laws | −2.12% | −4.69% |
| Subtype completeness | −2.13% | −5.18% |
| Subtype soundness | −2.59% | −3.52% |
| All 15 pattern laws | −8.34% | −7.44% |
| All effect laws | −2.77% | −3.39% |

Each row uses 32 balanced pairs. A second set of 32 pairs for the two
subtype requests gave CPU changes of −2.26% and −2.77%. The alignment,
offset and subtraction controls had CPU intervals that included zero.
A fresh build of the merged sources matched every file-backed Mach-O
section of the timed executable. Both subtype proofs retained their exact
formulas and independently replayed LRAT records.

With the same optimized source and ten other workers fixed on Oak's native
backend, selecting native `bdd_apply` alone cost 11.87% and 14.58% CPU on
completeness and soundness. Selecting native `mk` alone cost 2.70% and 2.85%.
These are within-round contrasts against the C-backed BDD workers over 16
position-balanced rounds. General Oak program controls included sorting,
hashing, binary search, parsing, and UTF-8 processing. Their CPU intervals
included zero. [Raw pairs, binary identities and certificate checks](parameter-directory-and-register-reuse-arm64-2026-12-01.json).

## Executing the bounded type model on whole formulas

The benchmark constructs pairs of four-node types over three atoms. Each
native Oak process reads the formulas, normalizes them, decides subtyping,
and returns the first countermodel for each rejection. Its output must match
all eight valuations evaluated independently for each pair.

On an Apple M5 Max, the two bounded-model changes together used **50.42% less
CPU** and retired **58.62% fewer instructions** in 32 position-balanced
rounds of 131,072 pairs. The 95% sign interval for median CPU change was
−51.26% to −49.83%. Changing the clause product alone saved 49.94% CPU.
The countermodel change alone had a CPU interval of −0.79% to +1.15% on
this mix of accepted and rejected types. A second seed with 131,072 pairs
and 20 balanced runs saved 50.46% CPU on the native build.

In a separate 24-pair source-to-proof measurement, the optimized type model,
Oak solver lowerer and ARM64 register allocator together saved 9.18% CPU
and 23.43% retired instructions on the 33-law lattice file. Standalone
completeness and soundness requests saved 6.22% and 5.73% CPU. Every row
agreed with Go. The 21 final LRAT records replayed against their exact clause
formulas in Go, reproduced byte for byte on ARM64, and passed the Oak checker.
Three deliberately false claims produced counterexamples. The public
Lean projections matched across exporters. Elaborating that standalone file
reported 20 failed theorem scripts, including loop claims at insufficient
fuel. Separate kernel proofs cover the same 33 extracted law bodies. Thirteen
scalar laws hold at any fuel, sixteen scalar laws and all three four-node
formula laws hold at fuel 9 or greater, and fuel 17 suffices for the nested
containment law. [Extracted definitions](../../spec/lean/Oak/BoundedLawsExtracted.lean),
[scalar proofs](../../spec/lean/Oak/BoundedScalarLaws.lean),
[formula proofs](../../spec/lean/Oak/BoundedFormulaLaws.lean),
[scalar controls](../../spec/lean/CheckBoundedScalarLaws.lean),
[formula controls](../../spec/lean/CheckBoundedFormulaLaws.lean).

The public CLI was timed separately with warm compiler caches. Each elapsed
time includes starting the command, reading the full source, checking all 33
laws, and reporting the verdicts. In 20 order-balanced pairs, the default
`oak prove lattice.oak` went from 5.44 to 2.71 seconds (−50.89% paired).
With `--solver self`, the medians were 5.58 and 2.82 seconds (−49.63%).
With `--solver self --cross none` they were 1.13 and 1.03 seconds (−9.42%).
Holding the final compiler fixed and changing only the Oak input model
reduced elapsed time 57.18% with the Go solver and 7.30% with the
self-hosted solver and cross-check disabled, across 16 further pairs.

To repeat the formula-program comparison, supply the two full versions of
`spec/oak/lattice.oak` and an ARM64 Oak compiler.

```sh
python3 benchmarks/solver/lattice_formula_pairs.py before/lattice.oak after/lattice.oak --native --oak ./oak
```

[Measurements, source and binary identities, and per-law records](bounded-formula-runtime-arm64-2026-12-01.json).

### ARM64 instructions and high-child stores in binary BDD apply

Oak’s ARM64 backend selects register min/max with a conditional select, scales
power-of-two indices in ADD/SUB operands, and tests unsigned order against zero
with CBZ/CBNZ. The Oak solver checks one span for the parent updates and the
high child’s four header words. The linked native `bdd_apply` went from 535 to
489 instructions.

On an Apple M5 Max, 20 four-way balanced rounds gave the following median
within-round changes with both BDD workers and ten SAT/LRAT workers emitted
directly for ARM64. Each sample runs a fresh solver on the Oak source. Both
builds include the same contextual operand-typing revision. Compilation and
the independent Go cross-check are outside the timed interval.

| Source proof | CPU change | 95% sign interval for median CPU change | Retired instructions |
| --- | ---: | ---: | ---: |
| Subtype completeness | −3.15% | −5.59% to −2.29% | −5.23% |
| Subtype soundness | −4.42% | −7.37% to −2.19% | −5.80% |
| All 33 bounded-lattice laws | −3.47% | −6.02% to −2.27% | −4.71% |

With the compiler fixed and the BDD workers compiled through C, the high-child
source change alone gave CPU changes of −2.53%, −1.78% and −2.06% on
the same three requests in 16 further pairs. Its extra CPU benefit with native
BDD emission was inconclusive. An earlier 16-round cohort saw native soundness
use 1.44% more CPU with that source change. The two-helper experiment that
also rewrote the low-child path slowed native completeness by 3.59%.

With the final changes and ten other workers fixed, selecting direct ARM64
emission for `bdd_apply` alone used 13.16% more CPU on completeness and 12.45% more on
soundness. This 12-round placement experiment used the pre-contextual-typing
syntax worker. Both configurations execute compiled Oak programs on ARM64.

Lean checked the encoded min/max, scaled address and unsigned branch instructions.
It also checked the extracted high-child writes against scalar updates for
every admitted arena and active depth with room for a child. The whole
`bdd_apply` machine-code refinement remains open. All 22 specification files
matched the public verdicts and Lean projections. The two large subtype LRAT
certificates reproduced byte for byte and replayed independently. On the merged
branch, every file-backed Mach-O section matched the timed native executable.

Run the per-law and full-module CPU and elapsed comparison with two built solver executables.

```sh
python3 benchmarks/solver/proof_pairs.py before-solver after-solver --oak ./oak --full-source
```

[Raw rounds, binary identities, matched branch targets and replay hashes](bdd-apply-instructions-arm64-2026-12-01.json).
