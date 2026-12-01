# Performance: what remains

Stream `performance`: the road map's workstream F (rows F1 to F9), gate G9 and the speed half of
G18; the eighteen work items of the review report `performance` (PERF-1 to PERF-18); the items of
`prover-performance` (PP-01 to PP-17) that are about what a build costs; and eight items found on
2026-11-30 that are in neither list. Inventory at `specification` @ `98c4b0fb3`.

STATUS OF THIS FILE: complete (all eight sections, 2026-12-01).

How the states were established. Every number is from the second measurement of the tip,
`S/perf2/report.md` (`S` is the scratchpad of the brief), made on 2026-11-30 and 12-01 with
`S/bin/oak-perf2`: instructions retired and peak memory of the measured process, one command at a
time under `nice`, a time limit and a 4 GB watchdog; no wall time, because the machine ran at a load
of 20 to 290. Profiles and three what-if variants were built from the snapshot with
`go build -overlay`, so nothing in the tree changed. Code was read in `S/perf2/snapshot`. Two
witnesses are cited where used: the session that works in the native validator
(`roadmap-2026-12/the native-validation session's input`, "the native-validation session") and the prover session
(the prover session's input, "the prover session"). No Go test and no CI job was run.

## 1. Finish line

**G9 Performance.** The production plan's words: "Benchmarks on target hardware with regression
thresholds in CI." The road map records its state as "the one CI threshold has 650–1,300×
headroom; type checking is quadratic in declarations". Made checkable, G9 holds when:

1. **A gate in `ci.yml` fails a change that makes the compiler or its output worse**, on numbers that
   do not depend on the machine: work counters printed by the compiler, a scaling ratio per program
   shape, binary sizes and symbol counts, the count of run-time checks left in the library, and the
   instruction counts of a fixed set of generated programs. The baseline is a file in the tree,
   changed in the same pull request as the code that moves it. (Section 4.2 says what it needs.)
2. **These budgets hold and the gate holds them.** In instructions of the `oak` process, since no
   second is reproducible here:

   | Budget | Now | Holds |
   | --- | ---: | --- |
   | Start-up of any command ≤ 150 M | 110 M | yes, untested |
   | Rebuild of an unchanged program ≤ 500 M | 118 M | yes, untested |
   | Hello world, cold front end ≤ 1.5 G | 2.8 G | no (0.48 G without the export index) |
   | Check and emission linear: ≤ 4.4× per 4× functions, on every shape | 3.7× to 4.4× on five shapes, 9.85× on the sixth | no |
   | 100,000 lines of real code: check ≤ 60 G, emit ≤ 150 G, ≤ 2 GB | solver package, per 100,000 lines: 94 G, 209 G, about 2.4 GB | no (60 G and 127 G with PERF-19, PERF-20 and PERF-22, measured together) |
   | Generated code at the default level within 5 percent of C at `-O2` on the gate programs | 1.0× to 5.5× | no (waits on Q14) |
   | Unused library code adds nothing to a binary | 8 bytes | yes on darwin, untested |
   | A fresh native build ≤ 5× its C build, ≤ 2 GB | 40×, 3.6 GB | no |

3. **Wall time is watched, not gated**: a nightly run on tier-1 hardware with a public page (F7's
   second half), and a release check on a quiet machine.

**G18 Fast proofs, the speed half.** "Deterministic budgets in CI: the native law suite cold in
60 s, certificates alone in 10 s, one obligation in 1 s at the 95th percentile, 1 million protocol
states per second." These budgets are `S/roadmap/prover.md`'s (rows F6 / PP-05, PP-06 there). This
stream depends on them for one thing: the counters of the prover's `--json` and the counters of
the compiler should be gated by the same mechanism (item F7). What this stream owns of the
prover's cost is what a user of `oak build --native` or `--verified` pays (F5).

**After 1.0**, explicitly: separate compilation (PERF-18), link-time and profile-guided
optimization, a parallel front end, hardware hash units on x86.

## 2. Where it stands at `98c4b0fb3`

The front end is two to twelve times cheaper than at the review (start-up 16.5×, an unchanged
rebuild 44× to 242×, a cold front end about 2×, checking 8,000 functions 7× to 12× and linear),
unused code is gone from binaries, and call chains validate natively 22 times cheaper. Generated
code is exactly where it was, the default optimization level is still 1, and nothing in CI holds any
of the gains. Three costs dominate what remains of a build: a per-block copy in the type checker's
capture analysis (a quarter of the time and three fifths of the bytes of a real package, and a new
quadratic in functions × package-level bindings), an index of the whole standard library built on
every compile that imports a library package (five sixths of hello world), and a second type check
on behalf of the inliner. Native validation of code that calls the library costs 1.75 times what it
did at the review and comes within 100 MB of 4 GB for a 20-line program.

**Counts.** 27 items listed for this stream (road map rows merged with the report items they
cite; 8 of them new). Done 5 (two with a clause not exercised: PERF-1 for types that hold a
variable, PERF-6 off darwin), partly 4, open 12, decision 4, obsolete 0, not determined 2. The other
fourteen `prover-performance` items are `prover.md`'s and are not counted here.

By road map row: F1 partly (PERF-1 and PERF-2 done, PERF-19 open, PERF-24 a decision); F2 done; F3
done on darwin; F4 a decision (Q14); F5 partly; F6 `prover.md`; F7 open; F8 two decisions; F9 open
and folded into PERF-25.

- **G9**: not met. No gate exists; five of the eight budgets above fail; one seed is in the tree
  (a counter and `typechecker/generalization_linear_test.go`).
- **G18, speed half**: `prover.md`. The part visible from a build has moved both ways: call chains
  fixed (`211de423e`), library code worse.

## 3. Remaining work

In the order of section 4. Sizes: S up to two days, M up to two weeks, L up to two months, XL more.

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| F1 / PERF-19 | Capture facts of a function computed without copying the set of bound names | New, 2026-11-30 (`perf2/report.md` sections A2, 4, 8). Needed because it is the largest cost of a real package and makes F1 false | OPEN | `typechecker/generalization.go:220-402`: `walkBlock` copies every bound name, package-level bindings included, into a new map for each block (`:380`), and again once per function at entry; the pass that passes the package's bindings in entered with #915 (`1eadceef6`, 2026-11-29), after the review. 24.8% of CPU samples and 60% of bytes of the solver's build; 8,000 functions with 8,000 constants check in 112 G. Measured without the per-block copy, identical C: solver build 52.8 → 32.6 G, check 23.9 → 17.3 G; the constants shape 112 → 54 G, still 7.2× per 4× until the entry copy goes too | S | | The `consts` shape (`perf2/bin/gen2.py`) grows ≤ 4.4× per 4× from 500 to 8,000 in check and in emit; byte-identical C on the corpus; the shape is in `generalization_linear_test.go` with a counter | |
| PERF-20 | No index of the standard library's exports on every compile | New, 2026-11-30 (sections 4, 8). Needed for the hello-world budget | OPEN | `compiler/stdlib.go:374` (`loadStdlibExports`, entered with #893, `5f4dd4070`, 2026-11-29) parses every library package so that `unqualifiedTypeDiagnostics` (`compiler/unqualified.go:282`) can suggest an import; it runs for every program that imports a library package and reports nothing for a correct one. 2.3 G instructions and 327 MiB each time. Measured with the index free, identical C: hello 2,786 → 476 M, `strings` 0.66, `json` 0.73. Testing the cheap exclusions first does not avoid it (tried) | S | | Hello world's front end ≤ 600 M; `OAK-M0117` still names the import for a program that uses an unimported library type; a generated table has a test against the library sources | |
| PERF-23 | `typechecker.IsLiteralOnlyExpression` is quadratic in the length of an expression | New (section 7); the tooling verifier's REPL probe | OPEN | `typechecker/typechecker.go:2406-2419`, asked of both operands of every infix node (`:2247`) and from `codegen` and `static_assert`. One line of 100,000 additions: 385 G instructions, 92% of samples in this function | S | | 7.1 G → 385 G today for 12,500 → 100,000 additions; after: ≤ 2.2× per 2× | Another agent has it (the perf-remeasure brief, item 7) |
| PERF-22 | A single file is parsed once and its token array reserved once | New (sections 4, 7, 8) | OPEN | `internal/pkgargs/pkgargs.go:216` parses the whole file to read its imports before the compile parses it again (41% of the bytes of a 72,000-line file's build). `layout/layout.go:47-52` caps the first reservation at 8,192 tokens and appends: each stream costs 4.9 times its final size. Measured with the array reserved once: 0.88 to 0.92 of the instructions on megabyte files, no gain on the library, peak memory up 8 to 16% as written | S | | Bytes allocated by `oak vet` on a 1.5 MB file ≤ half of today's 847 MiB; one `layout.New` per source file per build | |
| F4 / PERF-7 | The default optimization level decided, and `--opt` on `oak test` | Road map F4; `performance` F6; optimizer W5 | DECISION (Q14) | Default still 1; `oak test` has no `--opt` (`testrunner/native.go:196`). At the default the generated code retires 3.9× (`sum`) and 5.5× (byte scan) the instructions of `--opt 2`. Price of `-O2` in the C compiler now: nil for unused library code (1,699 against 1,700 M), +9% on a 2,000-function chain, +43% on the solver's C (+21% of its cold build) | S | Q14; G10 (lanes agree at every level) | Decision in `115-tooling.md`; `oak test --opt N` exists; the gate programs are within 5% of C at the default level | |
| F1 / PERF-24 | The cap of 2,048 generic instantiations per program | New (section A2). Needed because a 100,000-line program can meet it and the specification does not state it | DECISION | `typechecker/recursive_types.go:14` (`maxFunctionInstantiations`, from `0fb7e7e33`). A program with 8,000 instantiations is refused with two error lines for each; with 2,000 it checks linearly | S | owner | The limit is stated in `20-types.md` with its reason, or replaced by the depth limit alone; one diagnostic, not thousands | |
| F7 / PERF-8 | A deterministic gate in `ci.yml` | Road map F7, first half; G9 | OPEN | Nothing in `ci.yml`. Seed: `generalizationWalks` and `generalization_linear_test.go` (#858). Section 4.2 lists the counters, probes and rules | M | PERF-19, PERF-20 (so the baseline is not born failing its own budgets); the prover's counters (`prover.md` F6 / PP-06) use the same baseline file | CI fails when a counter, a scaling ratio, a size or a symbol count exceeds the baseline without a baseline change in the same pull request; the six shapes and the solver package are in it | |
| PERF-21 | One type check per build | New (sections 4, 9). Needed for the 100,000-line budget | OPEN | Once a helper is inlined, `compiler/inline_validation.go:30-80` clones the tree by reflection and runs the type checker and borrow checker on the clone. A build is 2.2 times a check on the solver (1.9 with PERF-19); second check, loans and clone are 13.7% of samples and the clone 180 MiB | M | G10's differential gate (stream A), since this re-check is the inliner's safety net | Emit ≤ 1.4× check on the solver package; byte-identical C on the corpus | |
| PERF-5 | Library code a program did not change is not checked again | `performance` F4; road map F2 does not cover it | OPEN | The new cache is all or nothing: a comment appended costs the whole front end (16.9 G for `import(std)`). After PERF-19 and PERF-20 a `strings` program is 4.2 G, a `json` program 5.7 G, `import(std)` 15.4 G against 0.47 G for hello | M (check and emit only what a program reaches), then L (a cache of checked packages) | PERF-8; a full check of the library in CI | Front end of a one-call `strings` program ≤ 1.5 G; an edit to a file that imports `std` costs ≤ 25% of today's 16.9 G | |
| PERF-15 | Syntax walks and clones without reflection | `performance` PERF-15 | PARTLY | Walks are cached (`73e74e6f1`) and `import(std)`'s front end fell 28.6 → 16.8 G; the acceptance was 10 G. Left: `cloneSyntaxGraph` by reflection (6 to 14% of bytes, 2 to 7.5% of samples), `reflect` in `typeSlots` | M | PERF-21 (which removes one of the clones) | `import(std)` empty program front end ≤ 10 G, identical C | |
| F5 / PP-09 / PERF-11 / PERF-26 | Native validation cost as a build pays it | Road map F5; `prover-performance` 6; `performance` F7; CP-10 | PARTLY | Done: call chains (CP-10), 527.7 → 23.8 G for a chain of 60, growth 7.9× → 1.23× from 50 to 60 (`211de423e`); the verdict cache under `OAKCACHE`, keyed on the compiler's content (#849). Worse than at the review: a 20-line program that calls the library, fresh, 186 → 327 G and 1.6 → 3.6 GB (40× its C build); `examples/stdlib_strings.oak` stopped at 1,620 G and 4.28 GB resident where it finished at 1,003 G; cached, still 5.5× the C build; `--verified` validates everything again (327.6 G) and then refuses. the native-validation session: about 90% of the time goes to candidates never proven, three per function; canonicalization has no budget | L | `prover.md` (F6 budgets); `backends-native.md` (A15, the verified profile) | PP-09's: the SHA-256 probe fresh under 20 G. This stream's: fresh native build of `natmix` (`perf2/work/nat/`) ≤ 5× its C build and ≤ 2 GB; no candidate validated after a form of the same body exhausted its budget | the native-validation session's session works in `asm/verify.go` (two-way trap domain); the cost is not what it is working on |
| F7 / PERF-9 | A nightly wall-clock run on tier-1 hardware and a public page | Road map F7, second half | OPEN | The two benchmark workflows still run on every push with no threshold; no page | M | PERF-8; a machine (question in section 5) | One scheduled workflow that is never cancelled; results appended to a data branch; a page with each metric over time | |
| PERF-10 | `BENCHMARKS.md` generated from result files | `performance` F10 | OPEN | No commit to the file since the review: "the latest" JSON table is seven passes old, the native paragraph is superseded, one section contradicts another | S | PERF-9 | A test fails when the tables differ from the newest results; a missing reference implementation fails the harness | |
| PERF-16 | The library harness covers the v1 package cut | `performance` F10 | PARTLY | 25 packages (9 at the review), of 100 importable (56 then). `float`, `unicode`, `json` beyond one schema and `grapheme` are still absent | M | the v1 cut (stream S) | Every package of the cut has a workload and a named reference | library session adds packages |
| F8 / PERF-13 | Trap timing specified | Road map F8; CB-10; #171 | DECISION | No text in `50-borrowing.md`, `10-syntax.md` or `90-backend.md` | S | owner | A paragraph and an end-to-end test of what may be reordered | |
| F8 / PERF-17 | `Bool` one byte, or its size unspecified | Road map F8; DS-10 | DECISION | Emitted C still has `typedef enum oak_Bool` (4 bytes) | S to M | owner; the freeze (stream L) | `size_of[Bool]()` pinned by a test either way | |
| PERF-12 | A report of the run-time checks that remain, and a way to forbid them | `performance` F11 | OPEN | `oak vet` has no report. The emitted C of `import(std)` has 772 checked against 509 unchecked accesses. New since the review: `oak build --sanitize=elision` keeps every check the compiler removed (an audit of the elisions, not a list of what is left) | M | attribute syntax (L, #113) | `oak vet --checks` lists each remaining check with its position; the library's count is a ratcheted gate metric | |
| PERF-14 | Vector bodies for the byte primitives | `performance` F8 | PARTLY | `bytes.equal` is vectorized and proven (`stdlib/bytes.oak:26-47`), `find_last` too. `bytes.find` is the same scalar loop (8.5 G of the byte-scan probe's 8.7 G at the default level; about 14× `memchr` out of line); `fill`, `copy_into` scalar | M | | Out-of-line `bytes.find` on a 64 KiB miss within 2× of `memchr` at `--opt 2` and natively | |
| F9 / PERF-25 | The layout of syntax nodes: the token, the trivia slices, the identifier | Road map F9; new measurements (section 5) | OPEN | Tokens are 37 to 67% of the bytes a check allocates and 32 to 42% of what it keeps. A 72-byte token: an estimated 9 to 16% of the former, 6 to 8% of the latter. Larger and cheaper: `ast.BaseNode`'s two trivia slices are 48 bytes of every node and empty in every checked graph (16 to 21% of what a check keeps); `ast.Identifier` (a third of what the solver's check keeps) holds a second string header | M | PERF-19, PERF-20 first (they remove more bytes); the token test of #1145 | An identifier node ≤ 112 bytes (176 now); bytes retained by the solver's check ≤ 80% of 105 MiB | #1145 keeps the token at 96 bytes |
| PERF-27 | Peak memory of emitting the flat library rose | New (section A1) | NOT DETERMINED | 244 → 277 MB on `--emit-c`, 247 → 297 MB cold, while its check fell 224 → 154 MB. Cause not looked for | S | | Peak RSS of the `import(std)` probe's emit ≤ 250 MB | |
| PERF-18 | Separate compilation | `performance` PERF-18 | OPEN, after 1.0 | Nothing; `83-modules.md` still states one translation unit as a principle | XL | PERF-5 | Editing one package re-checks that package and its dependents only | |
| F6 | The prover's budgets in deterministic counters | Road map F6; PP-05, PP-06, RL-20, CIR-12 | NOT DETERMINED here | `prover.md`, rows F6 / PP-05 and F6 / PP-06. This stream needs only that its counters and the compiler's share one baseline mechanism (PERF-8) | | | | prover session |

The fourteen other `prover-performance` items (PP-01 to PP-08, PP-10 to PP-13, PP-15, PP-17) are
stated in `S/roadmap/prover.md` under their road map rows; PP-14 and PP-16 are in section 7 here.

## 4. Order

### 4.1 Steps

1. **Now, in parallel, S each (v0.2 to v0.3):** PERF-19 (capture facts), PERF-20 (export index),
   PERF-22 (one parse, one reservation), PERF-23 (in flight elsewhere). Together, measured: hello
   world 2.8 → 0.47 G, the solver package 52.8 → 32.0 G and 3.2 → 1.3 GB allocated.
2. **Decisions, this week:** Q14 (default level), the instantiation cap, trap timing, `Bool`
   (section 5). Each unblocks an S.
3. **The gate, M (v0.3, with F1 to F7 as the road map schedules them):** PERF-8, immediately after
   step 1 so that its first baseline records the gains. The prover's counters join the same file.
4. **M each, parallel, after the gate (v0.3 to v0.5):** PERF-21 (one check per build; needs G10's
   corpus), PERF-5's first half (reach-driven library checking), PERF-15, PERF-7's implementation,
   PERF-14, PERF-16.
5. **L, on the prover's and the native backend's schedule:** F5. Until it meets its budget,
   `--native` stays a preview (Q15) and a `--verified` build of a program that calls the library is a
   multi-minute, multi-gigabyte step.
6. **Before the cut (v0.5):** PERF-9 and PERF-10 (G9's public half), PERF-12, PERF-25, the second
   half of PERF-5 if step 4 left the edit loop above its budget.
7. **After 1.0:** PERF-18.

**Critical path to G9:** PERF-19 and PERF-20 → PERF-8 → Q14 and PERF-7 → PERF-9. Nothing on it is
larger than M. F5 is not on G9's path unless the owner puts native builds in the promise.

**By size:** S: PERF-19, PERF-20, PERF-22, PERF-23, PERF-7, PERF-24, PERF-13, PERF-10, PERF-27
(9). M: PERF-8, PERF-9, PERF-21, PERF-5 (first half), PERF-15, PERF-16, PERF-12, PERF-14, PERF-25,
PERF-17 at most (10). L: F5, PERF-5 (second half) (2). XL: PERF-18, after 1.0.

### 4.2 What the gate needs (F7 / PERF-8)

The machine that produced these numbers and the hosted runners are both too noisy for wall time:
tonight the same probe retired 4 to 10 percent more instructions at load 250 than at load 25, and
at the review an unchanged simdjson ran 1.44 times slower in one process than in the one before it
on a hosted macOS runner. So:

- **Counters, printed by the compiler on request** (one `OAK_STATS=1` line, as the solver's
  `OAK_SOLVER_STATS`): schemes walked by generalization (exists: `generalizationWalks`); names
  copied by capture analysis; type checks run in this build; library packages parsed; source files
  tokenized and tokens scanned; syntax nodes allocated; bytes of C and functions emitted; and the
  runtime's `TotalAlloc` and `Mallocs`. These do not depend on the machine. (I did not measure the
  run-to-run spread of `TotalAlloc`; it should be confirmed before it is gated.)
- **A scaling ratio per shape.** Each counter at 2,000 functions over the same at 500, for six
  generated shapes: chain, flat, span, forward calls, generic, and constants
  (`S/agents/performance/bin/gen.py`, `S/perf2/bin/gen2.py`). Rule: ≤ 4.4. Today five pass and
  the constants shape is 6.33.
- **Sizes.** Bytes and text-symbol counts of the seven binaries of table A4; rule: ≤ baseline + 1
  percent. Residual checks in the library's emitted C (772): may only fall.
- **Generated code.** The instruction counts of the five programs of table A3 repeated within 0.2
  percent at any load, so they can gate directly wherever a runner exposes the counter, and through
  an instruction-counting run time (Wasmtime fuel for the WASI build, or Callgrind on the Linux
  runner) where it does not. Rule: within 5 percent of the C twin at `--opt 2`, and at the default
  level once Q14 is decided.
- **Budgets as absolute rules** where a counter has one: start-up, the unchanged rebuild, one type
  check per build, no library package parsed that the program does not import.
- **A baseline file in the tree**, changed in the same pull request as the code that moves a
  number, as `api-snapshot.yml` treats the API.
- **It runs inside the existing test job.** A minute of work, no new workflow.

## 5. Decisions needed

| Question | Options | Blocks | Recommendation |
| --- | --- | --- | --- |
| **Q14** The default optimization level | 1 everywhere (today); 2 for `build` and `install` and 1 for `run` and `test`; 2 everywhere | F4 / PERF-7; the generated-code budget of G9; every published benchmark, which is measured at `-O2` or `-O3` | 2 for `build` and `install`, 1 for `run` and `test`, `--opt` accepted by all four. New facts: it costs nothing where the code is unused library and 21% of a cold build of a real package |
| Is G9 a gate on counters? (the first report's question 2) | Wall-clock thresholds in CI; deterministic counters in CI and wall time nightly; no gate | F7 / PERF-8, PERF-9; whether the gains of this week survive | Counters gate every pull request; wall time never blocks a merge and blocks a release on a quiet machine |
| **Q15** Is `--native` in the promise, and what may a fresh `--verified` build cost? | In the promise with a budget; a preview until the budget holds | F5; whether Oak OS and the database can build `--verified` in their own CI | A preview until a fresh build is ≤ 5× the C build and ≤ 2 GB; `--verified` may reuse re-checkable results |
| The cap of 2,048 generic instantiations (new) | Keep and specify; raise; drop in favor of the depth limit | PERF-24; the 100,000-line budget for generic code | Keep a cap only as a guard against runaway recursion, derived from program size, stated in `20-types.md` |
| Trap timing (F8) | Precise; may fire early under stated limits | PERF-13; hoisting and vectorizing loops that keep a check (#171) | May fire early provided no extern call, device write or I/O that precedes the failing access is skipped |
| `Bool`'s size (F8) | One byte; unspecified; four bytes as today | PERF-17; record layouts frozen by stream L | One byte |
| Which machine runs the nightly, and is the page public? (the first report's question 3) | Hosted linux/arm64 for ratios and one dedicated Apple-silicon machine; hosted only | PERF-9 | The first |
| Does `import(std)` stay in the v1 cut? (the first report's question 8; the road map's open decision) | A supported import; a deprecated spelling | The cost of PERF-5: 16.8 G per build of any program that writes it | A deprecated spelling |

The three that block the most: Q14, the gate question, Q15.

## 6. Risks and unknowns

- **Nothing holds the gains.** Every improvement measured here landed without a test of its cost,
  and in the same four days one new quadratic and one 2.3 G per-compile cost entered the front end
  and native validation of library code grew 1.75×. Until PERF-8 exists the next measurement can
  show anything.
- **The library is growing faster than the front end is shrinking.** 56 → 100 importable packages
  and 31 percent more flat-library C in three days. `import(std)` and every package-importing
  program pay for the whole of what they import until PERF-5.
- **Native validation is trending the wrong way for real code** and its cause was not determined
  here. The fix for call chains does not touch it.
- **The capture analysis decides soundness of generalization.** PERF-19 is an S in code and must be
  held by byte-identical output on the corpus.
- **Changing the default level** exposes any disagreement between `-O1` and `-O2` builds that the
  default hides today (G10).
- **The numbers were taken under load.** Ratios against the review may be off by up to ten points;
  no state above depends on that.
- **The gate's counters do not exist yet** except one; whether `TotalAlloc` repeats exactly was not
  measured.
- **Peak memory as reported** is resident size, which for a Go process on macOS includes pages
  already handed back; budgets in megabytes should be on the footprint.

## 7. Done since the review

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| F1 / PERF-1 / PP-14 / CP-05 | Generalization does not walk every scope for a type without variables | #858 | My run: 8,000 functions check in 19.4 to 20.6 G where they took 134 to 254 G; 3.83× to 3.97× per 4× on three shapes, and on a forward-call shape; `typechecker/generalization_linear_test.go` in the tree. Not exercised: a binding whose type still holds a variable, which the code still walks for. PP-14's "under 5% of the profile" holds: `GeneralizeWithFacts` is below 0.5% of samples in the profiles of the solver, the flat-library program and the generated file; the capture analysis next to it is PERF-19 |
| F1 / PERF-2 | Emission is linear for programs of leaf functions | `73e74e6f1`, #924 | My run: after the check, 10.9 G at 8,000 functions where it was 107.8 G; 3.67× to 4.36× per 4× |
| F2 / PERF-3 / PP-16 | Start-up | `73e74e6f1` | My run: `oak version` 110 M instructions (1,827 M); `GODEBUG=inittrace=1` shows the `stdlib` initializer at 0.16 ms. PP-16's bound was 0.2 G |
| F2 / PERF-4 | The front end is skipped when nothing changed | `81674d9c`, `0ce65789`; landed log F2 | My run: 118 M for each of five probes with a logging C-compiler wrapper recording zero compiles in five rebuilds; any edit is a miss |
| F3 / PERF-6 | Unused code eliminated | `73e74e6f1` (`cbuild.go:224-230`; `static` functions) | My run on darwin/arm64: an empty `import(std)` program is 16,848 bytes with 2 text symbols (397,840 and 614). Not run here: linux/arm64, WASI, freestanding (section 8) |
| F5 / CP-10 | Native validation of deep call chains | `211de423e` | My run against the backends verifier's table at `712782a3`: chain of 60, 527.7 → 23.8 G and 1,562 → 97 MB; 50 → 60 grows 1.23× (7.9×); chains of 80 and 160 run in 33 G and 72 G |
| F5 / PERF-11, first clause | The verdict cache under `OAKCACHE`, keyed on the compiler's content | #849 (landed log B7) | `compiler/verdict_cache.go:78-90`, `:357` (`compiler-sha256`); `oak help environment` lists `OAKPROOFCACHE` |
| PERF-14, in part | `bytes.equal` vectorized | library commits (`block_equal`, `prefix_len`) | My run: the byte-scan probe 17.1 → 8.7 G at the default level; the validator reports `bytes__equal` proven |
| PERF-16, in part | The library harness covers more packages | library session | `benchmarks/stdlib/run.py:18`: 25 packages (9) |

## 8. Not determined

- **F3 on linux/arm64, WASI and freestanding targets.** The flags are in `cbuild.go`; I built only for
  darwin. `backends-native.md` and `backends-c.md` may hold the run.
- **Why native validation of library code grew** (F5). A profile of the `natmix` build needs 3.6 GB
  and was not taken. Candidates: the library's bodies changed; the validator proves more per body.
- **A binding whose type holds a variable at generalization** (F1). The landed log says it is still
  quadratic; my generic shape did not reach it, and the instantiation cap refuses the shape at 8,000.
- **The cause of PERF-27** (emission's peak memory).
- **F6 and the fourteen prover items**: `prover.md`.
- **PP-09's own acceptance probe** (the SHA-256 probe of `prover-performance`): not run; my 20-line
  program includes `sha256` and stands in for it at 327 G against PP-09's bound of 20 G.
- **Anything in seconds.** Budgets that the road map states in seconds (G18's, and "under 2 s" in
  PP-14) cannot be judged on this machine tonight.
