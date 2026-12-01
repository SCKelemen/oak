# Prover (stream B): what remains

State at `specification` @ `98c4b0fb3` (2026-11-30 23:09). Compiler used for
every run: `scratchpad/bin/oak-perf2` (that commit). Probes, logs and notes:
`scratchpad/roadmap/prover-work/` (`out/` holds one log per run, `NOTES.md`
the running notes). Sources: the road map's rows B1 to B10 and gates G13,
G14, G18; the 51 work items PE-01..16, PP-01..17, TP-01..18; the open
questions of the three reports.

Two inputs arrived during the work and are used as witnesses, checked
against the tree where they could be: the prover session's
`roadmap-2026-12/the prover session's input` (its state at `3489addad`, with an
addendum after #1184) and the library session's
the library session's input. Where the tree at the snapshot says
otherwise the text says so: the evidence format is version 3, not 10 (10 is
#1176, after the snapshot); no native verdict is admitted on a certificate
(the checks are test-only); a `u128` local is decided, by a Go-only engine;
the Go ladder no longer races its variable orders, the default mode does.

## 1. Finish line

What must hold at v1.0 for this stream. The gate text is the road map's
(section 3); the bullets under each gate are what makes it checkable.

**G13 True verdicts.** "A false or trapping theorem is never reported
settled, in any solver mode or file form. A corpus of false theorems is a
release gate. Everything stated is checked: theorems in test files, laws,
`static_assert`."

- A committed corpus of false and trapping theorems exists and one test
  runs every file of it as a law file and as a package under every solver
  mode the release ships (`oak`, `go`, `self`, `sat`, `wasm`, each with
  `--cross none` where the flag applies) and fails on any `decided` or
  `proved` row and on exit 0. The test is a required check of the release
  workflow, not only a test someone can run.
- The same theorem gets the same status in every mode and file form
  (a `refuted` in one mode and `open` in another is allowed only where the
  weaker mode's reason is a stated limit of that mode).
- A 50-run determinism test: the same file gives byte-identical rows.
- A theorem in a `*_test.oak` file, a law on a function that a reduction
  consumes, a `static_assert` and a protocol invariant each have a verdict
  from Oak before anything uses them; a refuted one stops the commands the
  owner decides it stops (Q37, TP-10).
- `--verified` never accepts a verdict it did not check in this run or
  re-check from a certificate (shared with G14).

**G14 Certified verdicts.** "Every settled row carries a certificate a
kernel written in Oak checked. Caches hold certificates or are bound to the
compiler's content hash, live in an owner-checked directory, and are never
the only basis of a `--verified` build."

- Every `decided` and `refuted` row of `oak prove`, and every `proven`
  verdict of a `--verified` build, names an evidence class, and for each
  class there is a certificate format, a checker written in Oak, and a Go
  twin of that checker: enumeration, diagram (BDD), clause (LRAT, exists),
  word-level normal form, induction (base and step), reachable-state
  closure, counterexample (a model or a trace replayed against the source).
- `oak prove --require certificate` (the road map's B10) exits non-zero on
  a row whose class has no checked certificate.
- A cache entry is a certificate that is re-checked on read, or the cache
  is not consulted: flipping any byte of any cache file never yields
  `decided`, `proved` or `proven`, also when the file's owner does it.

**G18 Fast proofs.** "Deterministic budgets in CI: the native law suite
cold in 60 s, certificates alone in 10 s, one obligation in 1 s at the 95th
percentile, 1 million protocol states per second. `oak prove` accepts a time
limit and stops when told to."

- Every limit that can turn a row into `open` is a count (cases, nodes,
  conflicts, witness evaluations, unrolled iterations, states), the same on
  every machine, reported with the row as a reason code from a closed set.
  A wall-clock limit only aborts (exit 124) and never produces a row.
- A committed baseline of those counters for a benchmark suite, and a CI
  job that fails when a counter grows or a status regresses without a
  baseline change in the same pull request.
- The four numbers of the gate, measured on the tier-1 CI host by a nightly
  job (wall clock) and held per commit through the counters. The
  1-million-states number is stream D's engine (D2); this stream owns the
  other three.

**After 1.0**, under the road map's recommended answer to Q1 (before it if
the owner chooses to delete `spec/lean` first): contracts, loop invariants
and variants, record and representation invariants, quantified view
specifications, ghost state and lemmas (TP-12 to TP-16, the road map's C3),
and native induction over unbounded data (PE-16). After 1.0 whatever Q1
says: k-induction and IC3 for protocols (PP-11, D8), a stronger SAT core
(the second half of PP-17), nonlinear arithmetic beyond ring identities.
The syntax positions of the first group have to be reserved before the
freeze (TP-11), which is inside 1.0.

## 2. Where it stands at `98c4b0fb3`

The soundness findings are closed; certificates cover one kind of row, off
the default path. No theorem of the review's false-theorem battery is
reported settled at the tip in any of the four solver modes that run here
(25 files, 230 rows under `oak`, `go` and `sat`; 187 under `self`; the one
`decided f_…` row is a theorem the reviewer found to be true), and the
Lean rung awards `proved` to none of the report's trapping theorems. Of
the fourteen rows the
verifiers track for this stream (`prove-engine` F1 to F7,
`types-as-proofs` F1 to F7), eleven are fixed, two are fixed in part (F4: a
refuted law is still consumed, Q37; F5: the binary-search rows) and one
reproduces (F7: a theorem is read as an invariant by its parameter types).
The high findings outside those tables that remain are `prove-engine` F11
(no certificate behind a diagram verdict; B10), `prover-performance` 2 for
products that are not ring identities, 5 (the explorer; stream D) and 6
(the cost of native validation; not measured).
A cached verdict no longer decides a `--verified` build (`98020e383`,
checked here). What the prover gained in reach and speed since the review
(a word-level layer, `u128`, unrolled loops, witness fuel, a sixteenth of
the start-up cost) is in Go only and carries no certificate, so G14 is
further off in rows than it was: of the kinds of settled row the command
prints, one carries a certificate, and not on the default path. G18 has its
time limit, its cancellation and counted budgets in every rung; nothing
measures or holds its four numbers.

**Counts.** 66 listed: the 10 rows B1 to B10, the 51 work items, and 5
that are in neither (X1 to X5). Done 14. Partly 24. Open 26. Decision 1
(PP-08). Obsolete 0. Not determined 1 (PP-09). By group: rows 3 done and 7
partly; PE 4 done, 8 partly, 4 open; PP 4 done, 5 partly, 6 open, 1
decision, 1 not determined; TP 3 done, 4 partly, 11 open; X 5 open.
Questions listed in section 5: 27, which is every question of the three reports (6, 7 and 9), the road map's Q1, Q2, Q3, Q22 and Q37, the spelling of an invariant (a freeze risk of `types-as-proofs`), and three new ones; one of them (TP Q9) is answered.

**G13 True verdicts.** Its first sentence holds on everything run here
and no gate holds it: the corpus that should is two partial tests (48
cases on the Go ladder in process; nine false theorems in the
regression corpus under the default solver), the release workflow depends
on neither, and `--solver wasm` has been run by nobody. Of "everything
stated is checked", theorems in test files and `static_assert` are, and a
law is stated and decided but still consumed when refuted (Q37).

**G14 Certified verdicts.** Of the cache sentence, all of it holds
(owner-checked directories, keys on the compiler's content hash,
`--verified` verifies fresh). Of "every settled row carries a certificate a
kernel written in Oak checked", this much:

| Row as printed | Evidence behind it today | Checked by | Needs |
| --- | --- | --- | --- |
| `decided … all N cases` | None. Under the default `--cross go` the Oak enumerator and the Go interpreter each run every case. | two enumerations | B10 / enumeration |
| `decided … by word-level normalization` | None. One Go implementation (`asm/wordlevel.go`, 2,118 lines), no statement per rule. | nothing | X5 |
| `decided … at the bit level (N BDD nodes …)` | None. The Go decider replays the winning order and must reach the same node count. `u128` rows have one Go engine and no replay. | a second implementation | B10 / PE-12; X5 for `u128` |
| `decided … an LRAT certificate of N steps, checked in Go and in Oak` | A clause certificate bound to the formula. Only under `--solver sat`, inside `--solver self`, and in `--certify`. | `internal/lrat` (Go) and `prove/solver/lrat.oak` (Oak, 300 lines, RUP only; its soundness statement is the Lean development `Oak.LRAT*`) | X4 for the default path. The step from source to clauses is covered only on the scalar fragment, by a second reader's translation obligation (`asm.CheckedScalarTranslation`, Go) |
| `decided … the obligation folds to a constant` | None. The two clause engines must fold alike. | two implementations | B10 / enumeration |
| `decided … holds on all N reachable states`, liveness rows | None by default. `--certify` writes a closure (a discovery tree) that Go replays through the interpreter. | Go only | B10 / reachable (stream D) |
| `refuted …` | The assignment, confirmed by the term evaluator before it is printed; a SAT model is checked by `prove/solver/model.oak`; on the scalar fragment under `--solver sat` it is replayed in the interpreter. | the evaluator | the trap kind and typed values (B8 / PE-14) |
| `proved … by Lean` | Lean's kernel, an axiom allow-list, a source-totality check. | external | B5, Q1 |
| `proven` (a native body) | None. The verdict cache holds bare verdicts; `--verified` verifies again. The two certificate checks in `prove/native_*certificate.go` are called by tests only. | nothing | B10 / native |

`oak prove --certify NAME [--replay FILE]` exists beside this: for one
theorem of one self-contained file it writes evidence (kinds scalar,
induction, trace, closure) that a replay checks without a solver. My run:
a true scalar theorem replays as `decided … checked scalar proof (2
obligations)`, a false one as `refuted … replayed source counterexample`,
and a certificate with one altered line is rejected, exit 2.

**G18 Fast proofs.** What limits exist, and in which unit:

| Limit | Unit and default | Decides a row? | Same on every machine? |
| --- | --- | --- | --- |
| Exhaustive domain (`--cases`) | cases, 65,536; the same number caps step values and reachable states | yes | yes |
| Diagram (`asm.NodeBudget`) | nodes, 2,000,000 for each of three variable orders; 500,000 in the `u128` engine | yes | the limit yes; the order and node count reported in the default mode no (my five runs of `q4/ring.oak`: three different outputs; three runs under `--solver go`: one) |
| Oak solver's tables | nodes, 4,096 growing fourfold to the node budget | no (a retry schedule) | yes |
| Clause solver (`--conflicts`) | conflicts, the larger of 200,000 and 100 per clause | yes | yes |
| Witness pass | boundary values and 256 pseudo-random inputs; 8,192 quantifier-body evaluations (`asm/theorem.go:618`) | no (it falls through) | yes |
| Word level | 16,384 hypothesis visits; 2,048 monomials | no (it falls through) | yes |
| Loop unrolling | iterations: 4, then 16, then 64 | yes | yes |
| Constant tables | elements, 4,096 | yes | yes |
| Oak explorer (`EX_STATES`) | states, 65,536 | yes | yes |
| Native validation (`OAK_VERIFY_BUDGET`) | nodes; an environment variable `oak help environment` does not list; cap 2^29 | yes (`proven` or not) | yes |
| `--timeout` | wall clock; exit 124 and no row | no | it only aborts |
| External SAT solver (`OAK_SAT_SOLVER`) | wall clock, 5 minutes (`prove/sat.go:52`) | yes | no |
| Lean under `--check` | wall clock inside its tactics | yes (`proved`) | no |
| The editor's proof run | wall clock, 2 s, then `open … budget exceeded` | yes | no |

There is no single budget per theorem, no reason code, and no counter in
`--json` beyond `nodes` and `order`. Of the gate's four numbers none is
held by a test or a workflow and none was measured tonight. Two counters
from these runs, for scale: the first `oak prove` in an empty cache retired
52.1 G instructions (217 to 231 G at the review), and
`spec/oak/quantifiers.oak`, the review's slowest corpus file, 1.20 G in the
`oak` process.

## 3. Remaining work

How to read it. A road map row that is not done has one summary line, and
under it one line for each of this stream's work items inside it that is
not done (ID `B3 / PE-15`). An item of these three reports that the road
map files under another stream keeps that stream's row in its ID
(`A5 / TP-02`): the other stream's file has the row, this one has the item's
state. Items of other reports inside a B row are named in the summary line
with what is known of them and have no row of their own, except under B10,
whose breakdown needs four of them. `X1` to `X5` are in
neither list; the Source column says why the finish line needs them.
"My run" is a log under `prover-work/out/`. "Nobody" in the last column
means no session has claimed it as far as the ledger and the two inputs say.

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A5 / TP-02 | A removed bounds check is a decided obligation | `types-as-proofs` F12, F1; road map A5, second half | OPEN | Nothing of it exists: `IndexProof` (`typechecker/extents.go:98`) still records a witness by name, and `oak vet` has no listing of elided checks. To build: for each access the extent analysis proves, state `index < extent` at machine types under the facts used, decide it at build time, keep the check when undecided. The first half of A5 (restricting what is elided) is stream A's. | L | PP-15 or TP-17 (a warm proof cache); G18 (the prover is then on the build path); TP Q2 | The four reviewers' probes trap on the C lane with `extents.go` unchanged; `oak vet --obligations --json` lists each elided check with its evidence; the standard library's build time rises by less than 20% with a warm cache | nobody |
| B3 | Deterministic verdicts and deterministic effort | MC-01, MC-02, PE-01, PE-04, TP-03, PE-09, RL-3, CIR-11, ECH-5 | PARTLY | Done: variants resolved by checked type (#835), a non-inductive invariant is `open` (#1019), obligations folded by provenance (#835), no panic on an empty domain, and a recursive value type is one diagnostic (`OAK-T0000`, exit 2, no Go trace; my run `x_rl3`, RL-3). Left: the five lines below. | S each, one M | | | |
| B3 / PE-15 | The same theorem costs the same nodes on every run (CIR-11) | `prove-engine` F17; `prover-performance` 13; `ci-release` F12 | PARTLY | Since `54119b81` the Go ladder tries the orders one after another (interleaved, blocks, control; `prove/prove.go` `decideAsmDeterministic`), so `--solver go` repeats. The default mode starts one solver process per order and takes the first answer (`oaksolver.go:532`), so the reported order and node count depend on scheduling: the evening verifier saw 31,693 and 40,158 nodes for one theorem, and my five runs of `q4/ring.oak` gave three different outputs with the same statuses (`det_ring_*`), three runs under `--solver go` one. Left: choose the winner by a rule that does not read the clock (the fuel round-robin that `--solver self` runs in one process, or the lowest order that fits), and a repeat test through the command in the default mode. | S | | Ten runs of the corpus are byte-identical (PE-15); 20 runs of every `spec/oak` file are identical with the default and with `GOMAXPROCS=1`, held by a test (CIR-11) | nobody; the prover session names it as against B3 |
| B3 / PE-01 | `__` reserved in theorem names | `prove-engine` F1, F8 | PARTLY | Folding is by provenance and a user theorem that takes a generated obligation's name is an error (`prove/soundness_test.go`). My run: `n_names.oak` is `refuted p`, exit 1; `n_excl.oak` is a plain `refuted` row, exit 1. Left: `__` is not reserved, so `n_excl.oak` still compiles. | S | L1 (stream L reserves `__`) | `n_excl.oak` is a compile error | nobody |
| B3 / PE-04 | Theorems are pure (ECH-5) | `prove-engine` F6 | PARTLY | Sound today: a theorem that reads or writes mutable package state is `open` in every mode (`package state counter is not quantified by the finite decider`; my run `pe04_o_state`). Left: the rule and its diagnostic; nothing is rejected. | S | PE Q2 | `o_state.oak` is rejected with one `OAK-V` code, or both theorems are decided in a fresh environment and `fresh` is refuted | nobody |
| B3 / TP-03 | Measured constants are symbolic | `types-as-proofs` F2 | PARTLY | Sound today (#835): three `open` rows with and without `OAK_MEASURED_GROUPS`, and `--link oak` refuses the program (verifier). Left: the constant as an opaque value under its declared range in every decider, so that the three false theorems are refuted at a value in 1..8 and `in_table` is decided; the Oak-linked lane reading it at load instead of refusing. | M | | `p07/measured2.oak`: all three refuted with a `GROUPS` value in 1..8 whatever the environment; the `--link oak` binary returns 80 under `=8` and aborts under `=9` | nobody |
| B3 / PE-09 | Empty and vacuous domains | `prove-engine` F13 | PARTLY | No panic: `decided v_never: all 0 cases`, exit 0 (my run `pe09_j_never`); an internal error is one `OAK-I0001` line and exit 70. Left: the row does not say the domain is empty, and a theorem whose hypothesis is unsatisfiable (`v_contra`) is `decided` with no note. | S | | `j_never.oak` prints `decided … all 0 cases (the domain is empty)` with a warning | nobody |
| B4 | One lowering from Oak to terms; enumerated rows agree with the compiled program by default | ISA-04, SH-06, PE-06, DS-02, AR-01 | PARTLY | Done: mixed-width operands (#841; `redteam-arith-types` 1 FIXED in the verifier's table) and the inliner's boundaries (#1118). Left: the two lines below. SH-06 (one front end on the proof path) is a decision nobody has taken; ISA-04 was not examined. The row's "held to the interpreter and the C lane" is A18's differential (stream A). | M | A18 | | |
| B4 / PE-06 | Compiled agreement for enumerated rows (DS-02) | `prove-engine` F5, F7 | PARTLY | The four witness defects are fixed (#835, #909; verifier F7 a to d). Left: the witness is opt-in (`--witness`); nothing ties an enumerated verdict to the compiled program by default. DS-02's probe no longer tells the two apart: `proved_but_wrong.oak` is `decided` (my run `x_ds02`) and the C-lane defect it showed is closed (#833). | S for the switch, M with DS-02's sampled cases for bit-level rows | A decision on its cost per run; A18 covers the same ground per commit | `oak prove` with no flag runs every exhaustively decided theorem in the compiled program when a C compiler resolves; `proved_but_wrong.oak` is `refuted` by default | nobody |
| X1 | The lowering and the rungs written in Oak keep up with the Go ones | In neither list. The road map's section 4 C says the kernel and the encoders are Oak source before 1.0, and `--solver self` is the only path with no Go proof decision | OPEN | Go only at the snapshot: the word-level rung, checked forms and `Result` (#1121), constant tables (#1129), types with a `where` predicate (reason 378), globals that are not literal constants (reason 101), `u128`, `--json`, `--synthesize`, package directories. My runs: `--solver self refl_mul.oak` is `open`, "the Go ladder disagrees on p: Go decided, Oak open", exit 1; `--solver self loop_sum_64.oak` gave no verdict in 280 s where the default decides at the word level. | L | new 1 (twin or certificate) | `--solver self --cross go` agrees with the Go ladder on every row of `spec/oak` and of the performance report's families | the prover session: its queue, item 4, after the skeleton's twin; not started |
| B5 | Statuses that name no tool | RL-1, PE-07, FE-2, SH-05, N-05, DS-06 | PARTLY | Done: PE-07 and the axiom rule of `--check`. Left: rows read `stated for Lean` and `proved … by Lean`; `oak help prove` lists the Lean and engine flags with no mark (my run of `oak prove --help`); no golden test. N-05 and DS-06 were not examined. Stream C's C0 cites RL-1 too. | S | TP Q7, TP Q8 | `oak help prove` shows no Lean flag outside a group marked unstable; a golden test over `oak prove spec/oak` contains no "Lean" (RL-1) | nobody |
| B6 | Everything stated is checked | TI-03, TP-04, TP-05, TP-07, TP-10, AR-09, DS-04, DH-22 | PARTLY | Done: theorems in test files (#862), `static_assert` (#886), laws stated and decided (#1083, `e6ab8f66`); a file with a top-level `static_assert` proves (`decided t`, my run `x_ds04`, DS-04). Left: the three lines below. DH-22: `oak test` lists and counts the theorems of test files and runs none (`testrunner/discover.go:57`), which is a decision, not a defect. | M | Q37; TP F7 | | |
| B6 / TP-05 | Laws are obligations | `types-as-proofs` F4 | PARTLY | `oak prove lawsdir` refutes `law_minus_associative` at `a=0, b=1, c=1` and decides the five true laws (my run `tp05_lawsdir`). Left: the refuted law is still consumed: `laws.oak` builds under `--profile strict` and exits 9; `oak vet --profile strict` lists each law as "declared, not checked" and ends "no recorded assumptions", exit 0. | M | Q37; PP-15 (a strict build then runs the prover) | A law consumed by `order bounded` without a decision is a recorded assumption that strict rejects unless `oak.mod` admits it | nobody |
| B6 / TP-07 | Explicit invariant declarations | `types-as-proofs` F7 | OPEN | `len_only: theorem (s: RingState, d: RingData)` is still read as an invariant candidate: `decided len_only: invariant: base all 1 cases, step at the bit level (19085 BDD nodes)` (my run `tp_ring_proto`), though as a universal statement it is false at `d.len = 5`. Left: the kind word, and the migration of `spec/oak/machines.oak`, the Quint goldens and the examples. | S | TP F7 (the spelling) | `len_only` as a `theorem` is refuted at `d.len=5`; in the invariant form it reports base and step | nobody |
| B6 / TP-10 | A known-false statement fails the gate | `types-as-proofs` F9 | OPEN | `oak vet`, `oak vet --profile strict` and `oak build --profile strict` all exit 0 on `p01/thm.oak` (my runs `tp10_*`), whose `false_one` `oak prove` refutes. | M | Q37 (the same mechanism); PP-15 | `oak vet` and `oak build --profile strict` exit non-zero on `p01/thm.oak` naming `false_one`; `open` stays advisory unless `oak.mod` says otherwise | nobody |
| B8 | A command fit for CI | PE-10, CLI-08, CLI-09, MC-08, PP-03 to PP-06, PP-08, RL-6, SH-01, SH-02, SH-04 | PARTLY | Done: `--json` with `schema_version` 1 (`ce773156`), `--timeout` with status 124 and one-signal cancellation (#873, #911), fuel for the witness pass (#889). Left: the five lines below and F6. From other reports, my runs: a file with a package import is refused in file mode (`oak prove varint_laws/main.oak`: `import: unsupported module "varint"`, exit 2, where the directory proves, 7 decided; RL-6, CLI-08); `oak prove ./...` is `open ...: no such file or directory`, exit 2 (CLI-08); no `laws.oak` stands beside a library package (the law packages are `spec/oak/stdlib_*`; RL-6, S9). SH-02: without a C compiler the default prover stops with `no C compiler (cc, zig, clang) on PATH; use --emit-c …` and does not name `--solver go` (my run `pe13_nopath`). | M | PE Q4; TP Q7 | | `sam/prove-signal-fixture` (assigned): the two root tests of #873 are red on the tip because their slow fixture is fast since `211de423` |
| B8 / PE-10 | Structured output and exit statuses | `prove-engine` freeze risks | PARTLY | `--json` exists and the proving guide describes it (`docs/proving/01-theorems-and-verdicts.md`). Left: it is not in `125-verification.md` section 4; `refuted` and `open` share exit status 1; the text is not declared unstable; `--json` is refused with `--solver self`; a counterexample is parsed back out of the detail text (`prove/json.go` `ParseCounterexample`) and the command still decides by `strings.Contains(r.Detail, …)` (`prove_cmd.go:265`); a row has no rung, evidence, engine or reason field (SH-04, CLI-08, MC-08 ask for them). | M | PE Q4; TP Q7 for the words of the schema | `oak prove --json` documented in 125 section 4; `refuted` and `open` distinguishable by status; text declared unstable | nobody |
| B8 / PE-13 | The default prover needs no C compiler (CLI-09, SH-01) | `prove-engine` F16 | OPEN | The default solver is compiled from embedded source on first use. My run: no C compiler on `PATH` and an empty proof cache, `oak prove` exits 2. To build: the diagram engine reachable without a build (linked into `oak`, or a native solver the command finds beside itself and checks against a digest it embeds), and the Oak parser taking `import`. | L | PP Q7 | `PATH=/nonexistent oak prove` works; the Oak parser accepts `package` and `import` | nobody |
| B8 / PP-13 | A prebuilt solver in the release archive | `prover-performance` 7 | OPEN | The archive carries `solver.wasm` (`.github/scripts/build-release.sh:33`) for `--solver wasm`, which needs Node; no native solver. The cold build it would save is cheaper than it was: 52.1 G instructions and 604 MB for the first `oak prove` in an empty cache, against 217 to 231 G. | S once PE-13 says where the command looks | B8 / PE-13; the release pipeline (stream R, R4) | First `oak prove` after install under 1 s, no C compiler needed; `release.yml` qualifies it (SH-01) | nobody |
| B8 / PP-08 | The cross-check default | `prover-performance` 9 | DECISION | `--cross go` is still the default: every Oak verdict is replayed by Go, and an enumerated row is enumerated again by the Go interpreter. | S | PP Q2 | Default `oak prove spec/oak/protocols.oak` under 3 G instructions in `oak`; CI keeps the twin check | nobody |
| B8 / PE-14 | Counterexamples that can be replayed | `prove-engine` F15 | PARTLY | Done (#1056, #1105): signed values, floats in exact hexadecimal with NaN payloads, binders omitted. Left, from my run of the battery: a sum type prints its leaves (`s.Circle=0, s.Square=0, s.tag=0`); two spellings in one run (`x = -128` from the enumerator, `x=0` from the bit level); a theorem without parameters prints `counterexample ` and nothing; the trap kind is named only under `--solver sat`; no artifact (a `testing` case) is written. | M | B8 / PE-10 (typed values in the JSON) | Signed, float, sum and record values print as Oak literals; the trap kind is named; `oak prove --replay` writes a `testing` case that fails | nobody |
| B9 / PE-05 | A soundness corpus as a release gate (RL-21) | `prove-engine` F1 to F6, F14; road map B9 | PARTLY | Exists since `54119b81`: `TestSoundnessFalseTheoremBattery` (48 cases, in process, the Go ladder and a deferred path in which the solver's answer is stubbed to "declined") and `TestProverFiftyRunDeterminism` (the Go ladder, in process). The regression corpus has a `prove` lane (35 cases, default solver, nine false theorems). Both run in `ci.yml`'s `packages-rest` shard when a run completes. Left: the review's batteries are not committed. My run of all 25 files (230 rows) at the tip: `oak` and `go` 81 decided, 131 refuted, 18 open, row for row alike; `sat` 81, 133, 16; `self` 56, 100, 31 over 187 rows (two files hit a 300 s limit, two are outside the Oak parser's subset); in every mode the only `decided f_…` is `f_sdiv_shrinks`, which is true. Nothing runs them under `self`, `sat` or `wasm`, in both file forms, through the command; no repeat test in the default mode; `release.yml` does not depend on any of it; corrupted certificates are kernel tests (`lrat_twin_test.go`), not a corpus. | M | Q2 (the expected statuses); B3 / PE-15 for the repeat test | `spec/oak/unsound/*.oak`; a root test runs each file as a law file and as a package under `oak`, `go`, `self`, `sat` and `--cross none` and fails on any `decided` or `proved` row or exit 0 (PE-05); a 50-run determinism test (B9); corrupted certificates rejected by both kernels on every CI run (RL-21) | nobody; the prover session lists it as missing |
| B10 | Certificates for every settled row, one kernel with a Go twin, an evidence class per row, `--require certificate` | RL-7, SH-03, SH-04, SH-11, ISA-09; PE-12 | PARTLY | Exists: clause certificates (LRAT) checked by `internal/lrat` (Go) and `prove/solver/lrat.oak` (Oak), under `--solver sat` and inside `--solver self` only; SAT models checked by `prove/solver/model.oak`; replayable evidence for one theorem of a self-contained file (`--certify`, `--replay`: a scalar claim, an induction, a trace, a closure of reachable states; `currentEvidenceVersion` is 3 at the snapshot and 10 after #1176). Carrying no certificate on the default path: enumeration, the word level, diagrams, constant folds, exploration, and every native `proven`. Left: the lines below, down to `B10 / reachable`. SH-03 and SH-11 were not examined. | L | | | |
| B10 / SH-04 | An evidence class on every row and `--require certificate` | `selfhost-strategy` 5; road map B10 | OPEN | A `Result` carries `Status`, `Detail`, `Order` and `Nodes` (`prove/prove.go`), and the class is prose inside `Detail`. This comes first: it is the slot every certificate below reports into, and it makes the uncertified share a number. | M | TP Q7 | `oak prove --json` gives name, status, evidence and engine per row; `--require certificate` exits non-zero when a decided row is not certified; `prove_cmd.go` no longer calls `strings.Contains` on `Detail` | nobody |
| B10 / PE-12 | A certificate for a diagram verdict | `prove-engine` F11 | OPEN | The diagram rung decides most rows and its check is a second implementation (the Go replay with the same node count), not a certificate. To build: proof generation from diagram operations (a definition per node, clauses per apply step), and a definition rule in `internal/lrat`, in `lrat.oak` and in the soundness statement, since both kernels are RUP-only. The alternative, sending every diagram row through the clause engine and the SAT solver, fails on multipliers (the review's finding 2). | L | Q1 for the kernel's proof (C5) | Every bit-level `decided` has an LRAT certificate both checkers accept or is labelled `unchecked` (PE-12); flipping any byte of a stored certificate is rejected (RL-7) | nobody; the prover session calls it the critical path to G14 |
| X4 | The certificate rung on the default path when the diagram exceeds its budget | The prover session's proposal of 2026-12-01; TP-18's first criterion. Needed because it turns `open` rows into certified ones with code that exists | OPEN | The clause engine, the SAT solver and both checkers already run after the diagram gives up, under `--solver sat` and inside `--solver self`; the default stops at the diagram. My runs at the snapshot: `q4/bs_n4.oak` is 2 `open` by default and 2 `decided` under `--solver sat`, with certificates of 98,680 and 2,283,354 steps checked in Go and in Oak; over the battery `--solver sat` refutes `f_w_bij`, which the default leaves `open`. It does not help where the loop-exit check itself exceeds the node budget: `bsearch_thm.oak` is 3 `open` under `--solver sat` at the snapshot (the prover session reports `search4_hit` decided, 13,713 steps, once #1184's skeleton has discharged the exit check; not run here). To do: call the rung from the default path past the node budget, under the conflict budget, and report the class. Not known: its cost when it fails (the review measured 19 to 48 CPU-seconds to `open` per theorem, and the second certificate above is 2.3 million steps). | S to M | new 2 (the cost); F6 / PP-05 (one budget) | `q4/bs_n4.oak` decides without `--solver sat` (TP-18) | proposed by the prover session; nobody on it |
| X5 | A certificate, or a twin, for the word level and for `u128` | In neither list: both rungs are newer than the review. Needed for G14 | OPEN | The word level's verdict is `by word-level normalization` with no witness of the rewriting; `u128` rows come from one Go engine. To build: the normal forms of both sides and the rule sequence as a certificate, checked by a small equational checker in Oak with a Go twin; `u128` either lowered through the same terms or given the same treatment. | L | new 1; PP-02's "each rewrite rule has a checked statement" | Every row decided at the word level names a certificate the Oak checker accepted; a mutated certificate is rejected | nobody |
| B10 / enumeration | Evidence for an enumerated row and for a constant fold | RL-7 | OPEN | `all N cases` is checked today by a second enumeration (the Go interpreter repeats the Oak enumerator's work). Either that stays the evidence, with its class named, or the row moves under the diagram certificate. | M | PP Q2 | An enumerated row's class is `exhaustive` and names the two engines, or carries a certificate | nobody |
| B10 / PP-15 | A theorem certificate cache keyed on the normalized obligation | `prover-performance` gap | OPEN | `oak prove` keeps nothing between runs: every run decides everything again. To build: a store whose value is a certificate (or an enumeration receipt) re-checked on read, and a mode that only re-checks. | M | B10 / SH-04; the first certificate format of B10 / PE-12 | A second `oak prove` on an unchanged file spends under 5% of the first run's solver work; entries are re-checked on read; `oak prove --check-only spec/oak` runs no search (RL-7) | nobody |
| B10 / TP-17 | A proof manifest in the package archive | `types-as-proofs` F8, F6 | OPEN | `oak mod pack` writes no record of what was proved, and a client re-decides its dependency's theorems and laws under mangled names (`decided example_dcom_slib__bounded`, the evening verifier's note). The other half of the item, the verdict cache, is PP-15. | M | B10 / PP-15 | `oak mod pack` writes statement hashes, statuses and certificate digests; a client checks a dependency's certificates instead of re-solving; a second `oak prove` on an unchanged package under 100 ms | nobody |
| B7 / PP-07 | Cache hardening, the last clause | `prover-performance` 8 | PARTLY | Done with B7: the directories, the owner and mode checks, the content-hash key, fresh verification under `--verified`. Left: the verdict cache holds bare verdicts, and a plain `--native` build believes one its owner rewrote (my run `cli2_native_tampered`: `1 proven`, `1 of 1 verdicts from the verdict cache`, exit 0); `--verify-fresh` refuses and leaves the edited file in place; the caches have no size bound or eviction (N-04, `optimizer` W7); the foreign-owned-directory test needs a second account and nobody ran it (T16). | S beyond PP-15 | B10 / PP-15, B10 / native | Flipping any byte of a cache entry never yields `proven` or `decided`; a pre-created foreign-owned directory is refused | nobody |
| B10 / native | Certificates for native verdicts and a verdict record (RL-7's second half, ISA-09) | `replace-lean` F6; `replace-sail-isa` | OPEN | `prove/native_certificate.go` and `native_bitwise_certificate.go` check an LRAT certificate for a closed scalar body and say of themselves "audit-only" and "not wired to compiler verdict selection"; no code outside tests calls them. `oak build` has no verdict report flag. | L | stream A (A15) and stream F (F5) own the validator | Every `proven` body names a certificate the Oak kernel re-checks; one record per body with kind, method and size | nobody |
| B10 / reachable | A closure of reachable states checked by Oak | `prove/evidence.go` `checkClosure` | OPEN | The closure and trace evidence of `--certify` is replayed by Go through the interpreter. | M | stream D (D1 traces, D2 the engine) | | stream D |
| C1 / PP-01 | A word-level pre-pass in the decider | `prover-performance` 1 | PARTLY | Go: done (#888, `3173fbd0`). My run: all eight acceptance theorems are `decided … by word-level normalization`. Left: nothing of it is in `lower.oak` (X1); `125-verification.md` section 3 does not describe the rung (the guide `docs/proving/02` does); the instruction and node-count criteria were not measured. | M | new 1 | The five theorems of finding 1 plus `add8_64`, `addperm6_64`, `loop_sum_4096` decided with 0 nodes, in Go and in `lower.oak` | the prover session's queue, item 4, not started |
| C1 / PP-02 | A polynomial normal form for `*`, `/`, `%` | `prover-performance` 2 | PARTLY | Go: done. My run: `mul_full`, `mul_comm`, `mul_dist`, `mul_assoc`, `sq_diff`, `divmod`, `div_le` at 16, 32 and 64 bits, 19 files, all decided at the word level. Left: no rewrite rule has a checked statement (there is no Lean module for `asm/wordlevel.go` and no Oak twin); see X5. | M | X5 | Each rewrite rule has a checked statement | nobody |
| C1 / TP-06 | The decider takes Oak's own safe constructs | `types-as-proofs` F5 | PARTLY | Nine of the report's ten constructs decide at the snapshot. Verifier at `69d33c94`: eight. My run: `satadd.oak` is 10 of 10; `spec64_exact` (the `u128` local) is decided by the Go-only engine of `54119b81` (the prover session's input says "neither lowering"; the tree disagrees). Left: `bsearch_thm.oak`, three theorems `open` at the snapshot under the default and under `--solver sat`. #1184 (`483ac262`, after the snapshot) decides `in_range` under `--solver go`, `--solver sat` and the API, not under the default, where the Oak solver's "exceeded" is final; `hit_is_key` and `miss_is_absent` need X4 or TP-13. A row still leads with `parameter a: [4]u32 is not a finite scalar, enum, or record type; stated for Lean`. | M | X4; TP-13 | `q4/satadd.oak` 10 of 10; `q4/ring.oak` 6 of 6; `fifo_two`, `pick_total`, `first_is_min`, `cmp_*` decided; messages name source constructs | the skeleton's Oak twin, `sam/prove-oak-skeleton`, in its gate |
| TP-18 | The ladder falls through to the certificate rung; compiled enumeration to 2^32 | `types-as-proofs` F8 | PARTLY | Done by another route: the three-`u8` distributivity and the 16-bit commutativity theorems of `q4/mul.oak` decide at the word level (6 of 6, my run `tp_mul`). Left: `q4/bs_n4.oak` is `open` by default, which is X4; enumeration past `--cases` is PP-12. | S after X4 | X4 | `q4/bs_n4.oak` decides without `--solver sat`; the three-`u8` distributivity theorem decides in under 5 s | nobody |
| PP-12 | A compiled exhaustive rung up to 2^32 cases | `prover-performance` gap | PARTLY | Its three acceptance theorems decide at the word level. The compiled enumerator takes a raised bound: `--cases 16777216 --cross none` gives `decided c24: all 16777216 cases; enumerated in Oak` (my run `x_cases24_big`). Left: the default bound stays 65,536; with the default `--cross go` the Go interpreter repeats the enumeration; nothing runs in parallel; and the bound is `--cases`, which also caps the reachable states. | M | PP Q2 | `mul_full_16`, `sq_diff_16`, `divmod_16` decided in under 30 s on one core | nobody |
| C3 / TP-12 | Function contracts (`requires`, `ensures`) | `types-as-proofs` section 5, appendix E stage 2 | OPEN | Not started; no code reads a leading `assert` as a precondition either (F10). Stream C's file has the row C3; TP-12 to TP-16 are its P1 items. | L | Q1, Q3; A5 / TP-02, C1 / TP-06, L1 / TP-11 | Appendix E, stage 2: a constant call emits no check; a client theorem over a 200-line callee decides in the time of its contract; a strengthened precondition is a major change | nobody; the prover session lists C3 as missing |
| C3 / TP-13 | Loop invariants and variants, with inference | appendix E stage 3; the library session (every library theorem takes a fuel hypothesis) | OPEN | Not started. It is also what the two data rows of `bsearch_thm.oak` need if X4 does not reach them. | L | C3 / TP-12 | Appendix E, stage 3: `q4/bsearch.oak` with two clauses passes strict, `xs[mid]` is unchecked, and the range claim decides for every length | nobody |
| C3 / TP-14 | Record refinements and representation invariants | appendix E stage 4 | OPEN | Not started. A refined field is a hypothesis since #1086; a predicate over several fields cannot be written. | L | C1 / TP-06, C3 / TP-12 | Appendix E, stage 4: `Ring { head: 99, … }` is rejected or trapped; `fifo_two` decides with no `inv` hypothesis | nobody |
| C3 / TP-15 | Quantified view specifications | appendix E stage 5 | OPEN | Not started. A binder over `u32` makes `oak prove` reject the whole file under `OAK-T0000` (the evening verifier's note). | XL | C3 / TP-13 | Appendix E, stage 5: binary search completeness on sorted input for every length | nobody |
| C3 / TP-16 | Ghost state, lemmas, specification integers | appendix E stage 5 | OPEN | Not started. A theorem called from a theorem is inlined; nothing consumes a theorem as a fact. | L | B6 / TP-07; R12 (a name for the mathematical integer, with Q4) | Appendix E, stage 5: the `varint` round trip stated over the library without Lean | nobody |
| C3 / PE-16 | Native induction | `prove-engine` section 5 | OPEN | Bounded pieces exist: a data-dependent loop is unrolled to 4, 16 and 64 iterations with an exit obligation (#1110), and monotone counter loops decide in the Oak solver (`74be9bc2`). No stated invariant, no base and step for a loop. | XL | TP-13; Q1 | A loop with a stated invariant is decided by base and step obligations; `count_up(n) == n` decides | nobody |
| X2 | Trap freedom as a profile | `types-as-proofs` appendix E, stage 1, which has no work item; the library session's first structural gap (no theorem says a library function does not trap) | OPEN | Every trap obligation exists inside a theorem only. To build: a profile under which each trap obligation of a package is decided or admitted. | M | A5 / TP-02, C1 / TP-06, TP Q2 | `oak build --profile <level>` on a 500-line package reports each undecided trap with its location; `bytes` and `endian` pass | nobody |
| D2 / PP-10 | A compiled explicit-state explorer | `prover-performance` 5 | OPEN | Stream D's row. For this stream: `--cases` still means the enumeration product, the step values and the reachable-state cap at once (no `--max-states`). | L | stream D | Two-phase commit N=7 under 2 s and 100 MB on one core | stream D |
| D8 / PP-11 | Symbolic invariants: k-induction, then IC3, each query certified | `prover-performance` 5 | OPEN | Stream D's row. Depends here on F6 / PP-05 and on the certificate rung. | L | stream D; F6 / PP-05 | `agreement` for two-phase commit proved inductive for N=3..8 with three checked certificates each | stream D |
| F5 / PP-09 | Native validation cost | `prover-performance` 6 | NOT DETERMINED | See section 8. | L | stream F | SHA-256 probe: fresh native build under 20 G instructions | another session works in `asm/verify.go` |
| F6 / PP-05 | One deterministic step budget per theorem, an escalation schedule, reason codes | `prover-performance` 6, 10, 11 | OPEN | Each rung has its own count (section 2 lists them). There is no single budget, the Go ladder does not escalate (2,000,000 nodes per order from the start; the Oak shell grows its table fourfold from 4,096), the certificate rung is not on the default path (X4), and an `open` row carries prose (Go) or a bare number such as `reason 55` (Oak), not one of a closed set of codes. | M | X4; B10 / SH-04 for the reason field | For a fixed input the engine, counters and verdict are identical on any machine; every `open` row carries one of a closed set of reason codes | nobody |
| F6 / PP-06 | Counters in `--json`, a benchmark suite, a CI gate on counters (CIR-12, RL-20) | `prover-performance` appendix D | PARTLY | `--json` exists and carries `order` and `nodes`. Left: the other counters (cases, witness evaluations, conflicts, certificate steps, states); `benchmarks/prover/` and its baseline, which do not exist; the CI job; a test that holds the four numbers of G18. | M | B3 / PE-15 (a counter must repeat before it can be pinned); B10 / SH-04 | CI fails when a pinned counter grows or a status regresses without a baseline change in the same pull request | nobody; the prover session lists the G18 counters as missing |
| X3 | The editor's proof budget is a wall clock that produces a row | In neither list: `ce773156` is newer than the review. G18 says a time limit decides nothing | OPEN | The language server proves under `defaultProofBudget = 2 * time.Second` and reports an unfinished theorem as `open` with the detail `budget exceeded` (`prove/json.go:427`, `lsp/server/prover_lenses.go:45`). | S | PP Q5; stream T (T9) owns the server | An unfinished theorem is shown as pending, not as a verdict | nobody |
| PP-17 | The external-certificate configuration, official | `prover-performance` 2 | OPEN | `OAK_SAT_SOLVER` works (the specification's pilot used CaDiCaL) and no workflow sets it; it is not among the variables `oak env` documents. | S | PP Q4 | `OAK_SAT_SOLVER=cadical` documented and tested in CI on the corpus | nobody |
| L1 / TP-11 | Reserve clause positions and fact-bearing names | `types-as-proofs` R9 to R11 | OPEN | My runs: the probes c1 to c5, c7 and c15 are parse errors (`OAK-P1001` to `OAK-P1003`) and none says "reserved"; nothing pins that. A package may declare `assert` or `len` (`oak vet` exit 0), and since #1064 its own function is what a call means there (Q23). The hazard the report suspected is not live: with a user `assert` before `T[n]` the index stays checked and the program traps (exit 133). The list of trapping operations is not marked frozen. | S | Q23; stream L (L1) | The probes produce one "reserved for contracts" diagnostic; declaring `assert`, `len` or `static_assert` is an error; `20-types.md` lists the trapping operations as frozen | nobody |
| L10 / PE-11 | Stability rows for `theorem`, the statuses and `oak prove` | `prove-engine` freeze risks | OPEN | `STABILITY.md` has no such row ("invariant theorems" under protocols is the only mention). | S | TP Q7, TP Q8, PE Q4; B8 / PE-10 | The rows are merged; `--solver`, `--cross`, `--lean*` are marked unstable | stream L (L10) |
| L10 / TP-09 | Stability marks for refinements, quantifiers and laws; the `oak prove` contract | `types-as-proofs` F11, R8 | OPEN | No row for refinement types, bounded quantifiers or `laws` clauses (`reduce` with laws is "direction"). `oak prove --json` does emit one record per obligation. `oak help prove` marks no flag experimental. | S | as PE-11 | The rows exist; flags outside the promise print "experimental" in help | stream L (L10) |

## 4. Order

Three phases. Inside a phase the steps run in parallel unless a step names
the one it waits for. Releases are the road map's (section 5).

**Phase 1: G13 holds and is held (v0.2).**

1. Decisions that cost nothing to take and that five steps wait for: Q2
   (ratify), PE Q4 (exit statuses), TP F7 (the invariant kind word), Q37
   with TP Q2 (an undecided or refuted obligation), PE Q2 (purity).
2. B9 / PE-05, M. Commit the review's batteries and the red team's and
   `types-as-proofs`' false theorems as a corpus; one root test through the
   command in every mode and both file forms; make the release workflow
   depend on it. Waits for Q2 only. This is the step G13 lacks.
3. B3 / PE-15, S. A winner that does not read the clock in the default
   mode. Before the determinism half of step 2 and before any counter is
   pinned (step 12).
4. B6 / TP-07, S, after TP F7. B6 / TP-05 and B6 / TP-10, M each, after
   Q37: one mechanism (a refuted statement is an error where the owner
   says, an undecided law is a recorded assumption).
5. B8 / PE-10, M, after PE Q4: the exit statuses, `--json` in the
   specification and under `--solver self`; with it the imports of a single
   file, package patterns and the message without a C compiler.
6. B3's small ones: PE-04 (S, after PE Q2), PE-09 (S), TP-03 (M).
7. L1 / TP-11, S: the reservations, now, while they break nothing.
8. In flight and finishing here: the signal tests' fixture; the control
   skeleton's Oak twin (C1 / TP-06); then X4, S to M, which closes TP-18's
   first criterion and, behind the skeleton, the data rows of the binary
   search that the clause solver reaches.

**Phase 2: G14 and G18 (v0.3).**

9. B10 / SH-04, M, after TP Q7: the evidence class on every row, in the
   JSON, and `--require certificate`. First, because every later step
   reports into it and because it turns "how much is uncertified" into a
   count.
10. B10 / PE-12, L: certificates for diagram verdicts, with the definition
    rule in both kernels. Beside it: X5, L (the word level and `u128`);
    B10 / enumeration, M; X4 if phase 1 left it.
11. B10 / PP-15 and TP-17, M each, after 9 and the first certificate
    format of 10: the store that holds certificates, the re-check-only
    mode, the manifest in a package archive. It closes PP-07's last clause
    and makes steps 4 and 15 affordable.
12. F6 / PP-06 and F6 / PP-05, M each, after 3: counters in the JSON, the
    benchmark suite and its baseline, the CI job; one step budget and a
    closed set of reason codes.
13. B8 / PE-13 with PP-13, L then S: the solver in the archive (with
    stream R's pipeline). The cold number of G18 is not reachable while the
    first run compiles the solver.
14. B10 / native, L (with streams A and F), and B10 / reachable, M (with
    stream D): the two certificate classes whose producers other streams
    own.
15. PP-08, S, after 9 to 11 and PP Q2: certificates by default, the twin in
    CI. B5, S, and L10 / PE-11 and TP-09, S each, after TP Q7 and TP Q8.
    X3, S. PP-17, S. B4 / PE-06 after its decision. X1, L, alongside, in
    the shape new 1 decides. PP-12, M, if a 2^32 rung is still wanted once
    X4 and the word level are in.

**Phase 3: after this stream's gates; where it falls is Q1's answer (v0.4
or 1.x).** A5 / TP-02 (L; needs step 11 and G18) and X2 (M) after it.
TP-12 (L), then TP-13 (L), then TP-15 (XL); TP-14 (L) after TP-12; TP-16
(L) after B6 / TP-07; PE-16 (XL) with TP-13. D8 / PP-11 after step 12
(stream D).

**Critical path to G13:** Q2, then step 2 (with step 3 for its determinism
half). Every other clause of the gate holds at the snapshot in the four
modes run here, or is a decision (Q37).

**Critical path to G14:** TP Q7, step 9, step 10 (B10 / PE-12 and, beside
it, X5 and step 14: the gate says every settled row, so each of the three
can hold it alone), step 11, then the kernel's own proof as Q1 scopes it
(C5, stream C). X4 is the cheap move on this path: it certifies rows today's
default leaves `open`, with code that exists, and it does nothing for the
rows the diagram does decide, which are the bulk and are PE-12's. Nobody is
on PE-12, X5 or SH-04.

**Critical path to G18:** step 3, then step 12; step 13 for the cold
number; step 11 for "certificates alone"; stream D's engine (D2) for the
states number. The time limit and the cancellation the gate asks for exist.

**Totals of what is left, by size.** The lines of section 3 without the
five summary lines (B3, B4, B6, B8's own residue counted, B10) and without
the three groups named next: 16 S, 20 M, 6 L. The S are PE-15, PE-01,
PE-04, PE-09, PE-06, B5, TP-07, PP-13, PP-08, PP-07, TP-18, X3, PP-17,
TP-11, PE-11, TP-09. The M are TP-03, TP-05, TP-10, B8's residue (imports,
patterns, the message without a C compiler), PE-10, PE-14, PE-05, SH-04,
X4, enumeration evidence, PP-15, TP-17, the reachable-states check, PP-01,
PP-02, TP-06, PP-12, X2, PP-05, PP-06. The L are TP-02, X1, PE-13, PE-12,
X5, native certificates. Items of these reports that sit in other streams'
rows: C3 holds 4 L and 2 XL (TP-12, TP-13, TP-14, TP-16; TP-15, PE-16); D
holds 2 L (PP-10, PP-11); F5 holds 1 L (PP-09).

## 5. Decisions needed

Road map numbers first, then the reports' questions that have no number
(`PE Qn`, `PP Qn`, `TP Qn` are question n of section 8 of that report), then
three that came up tonight. "Rec." is one line.

| # | Question | Options | Blocks | Rec. |
| --- | --- | --- | --- | --- |
| Q1 | How much of the Lean replacement gates v1.0 | (a) C0 to C2 plus C4 for coverage, borrow admission, the lattice and extents; the rest of `spec/lean` a legacy check outside the evidence statement. (b) Delete `spec/lean` before 1.0, which adds C3 and C5 | Whether TP-12 to TP-16 and PE-16 (three L, one XL, one L, one XL) are before 1.0; whether the Oak LRAT kernel may rest on its Lean proof at 1.0 (B10, last step); whether `proved` and `--lean` exist at 1.0 (B5). The library session adds a case: about 40 Lean modules of library refinement proofs landed this week (the library session's input section 2) | (a); the kernel keeps its Lean proof at 1.0 and the evidence statement says so; `proved` and the `--lean` flags are marked direction. |
| Q2 (PE Q1) | Does a trap make a theorem false | Yes in every rung with an over-approximated trap `open` (what the tree does since #1043); or leave `10-syntax.md` section 3e's "a trap under any assignment of a binder is the quantifier's trap" (which made `q_sc32` `refuted`) | The expected statuses of the B9 corpus; the freeze of `theorem` (L10) | Ratify what the tree does and correct section 3e. Nothing to build. |
| Q3 (TP Q1) | Is a theorem callable code | Yes for today's fragment, with a specification context for forms that cannot run; or erase theorems from executables | The design of TP-12 to TP-16 (ghost and specification forms); whether a theorem of another package may be called outside tests (`types-as-proofs` R6); theorems are in the binary today (`nm`, F9) | Yes, with a specification context; restrict cross-package calls to tests and theorems. |
| Q37 | A law the prover refutes | The road map's: a law is an assumption until decided; strict and `--verified` count an undecided law as a recorded assumption and do not rewrite by it; a refuted law is an error in every profile. Or keep "the author's claim" | TP-05, TP-10 (the same mechanism for a refuted theorem), B6. It puts a prover run in a strict build, so it needs PP-15 and G18 | The road map's. |
| Q22 | May `oak prove` decide a theorem about a program `oak build` refuses | Keep and say so with the verdict; or refuse to prove what does not build | G10's "a verdict names the source body it judged"; B4 | Keep; print one line when the program does not build. |
| PE Q2 | May a theorem read or write package state | Reject in the checker (`OAK-V…`); or treat the state as an extra input; today both rows are `open` and nothing is rejected (`pe04_o_state`) | B3 "theorems are pure" | Reject writes and reads of mutable state in 1.0; relaxing later is compatible. |
| PE Q4, DH-09 | Can CI tell false from unknown | Split the exit status (1 refuted, 3 open, 2 usage); or keep 1 for both and point to `--json` | B8; the command-line contract test of stream T (T1) | Split, before T1 pins the statuses. |
| PE Q5, PP Q1 | Is the decided set monotone across 1.x | Yes for a pinned corpus; or no promise | The gate of PP-06 (a status regression fails CI); budgets in `oak.mod` | Yes; the benchmark baseline of PP-06 is the pinned corpus. |
| PP Q2 | Does the Go twin's cross-check stay on by default (PP-08) | `--cross go` (today); or certificates by default and the twin in CI | G18's cold number; B10's design | Keep it until every decided class has a checked certificate, then default to certificates. |
| PP Q4 | Are an external solver's certificates acceptable in the native story (PP-17) | Yes, the kernel is native and search is untrusted; or only the Oak solver | PP-17; the size of certificates a user may bring | Yes; document `OAK_SAT_SOLVER` and test it in CI. |
| PP Q5 | Budget units | Counts decide a verdict and the clock only aborts (what `--timeout` does); three exceptions exist today: an external solver's 5 minutes (`prove/sat.go:52`), Lean's own limits, and the language server's 2 s after which a row is `open … budget exceeded` (`lsp/server/prover_lenses.go:45`) | G18's first sentence | Ratify; the editor shows "pending", not `open`. |
| TP Q2 | What happens to an obligation the prover cannot decide | One rule: the default build keeps a run-time check, strict and `--verified` reject, `admit` in `oak.mod` records the exception | TP-02 (A5), TP-05, TP-10, a trap-freedom profile | Adopt; Q37 is its instance for laws. |
| TP Q3 | Is a fixed-size instance evidence at 1.0 | Yes, labelled (`decided for N=16`); or only general statements | The evidence classes of B10; the library's law files (S9) | Yes, labelled. |
| TP Q7, RL-1 | The status words once Lean is off the path | The report's five (`decided`, `proved` for an inductive argument whose steps were decided, `checked`, `admitted`, `open`); or today's four with `proved` meaning Lean | B5; the second version of the `--json` schema (B10's evidence class); the stability rows (PE-11, TP-09) | Decide together with the JSON schema; take the five words. |
| TP Q8, SH-05 | Does the 1.x promise cover `--solver`, `--cross`, `--cnf`, `--conflicts` | No, promise `oak prove [dir\|file]`, `--json`, `--timeout`, `--cases` and the exit statuses; or freeze the engine names | PE-11, TP-09 (L10); help text | No; mark the rest experimental in `oak help prove`. |
| TP F7 (R1) | How an invariant is declared | A kind word, `name: invariant (s: XState, d: XData) { … }` (the prover session's spelling) or `name: invariant Ring (s, d) { … }` (the report's); or keep the reading by parameter types | TP-07; a theorem used as a fact (TP-16); the freeze of theorem semantics | A kind word, corpus migrated now. |
| PP Q7 | How the solver reaches a user | A prebuilt native solver per tier-1 target in the archive; the engine linked into `oak`; built at `oak install`; until then a fallback to `--solver go` with a notice (SH-02) | PE-13, PP-13, the cold number of G18 | Ship it in the archive (the release already builds `solver.wasm`); fall back to the Go ladder meanwhile. |
| PE Q3 | Is `proved` (Lean) part of what 1.0 promises | No: `--lean` stays experimental and a `proved` row is not success by default; or yes | B5; it follows Q1 | No. Today a `proved` row exits 0, and it is awarded only to a total source with allowed axioms. |
| PE Q6 | Which engine is the reference | One term language with one evaluator, the certificate checker as the kernel, every rung producing evidence that kernel replays; or the interpreter, which the specification names today | B4; G10 (stream A); it is the road map's Q16 | Q16's: name one executable semantics. For this stream that is the terms the certificates are about. |
| PP Q3 | How much nonlinear arithmetic 1.0 promises | Ring identities at any width and constant multipliers and divisors, everything else best effort with a reason code; or no statement | The pinned corpus of PE Q5; the proving guide's table | The report's. Both classes decide today at the word level; write it into `125-verification.md`. |
| PP Q6 | Protocol checking at 1.0: bounded reachability only, or induction too | Compiled explicit-state search at 1.0 and k-induction after; or both before | PP-10, PP-11 | Stream D's to answer; the report recommends search at 1.0. |
| TP Q4 | Does `laws { associative }` stay the spelling of the floating-point regrouping permission | A word of its own for the permission and `laws` for claims the prover must decide; or keep one word | TP-05: under Q37 a refuted law is an error, and floating-point `+` declared associative is refutable | Its own word; decide it with Q37. |
| TP Q5, TP Q6 | Unsigned-only index types; a name for the mathematical integer and the fate of `int` | They are the road map's Q4 (stream L) | TP-02 (one quantifier fewer per index obligation); TP-16 | Nothing in phases 1 and 2 waits for them. |
| TP Q9 | May `api.json` change before 1.0 | Answered by events: the snapshot gained predicates, theorems, laws and measured ranges (`df7ab43f`, `e548d423`) | | Left for stream T (T4): a format version; the snapshot's `version` field is the package's. |
| new 1 | For a rung that exists only in Go (word level, control skeleton, `u128`, checked forms, constant tables), is the Oak deliverable a second implementation or the checker of a certificate the Go rung emits | Twin (the prover session's queue, item 4); or certificate and checker | PP-01, PP-02, B10; the order of the prover session's queue | Certificate and checker for the word level and `u128`, since G14 needs them whatever the twin does; twins only where Oak is the producer on the default path. |
| new 2 | Run the certificate rung on the default path when the diagram exceeds its budget (the prover session's proposal) | Always; behind a setting in `oak.mod`; never (today, `--solver sat` and `self` only) | TP-18; rows the default leaves `open` that are already certifiable (`search4_hit`); time to `open` | Yes, under the conflict budget, once the cost over the corpus is known in conflicts and steps (the review measured 19 to 48 CPU-seconds to `open` per failing theorem). |
| new 3 | A `concurrent` check that reads an operation's NaN: fail or warn (the prover session's) | Fail as `oak prove` does; warn | The model checker's sites that evaluate untracked; stream D | Fail. |

## 6. Risks and unknowns

- **The uncertified part of a default `decided` grew this week.** Speed came
  from rungs that have one implementation and no certificate: the word-level
  layer (`asm/wordlevel.go`, Go only, no statement per rewrite rule; it now
  decides every ring, division and reflexivity probe of the performance
  report) and a separate `u128` engine (`prove/u128_word.go`, `u128_bits.go`,
  `u128_bdd.go`, 4,935 lines pushed directly as `54119b81`, with its own
  lowering, word level and diagrams, no Oak twin and no cross-check: the row
  reads `at the bit level (48574 BDD nodes)` and nothing after it). The
  hypothesis propagation of `3173fbd0` runs before the problems are exported
  to the Oak solver and to the clause engine, so the twin and the certificate
  rung both start from terms Go already rewrote. Every such rung is one more
  certificate format G14 owes.
- **Lowerings are diverging, not converging** (B4). At the review there were
  two (Go `asm`, Oak `lower.oak`). There are four readers of a theorem now:
  those two, the `u128` lowering, and the scalar reader behind `--certify`
  (`asm.CheckedScalarTranslation`). The Oak one lacks what the Go one gained
  (word level, checked forms, constant tables, `where` types, non-literal
  globals).
- **BDD certificates touch the proved kernel.** Both kernels are RUP-only
  (`prove/solver/lrat.oak:17`: RAT hints "cannot be encoded and are
  refused"). Proof generation from diagram operations needs a definition
  rule in both and in the soundness statement, and the Oak kernel's proof is
  a Lean development (36 `LRAT*` modules in `spec/lean/Oak`) that Q1 may or
  may not keep. Proof size is proportional to
  apply steps, not to nodes, which bears on "certificates alone in 10 s".
- **Nothing holds G18's numbers.** There is no `benchmarks/prover/`, no
  counter baseline and no CI job on prover effort; `--json` carries `nodes`
  and `order` only. The numbers cannot be measured on this machine tonight
  (load 25 to 230 during these runs). The cold figure includes compiling the
  solver unless it ships built: the first `oak prove` in an empty cache cost
  52.1 G instructions here (217 to 231 G at the review), nearly all of it the
  solver's build.
- **The reported effort is not reproducible in the default mode.** One
  solver process per variable order, first answer wins
  (`oaksolver.go:532`). The evening verifier saw 31,693 and then 40,158
  nodes for one theorem; my five runs of the same file gave three different
  outputs. The 50-run determinism test added in `54119b81` runs the Go
  ladder in process and would not see this.
- **`--solver wasm` has never been re-run** by a verifier or by me (no WASI
  runtime in these runs). The release archive ships `solver.wasm` and the
  release script proves two theorems with it.
- **Velocity.** 110 commits touched the prover's paths between the review's
  snapshot (`6152059b`) and this one, several of them direct pushes of
  thousands of lines; two
  root tests of `oak prove` are red on the tip; `TestOakShellAgreesNative`
  does not finish in its CI lane. The soundness battery runs in `ci.yml`
  when a run completes, and the release workflow does not depend on it.
- **Obligations on the build path** (TP-02, Q37, TP-10) need a proof cache
  that does not exist (PP-15, TP-17) and G18 first; the road map's risk
  "Obligations on every build" stands unchanged.
- **What the prover cannot yet say of library code**
  (the library session's input section 4): no theorem states that a
  library function does not trap (the extraction reads a default where the
  compiled code traps); every library theorem takes a fuel hypothesis; the
  extractor fails closed on atomics. The first is a profile the
  `types-as-proofs` report describes (appendix E, stage 1) and that has no
  work item; the second is TP-13; the third is stream D's.
- **Not examined here**, each another report's item inside a B row: ISA-04
  (one lowering for `oak prove` and the unit verifier), SH-03 and SH-11
  (the certificate record's capacity and the rung's time), DS-06 (the Lean
  statement of a looping theorem), N-05 and ISA-09 (a verdict record for
  builds; `oak build` has no `--verdicts` flag).

## 7. Done since the review

"Verifier" is the table of 2026-11-30 evening at `69d33c94`
(`reverify-2026-11-30-evening/verify-prover-tooling.md`, `verify-language.md`,
`verify-redteam.md`). "My run" is a run of the reviewer's probe with the
compiler of `98c4b0fb3`; the log is `prover-work/out/<name>.log`.

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| B1 | One trap semantics in every rung | #835, #837, #845, #855, #1043, #1059 | Verifier: `prove-engine` F2, F4, `cli-dx` 1, `compiler-pipeline` F2 and `redteam-arith-types` 7 FIXED in every mode run; F3 (Lean) FIXED with Lean 4.33.1. My run: the five theorems of PE-02 give the same row under `oak`, `go`, `self`, `sat`, as a law file and as a package (`pe02_*`). The row's ratification is Q2 (section 5). Two things are weaker than the row's words and sound: a quantifier body whose trap its own guards do not exclude is `open` in both lowerings (the Oak one gives reason 55), not evaluated under every binder; and a witness that dies of a signal is an error (exit 2), not a refutation. The trap kind is not named (B8 / PE-14). `--solver wasm` was not run. |
| B2 | One data model for every command (TS-03) | `ffa06553`, #904 | Verifier: `type-system` F3 FIXED on every lane it ran. `prove/data_model_test.go`. |
| B7 | Caches: owner-checked root, content-hash keys, `--verified` fresh, private staging | #849, #850, #1100, `98020e383` | Verifier: `cli-dx` 3 FIXED; `cli-dx` 2, `native-arm64` F3 and `optimizer` F6 were PARTLY at `69d33c94` because a verdict file its owner rewrote was believed by `--verified`. `98020e383` landed after that run. My run: after `"kind":0` to `1` in both `.verdict` files, `oak build --native --verified` prints `0 of 2 verdicts from the verdict cache` and refuses, exit 1 (`cli2_verified_tampered`). `compiler/native_bodies.go:101` passes no cache directory under `--verified`; `compiler/verdict_cache.go` keys on the SHA-256 of the compiler executable. What the items ask beyond the row is in section 3: B7 / PP-07, B10 / PP-15, B10 / TP-17. |
| PE-02 | One trap semantics in every rung | as B1 | My run, eight logs `pe02_{law,pkg}_{oak,go,self,sat}`: `f_shift_var`, `f_div_any`, `f_arr_oob` refuted; `q_fa_shift8`, `q_sc32` open; identical in all eight. |
| PE-03 | Oak enumeration and trap roots under a binder | #835 | Verifier: `prove-engine` F4 FIXED (`open`, reason 55 under `self`). My run of the battery: `f_q_trap` is `open` under `oak` and `go`. The Oak lowering refuses such bodies; it does not evaluate them. No refuted case was added to `spec/oak/quantifiers.oak`; `prove/quantifier_traps_test.go` holds the Go side. |
| PE-07 | `proved` means what `decided` means | #835 (`22df3437`), `3173fbd0c` | Verifier: `prove-engine` F3 FIXED: a proof that depends on a `bv_decide` axiom is `open`, a theorem whose source totality is not established is `open`, a total control is `proved`; `--lean-binary /usr/bin/true` gives `open`. My run at the tip with Lean 4.33.1 passed by path: `l3.oak` 5 `open`, exit 1 (`lean_l3`); of four controls, an index and a shift are `open` with "source totality … was not established", `len(xs) == len(xs)` is `proved`, a false one is `open` (`lean_ctl`). `125-verification.md` section 4 states the axiom rule. |
| PE-08 | Caches out of the temporary directory | #849, `98020e383` | As B7. |
| PP-03 | Fuel for the witness pass | #889 (`a82e3b37`), `211de423` | My run: `q2b_32` 764 nodes, `q3_32` 2,579, `q2w_32` 3,036, `q3w_32` 11,407, all decided (`pp03_*`); `spec/oak/quantifiers.oak` 9 decided with 1.20 G instructions in the `oak` process. `asm/theorem.go:618`: 8,192 quantifier-body evaluations per witness pass. |
| PP-04 | Cancellation and a time limit | #873, #911, #1058 | Verifier: `cli-dx` 6 FIXED (ten scenarios, one signal each, no orphan). My runs: one SIGTERM to `oak prove --solver sat bs_n4.oak` 25 s into its run: exit 143 after 0.03 s, one solver process before and none a second later, no row printed, the private temporary directory empty; SIGINT the same with 130 (`sig.txt`); `--timeout` expired twice in other runs, exit 124 with one line on standard error. Its two root tests (`TestProveEndsTheSolverOnASignal`, `TestProveTimeout`) are red on the tip since `211de423` because their slow fixture stopped being slow; see In flight in section 3, row B8. |
| PP-14 | The generalization walk | #858 (`630bf384`) | A closed type returns before the environment is walked; a counter (`generalizationWalks`) is held by a test. `perf2/report.md` (the performance reviewer's second measurement at this commit) attributes half of the front end's drop to it. The item's own criterion (the solver package type-checks in 2 s) was not timed. |
| PP-16 | Lazy standard-library flattening | `73e74e6f` | `perf2/report.md`: `oak version` 1,827 M to 110 M instructions (criterion: under 200 M). |
| TP-01 | Bound arithmetic without wrap | #835 | Verifier: `types-as-proofs` F1 FIXED (133 on the C lane and with `--native`; `--verified` refuses). Held by two cases of the regression corpus (`regressions/cases/types-as-proofs/f01-*`). The unit test the item names (`<=` and `>=` at the largest `int64`, both operand orders) was not found under that description. |
| TP-04 | `static_assert` evaluated by Oak | #886, #1046 | Verifier: `types-as-proofs` F3 and `redteam-arith-types` 9 FIXED on every lane (`OAK-R0302`). |
| TP-08 | Specification facts in the API snapshot | `df7ab43f`, `e548d423` | Verifier: `types-as-proofs` F6 FIXED: predicate, refined result, theorem (kind `theorem`), `forbids`, measured range and laws are in the snapshot; widening or dropping one is `major`. Not run: `oak mod pack`. |

## 8. Not determined

- **PP-09, the cost of native validation** (F5). Not run: the brief rules
  out a native validation that may take gigabytes, and the item's criteria
  are the SHA-256 probe (107 G instructions at the review), two bodies of
  the solver and the solver's whole build. What is known: `211de423` added
  call summaries that take a pure callee as an uninterpreted application
  first; the performance reviewer's second measurement at this commit
  (`scratchpad/perf2/report.md`) built four small kernels natively and
  found validation "about what it was for these bodies". Another session is
  working in `asm/verify.go`.
- **`--solver wasm`** for B1 and B9. Not run by any verifier and not by me:
  it needs Node with WASI and the `solver.wasm` built beside the compiler.
- **The four numbers of G18.** No wall-clock measurement was made (load 25
  to 230). Instruction counts were taken for two runs only (section 2).
- **Three runs that ended at a time limit, so their rows were not seen.**
  `--solver self` on `loop_sum_64.oak` (280 s) and on the battery's
  `i_loops.oak` and `k_sat.oak` (300 s each): exit 124, no row. The two
  battery files end under the default, `go` and `sat`; `loop_sum_64.oak`
  decides under the default.
- **Criteria of done items that are times or profiles**, not measured:
  PP-01 (under 0.05 G instructions above the floor; node counts of the
  existing corpus unchanged), PP-14 (the solver package type-checks in
  2 s), PP-13's 1 s, TP-17's 100 ms, TP-18's 5 s.
- **Other reports' items inside the B rows that were not examined**: ISA-04
  (B4), DS-06 and N-05 (B5), SH-03 and SH-11 (B10). ISA-09 and N-05 were
  checked only as far as this: `oak build` has no flag that writes a
  verdict record.
- **TP-08's `oak mod pack` and the bump commands.** The verifier ran
  `oak mod api` and `oak mod diff`; neither it nor I ran the others.
- **CIR-11's own criterion** (20 runs of every `spec/oak` file). I ran one
  file five times in the default mode and three times under `--solver go`
  (section 2); the whole corpus was not repeated.
- **What landed after the snapshot.** #1176 (certified scalar arithmetic,
  evidence version 10), #1174, #1173, #1172 and #1184 (the control
  skeleton, `483ac262d`) are on `specification` now and were not run. The
  rows they touch say so in "In flight" or in the text.
