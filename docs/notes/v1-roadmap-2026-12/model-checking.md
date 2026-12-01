# Model checking (workstream D, gate G16): what remains

Inventory at `specification` @ `98c4b0fb3` (the copy in `perf2/snapshot`), written
2026-12-01. Sources: the road map's rows D1 to D8 and gate G16, the 25 work items MC-01
to MC-25 and nine open questions of the report `replace-tla-modelcheck` (the brief says 26
items; `synth/ALL-WORK-ITEMS.md` and the report both hold 25), and four items that are in
neither and that the gate now needs (section 3, D9 to D12). Evidence is a file and line in
the snapshot, a commit, a verifier's row, or one run of `oak-perf2` on a reviewer's probe.

## 1. Finish line

**G16, in the road map's words:** "Safety, liveness under fairness, deadlock and
reachability are checked natively with replayable counterexample traces. TLC, Apalache and
Stateright are not run by any workflow."

Made checkable:

| Clause | Holds when |
| --- | --- |
| Safety, natively | Every invariant theorem of a declared protocol is `decided`, `refuted` or `open` by `oak prove` with no external tool; `decided` carries evidence that a second procedure re-checks (workstream B's gate G14 sets the kind of evidence). |
| Liveness under fairness | Every `eventually` entry is decided or refuted under the declared weak and strong fairness, **including fairness per thread or per pair of replicas**, the form the liveness properties of `spec/tla/sync` and `spec/tla/crdt` assume (`\A t \in Threads : WF_vars(Run(t))`, `SyncMutex.tla:154`). |
| Deadlock | A reachable state with no enabled step is a reported row unless the declaration names it terminal. |
| Reachability | A declaration can state that a state or predicate is reachable; the row passes with a witness, and the command exits 0 on a healthy model. |
| Replayable traces | Every refutation (safety, deadlock, liveness lasso) and every reachability witness is written as an artifact that `oak test --replay` runs through the compiled projection, on the C lane and the native lane. |
| No external checker in a workflow | A test over `.github/workflows/` and the scripts they call finds no `tla2tools`, `tlc2.TLC`, `apalache`, `setup-java`, or `cargo` in `spec/stateright`. `spec/stateright` is deleted. No file under `stdlib/`, `docs/spec/` or `STATUS.md` cites a TLC, Apalache or Stateright run as the evidence for a claim. |

Two clauses of other gates belong to this stream's engine and are counted on its path:
G18's "1 million protocol states per second" with a deterministic budget, and the v1
evidence statement's "no claim rests on an external prover, model checker or
instruction-set model" (road map section 1).

**Releases** (road map section 5): D1 to D6 are in v0.3 ("the native proof core"); D7,
with G16, is in v0.4 ("the replacements"). D8 is in no release row.

**Explicitly after v1.0** (this file's reading, each a decision in section 5 where the road
map is silent):

- D8 as a whole: bounded checking with k-induction, IC3/PDR, symmetry reduction
  (MC-15, MC-16, MC-20). What replaces the two Apalache jobs (section 4.2, steps 4 and
  6) is not in D8: it is the inductive step taking the invariants Apalache checks today.
- Disk-backed state sets, an explorer UI. Parallel search is named in the road map's D2
  row (from PP-10) while every acceptance figure for D2 is single-core; this file puts it
  after v1.0 and asks in section 5 (decision 8).
- Protocol parameters, nondeterministic `init`, a wildcard source state (MC-24). Until
  then a port is written once per size, as the review's ports were.
- A reachable-set certificate checked by the Oak kernel through LRAT (the "later" column
  of the report's trust table). The explicit closure certificate that exists today is
  the v1.0 form (section 2).
- General temporal formulas beyond `<>P` and `P ~> Q`; refinement between two protocols;
  composition.
- Tamarin: stays external and pinned (`crypto.yml`); `oak protocol --tamarin` stays
  specified only. Not in the owner's replacement list.
- The downstream TLA+ corpus in `SCKelemen/os`, unless decision 6 claims part of it.

## 2. Where it stands at `98c4b0fb3`

The native checker is sounder than at the review, it has no compiled engine and no new
measurement of its speed, and the external checkers it is to replace have grown. The two unsound verdicts the review found are fixed
and held by tests (MC-01, MC-02). A refuted invariant now carries a shortest path of
action ranks that is replayed from the initializers before it is reported, `oak prove
--json` carries it, and `oak prove --certify` writes evidence a replay re-checks without
search: an inductive proof with LRAT, a violating path, or a discovery tree of the whole
reachable set (#1092, `prove/evidence.go`, `prove/protocol_trace.go`). Liveness, deadlock,
reachability, the state limit, the TLA+ export, the protocol chapter and the Stateright
pilot are as they were. No compiled engine exists; the prover session lists it under
"missing, with nobody on it" (the prover session's input section 4). Meanwhile five library
changes of 2026-11-29 (#891, #895, #987, #997, #1004) added 28 hand-written TLA+ modules
(2,716 lines) under `spec/tla/` and two workflow jobs that run TLC and Apalache on them.
Apalache ran in no workflow at the review. Both chapters say why Oak protocols were not
used: "a declaration has one control state and a fixed-size data record, its fairness is
per step name rather than per thread" (`spec/tla/sync/README.md`), and "these machines need
per-replica vectors, sets of messages, and fairness" (`docs/spec/106-crdt.md` section 10).
Those are findings F7 and section 5.2 of the report, now with a cost.

Separately, two native explorers arrived in the test runner: `concurrent` tests, which run
real thread bodies under every schedule and weak-memory read within two bounds
(`modelcheck/`, #980, #992, #1007, #1073), and a library odometer for exhaustive
schedules (`testing/simulation`, `Explore`, #896), with linearizability and consistency
checkers (#896, #906, #976).

**Counts.** D1 to D8 group the report's items and are not counted twice.

| | Listed | Done | Partly | Open | Decision | Obsolete | Not determined |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Work items MC-01 to MC-25 | 25 | 2 | 8 | 14 | 1 | 0 | 0 |
| Items in neither list (D9 to D12) | 4 | 0 | 0 | 3 | 1 | 0 | 0 |
| Open questions of the report | 9 | 0 | 0 | 0 | 8 | 1 | 0 |
| **Total** | **38** | **2** | **8** | **17** | **10** | **1** | **0** |

**Gates.** G16 is not met: safety and two forms of liveness are native, paths exist for
safety only, deadlock and reachability have no form, and five workflow jobs run an
external checker where three did at the review. G18's protocol clause is not met and was
not measured at the tip.

**G16, clause by clause.**

| Property class | State | Evidence |
| --- | --- | --- |
| Safety | Native. Three rungs: induction at the bit level (now through refined payloads: `agreement__step` of the two-phase commit golden is decided, `golden/quint/two_phase_commit.oak:23`), exploration of all reachable states in the Go interpreter, and the same in Oak for protocols without payloads. Re-checkable evidence exists per theorem on request (`--certify`), not on every row. | `prove/liveness.go`, `prove/evidence.go:225-300`; verifier rows F1, F2 `FIXED` |
| Liveness under fairness | Native for `eventually T` and `eventually P -> T` under `fair` and `strongly fair` on a step name. No fairness per thread, no lasso, no evidence kind, no differential test of the search. | `prove/liveness.go:179-186` (the row is a start state and a set); `ast/ast.go:2161` (`ProtocolFairness` is a step and a flag) |
| Deadlock | Absent. | `ast/ast.go:2057-2079`: no entry; no row in `prove/` |
| Reachability | Absent as a form. A witness can be had as a refuted negated invariant, which now prints a replayed path, and the command exits 1. | my run: `racy_lock.oak`, `replayed action ranks [0 3 1 4]`, exit 1 |
| Replayable counterexample traces | Partly, for safety only. The path is step ranks, replayed in the interpreter before the row is reported and again by `oak prove --certify NAME --replay`. It is not an artifact `oak test --replay` runs, it names no step, and it is not run on a compiled lane. | `prove/protocol_trace.go:12-66`; `125-verification.md` section 2a and "Replayable safety evidence" |
| No workflow runs TLC, Apalache or Stateright | Further away than at the review. TLC: `ci.yml:55-62,87` (unpinned `releases/latest`), `stdlib.yml` jobs `sync-models` and `crdt-tla`, `verification-poc.yml:205`. Apalache: both `stdlib.yml` jobs (0.63.0 and 0.47.2). Stateright: `model-check.yml`. `tools/` and `.github/scripts/` call none. | grep of `.github/workflows/` in the snapshot |

**Specifications under `spec/` that exist only in TLA+** (no Oak `protocol` beside them):

| Directory | Modules | What TLC or Apalache establishes | Largest instance | Run by |
| --- | --- | --- | --- | --- |
| `spec/tla/sync` | 6 (`SyncMutex`, `SyncSemaphore`, `SyncRwMutex`, `SyncOnce`, `SyncWaitGroup`, `SyncEvent`), 1,269 lines, 18 configurations | Safety; liveness under weak fairness of each thread's steps; four properties shown not to hold, with a lasso; one action property; `IndInv` by Apalache at N = 2, 3, 4; 21 mutations refuted | 36,551 states (`SyncSemaphore`, N = 4) | `stdlib.yml` `sync-models` |
| `spec/tla/crdt` | 20, 1,200 lines | Safety and convergence of the replication protocols over a lossy, duplicating, reordering network; `IndInv` by Apalache for `CausalContext` and `Hlc`; a mutation test | 206,656 states in the CI run (`check.sh quick`, 14 instances); 18,819,926 in the full run (both `CSOrSet`; the full one took TLC 687 s) | `stdlib.yml` `crdt-tla` |
| `spec/tla/uuid` | 1 (`SharedV7`) | Safety of the shared version 7 generator; two seeded races refuted | 230,862 states | by hand ("not wired into CI") |
| `spec/tla/filters` | 1 (`ConcurrentBloom`) | Safety of the concurrent Bloom insert; two seeded races refuted | 153,614 states | by hand |

Claims that rest on them: `stdlib/VERIFICATION.md` rows for `probabilistic/filters`,
`crdt`, `uuidshared` and `sync` and its section "Sync: three layers of model evidence";
`docs/spec/106-crdt.md` section 10; `stdlib/README.md:397,2376,3534`;
`docs/spec/95-extraction.md:1045,1492`. The library session's
input says of these packages: "proved as hand models or in TLA+ only; no liveness; memory
orderings unmodeled" (the library session's input section 4). `spec/stateright` is a
Rust model with no Oak twin in the tree; the review's port of it is in
`probes/replace-tla-modelcheck/p11/`. The generated modules the six `ci.yml` tests check
have Oak sources by construction.

**G18's protocol clause** (1 million states per second): 5,000 to 11,000 at the review.
The Go explorer was tuned once since (`aa8283bac`: fewer copies, steps filtered by control
state, binary state keys) and not measured after; the prover session still quotes the
review's figure. The Oak explorer holds at most 65,536 states
(`prove/solver/explore.oak:864`), whatever `--cases` says.

## 3. Remaining work

One row per item that is not DONE or OBSOLETE, in the order of section 4. A road-map row
that groups items with different states is split (D2a, D2b, D2c). The eight questions in
state DECISION are in section 5 with what each blocks. Probe names are files under
`R/probes/replace-tla-modelcheck/`. "prover.md",
"tools" and "performance" in the Depends column name another stream's file; the
dependency is named and not designed here.

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| D10 | A rule and a check against new external model checking | Neither list. Needed because two workflow jobs and 28 TLA+ modules were added on 2026-11-29, the day after the direction was set, and each one moves G16 away | OPEN | A test over `.github/workflows/` and `spec/tla/` with an allow-list of today's entries; the rule beside C0's "no new Lean without a native twin" | S | decision 2 | The test fails on a new `tla2tools`, `apalache` or `stateright` line and on a `.tla` file outside the list; the list is empty at G16 | |
| D7b | TLC in `ci.yml`: pin and require, then remove | MC-13; RH-05 names the same line | OPEN | (1) `ci.yml:62` still fetches `releases/latest`; the vendored jar and its digest are what `spec/tla/crdt/lib.sh:10-11` already checks. The six tests still skip without a jar (no `OAK_REQUIRE_TLC` in the tree). (2) After D3b, the six TLC blocks and `setup-java` leave `ci.yml` | S, then M | (2): D3b, D2b | (1) No `releases/latest` in a workflow, and a missing jar fails the six tests. (2) No `java` in `ci.yml` | |
| MC-21 | A differential test of the fair-cycle search | MC-21 | OPEN | No test compares the search with a brute-force lasso enumeration; "strongly fair" occurs in two Go test files. The Go search and its Oak twin both need it | S | | `TestFairTrapAgainstBruteForce`: 10,000 random graphs of at most eight states with random weak and strong step sets agree | |
| D2c | A state limit separate from `--cases`; one exploration per protocol | MC-14 | OPEN | `--cases` is still the only bound (`oak help prove`); invariants and liveness still explore separately (`prove/liveness.go:133`, `:1193`); the Oak explorer's own bound is a constant (`explore.oak:864`) | S | | Help names both limits; a protocol with invariants and liveness reports one exploration; a row stopped by a bound names the bound and the engine | |
| D3a | The four semantic decisions written into `112-protocols.md` | MC-05 | DECISION | The chapter has not changed since the review (`git log 6152059b..98c4b0fb3` on it is empty). `125-verification.md:1742` still names "the every-line reading inside the compiler" as next. After decision 1: the text, a diagnostic for a step whose variant equals a state name, labels on `eventually` entries (rows are still `name_liveK`, `prove/liveness.go:155`), goldens updated | M | decision 1 | Spec text for ordered lines, sequential effects, the fairness quantifier and the step-variant spelling; `OAK-M0301` on a step named like a state; a labeled entry names its row | |
| D3b | The TLA+ export matches the decisions or is removed | MC-23 | OPEN | `compiler/protocol_tla.go`, `protocol_conform.go`, `protocol_refine.go` and `internal/protocolcmd` are unchanged since the review, so the three divergences of F5 stand. `125-verification.md:144` still says "so TLC checks the same statement" | S if removed, M if corrected | D3a; decision 3 | `swap.oak`, `wrap.oak` and `pick.oak`: the export refuses or states each difference; or `oak protocol --tla` and `--conform` are gone and `STATUS.md:157` with them | |
| D5a | Property forms: deadlock, reachability, action properties, a property stated not to hold | MC-07, extended | OPEN | No syntax (`ast/ast.go:2057-2079`). What the in-tree corpus needs: `reachable` (three of Stateright's six properties), deadlock (`DeadlockFree` of every sync module), an action property (`WriterPreference`), and a liveness property that is shown not to hold and passes with its lasso (`StarvationFree`, `ReaderNotStarved`) | M | D3a; decision 4 | `p4/deadlock.oak` reports the state and its path; `p11/remap_Safe.oak` with three `reachable` entries exits 0; a `SyncRwMutex` protocol states `WriterPreference` and it is decided | |
| MC-17 | Fairness per thread: per payload value, over a group of steps | MC-17, widened by the sync and crdt chapters | OPEN | `ProtocolFairness` is one step name and a flag (`ast/ast.go:2161`). The sync modules assume weak fairness of each thread's own steps (`\A t \in Threads : WF_vars(Run(t))`); the crdt modules weak fairness of each send and strong fairness of each receipt, per pair of replicas (`CausalSync.tla:244-246`) | M | decision 1 (the quantifier) | `p2/sem_payload.oak` with per-value strong fairness decides both entries; a three-thread mutex protocol decides `DeadlockFree` under weak fairness of each thread's steps and refutes `StarvationFree` | |
| D5b | The inductive step for refined payloads and state equality | MC-09 | PARTLY | Done: a refined payload or field is its base under the predicate as a hypothesis (#1086); `agreement__step` and `token_exists__step` of the goldens are decided at the bit level (`golden/quint/two_phase_commit.oak:23`, `ewd426.oak:26`). Left: one obligation per transition line in the ordinary run (it exists only in `--certify`, for scalar data); array fields in `--synthesize` (`prove/synthesis.go:246` refuses them) | M | prover.md (C1: what the decider takes) | A failing step names its line; `--synthesize consistency` on the two-phase commit golden returns a checked strengthening | |
| D1 | Counterexample traces and lassos, written as artifacts `oak test --replay` runs | MC-03 | PARTLY | Done: parent links, a shortest path of action ranks, replay from the initializers before the row is reported, the path in `--json` and in `--certify` evidence (#1092; `prove/protocol_trace.go`; my run printed `replayed action ranks [0 3 1 4]`). Left: step names, payloads and changed fields in the text; the artifact in the runner's command format (`commands-v1-u32x3le`, `testrunner/commands.go:11`) and its replay through the compiled projection on the C and native lanes; a lasso for a refuted `eventually` (`prove/liveness.go:179-183` prints a start state and a set); paths for deadlock and reachability rows; a command format wide enough for record payloads | M | D5a for the new rows; tools (T5, TI-11: the formats of the testing freeze) | `p3/racy_lock.oak` prints `check0, check1, take0, take1` with the fields each changed; `oak test --replay` of the artifact fails with the same invariant on both lanes; `p2/peterson_unfair.oak` prints stem and cycle and the replay accepts them | Prover session: #1176 (`8ed9c7883`, landed after the tip) extends the replayed evidence |
| D2a | One compiled exploration engine in Oak for `oak prove` and `oak test`: packed states, a fingerprint set, a parent link | MC-04, PP-10 | OPEN | Nothing in the tree (no packed state or fingerprint in `prove/`). The Go explorer was tuned (`aa8283bac`) and is still the interpreter. The review's prototype, 142 lines of Oak over the compiled projection, is `p13/` | L | decision 5 (D12); D3a; performance (F6: how the budget is counted) | Two-phase commit N = 7 (296,448 states) under 2 s and 100 MB on one core, N = 9 (10,340,352) under 60 s; counts equal the report's table; the interpreter stays as the twin | Nobody: "missing, with nobody on it" (the prover session's input section 4) |
| D2b | The Oak explorer agrees with the Go explorer | MC-10 | PARTLY | Done: no false disagreement, state text (#1132), the bound (#1131); the verifier's row is `PARTLY FIXED`. Left: payload steps (`where` types are refused, `prove/solver/tree.oak:1809`, reason 378; a payload without a refinement is reason 101); the fixed 65,536 states; `--json` refused with `--solver self` | M | prover.md (the Oak parser and serializer) | `--solver self` explores `p2/sem_payload.oak`, the two-phase commit golden and the remap port and agrees with Go on every row | Queued by the prover session (its item 4), not started |
| D4 | Choice-arity and state-hash hooks in the test host | MC-06 | PARTLY | Done in a library: `explore_choose(ex, n)` announces the arity and `Explore` visits every run by re-execution (`stdlib/testing/simulation_sched.oak:202-262`, #896; at most 256 choices a run). Left: the host learns nothing (the externs of `stdlib/testing.oak:3-10` are unchanged and `test_range` still reduces modulo), so the runner cannot enumerate a `Sim` or `Property` target, prune by state or report completeness | M | tools (T5, TI-07) | `oak_test_host_choice(arity)` and `testing_state(view)` exist; replay of every stored corpus entry is unchanged; the runner enumerates a `Sim` target to depth 8 | |
| D6 | A benchmark suite with a CI gate | MC-11 | OPEN | One Go benchmark pins one count (`prove/bench_test.go:87`, 8,832 states) and no workflow runs it; there is no `benchmarks/model-check/` | M | D2a for the rate; performance (F7: the gate in `ci.yml`) | The suite holds the report's counts (two-phase commit N = 3..9, remap, Mpsc) and the sync sizes of `stdlib/VERIFICATION.md`; a job fails on a count change and reports states per second | |
| MC-08 | `oak prove --json` carries what a gate needs for a protocol row | MC-08 (road map B8) | PARTLY | Done: `schema_version` 1, status, position, `invariant`, `trace.actions` (`prove/json.go:22-66`, `ce7731568`). Left: states, transitions, depth, a digest of the state set, the rung; the golden test still reads `// expect` comments | S | prover.md (B8, B10: an evidence class per row) | One record per protocol row with those fields; `TestQuintGoldenExamples` reads them | Owner (direct pushes: `--json` and budgets) |
| MC-19 | A certificate for "holds on all N reachable states" | MC-19 | PARTLY | Done: a closure certificate (one predecessor and action per state) and a replay that rebuilds the set, checks the property on every member and every step for closure (`prove/evidence.go:285-290`, `:439-509`; 288 states of the golden). It is produced on request for one theorem of a self-contained file and checked in the Go interpreter. Left: every such row carries it, and a checker written in Oak (G14). The clause form checked through LRAT is after v1.0 | M | prover.md (G14, B10) | A `decided ... reachable states` row names its evidence class and `--require certificate` accepts it | Prover session (evidence version 3 at the tip, 10 at `3489addad`) |
| D7a | Retire Stateright | MC-12 | OPEN | `spec/stateright` and `model-check.yml` are unchanged. The Oak port that matched every recorded count is in `p11/`, not in the tree | S | D1, D5a (`reachable`), MC-08 | The five policies in `golden/` with 185, 1,056, 419, 945 and 1,657 states pinned, nine counterexamples and fifteen witnesses replayed; `spec/stateright` and `model-check.yml` deleted | |
| MC-18 | Exhaustive exploration of scenarios in `oak test` | MC-18, TI-12 | PARTLY | Done: `Explore` and `sched_pick_all` (#896); `concurrent` tests, every schedule and weak-memory read within two bounds, pruned by state, with the schedule as the counterexample (`modelcheck/`, `110-testing.md` "Concurrent tests"). Left: the engine under them, pruning by state for step-machine scenarios, a completeness line from the runner, the shortest failing history, liveness on the explored graph. `concurrent` tests run only in the Go interpreter, and the sync simulations still sample (`examples/sync/sync_test.oak`: `Property*Interleavings`) | L | D2a, D4, decision 5 | The sync step machines explored at N = 2 and 3 (the semaphore at 4) with a completeness line; the wake-n mutation, the defect TLC found, fails with the shortest history | |
| D11 | Protocol data for replication protocols | Neither list; `106-crdt.md` section 10 says what a declaration lacks | OPEN | Per-replica vectors, a set of messages (a network that duplicates, reorders and loses), a protocol generic over a join (13 of the 20 crdt modules are instances of another), recursive definitions (7 modules). Two routes: widen the declaration, or check the Oak package itself over `simulation.Net` through MC-18 | L | decision 2; D3a; MC-18 for the second route | `AEGCounter` and `AEOrSet` at two replicas and three operations checked natively: TLC's distinct-state counts (2,002 and 16,798) on the first route, a completeness line on the second | |
| D9 | Port the in-tree TLA+ specifications, or withdraw their claims | Neither list; G16's second sentence | OPEN | (a) `uuid`, `filters`: safety only; a `concurrent` test of the real code for each (none exists: the only ones are in `examples/sync`), and a protocol if the model is kept. (b) `sync`: six protocols with fairness per thread, the four properties shown not to hold, the action property, `IndInv` by the inductive step at N = 2, 3, 4, and the 21 mutations. (c) `crdt`: 20 modules through D11. Then the claims in `stdlib/VERIFICATION.md`, `106-crdt.md` section 10 and `stdlib/README.md` are reworded and the two jobs deleted | XL (M, L, L to XL); S if the claims are withdrawn | decision 2; (a) D2c; (b) D5a, MC-17, D1, D5b; (c) D11, D2a, MC-18; the library stream for the claims | No claim cites a file under `spec/tla/`; `stdlib.yml` has no Java; each ported model reproduces the recorded state count or says why it differs, and every seeded defect is refuted natively | Library session (still adding to `crdt`) |
| D7c | The downstream TLA+ modules that are to be claimed | MC-22 | OPEN | 37 modules in `SCKelemen/os`, 33 hand-written, none ported; the review's port of `Mpsc` (624 states, its mutation refuted) is `p10/` | L | decision 6; D5a, MC-17 | Five modules (Scheduler, IPC, Ring, VirtQueue, Mpsc) in `golden/tla/` with TLC's counts recorded once | |
| D8a | Bounded checking and k-induction with LRAT | MC-15 | OPEN | Nothing in the tree | L | D5b; prover.md (C2) | A `u32` counter protocol violated at depth 12 is refuted with a replayed path; a 2-inductive property is decided with certificates | |
| D8b | IC3/PDR in place of the template pool | MC-16 | OPEN | `--synthesize` is still the template search (`prove/synthesis.go`) | L | D8a | `p7/sem_scalar.oak` strengthened with no candidates | |
| D8c | Symmetry reduction | MC-20 | OPEN | Nothing in the tree | L | D2a | N = 7 two-phase commit explored in the quotient with the same verdict; a protocol that orders participant ids is refused | |
| MC-24 | Protocol parameters, nondeterministic `init`, a wildcard source state | MC-24 | OPEN | A second `init` is still rejected (`parser/parser.go:3171`) and the declaration holds one `Init`; nothing parses a wildcard source or a parameter list | M | D3a | One source file checks two-phase commit for N = 3..7 | |
| MC-25 | Parallel search | MC-25 (its first half, the linearizability tester, is done: section 7) | PARTLY | Left: parallel breadth-first search | L | D2a; decision 8 | An 8-thread speedup above 5 on N = 9 two-phase commit | |
| D12 | Which explorers the one engine replaces | Neither list; D2 says "one engine ... shared by `oak prove` and `oak test`" and the tree now has four | DECISION | The Go protocol explorer (`prove/liveness.go`), its Oak twin (`prove/solver/explore.oak`), the schedule explorer of `concurrent` tests (`modelcheck/`, Go, on the interpreter, weak memory) and the library odometer (`testing/simulation` `Explore`) | | decision 5 | A sentence in `110-testing.md` and `125-verification.md` that says which engine runs which declaration, and D2a's acceptance stated against it | |

## 4. Order

### 4.1 Phases

**Phase 0, now (no dependency; before v0.2).** D10, D7b step 1, MC-21, D2c, and the
decisions of section 5. D10 first: without it the gate keeps receding while the rest is
built.

**Phase 1, v0.3 ("the native proof core": D1 to D6).** Three tracks in parallel once
decision 1 is made:

1. Surface: D3a, then D3b, D5a and MC-17 (they share the chapter and the parser), then
   D5b.
2. Evidence: D1 (after D5a for the new rows), MC-08, MC-19 (the last two are the prover
   stream's rows B8 and B10 seen from here), D2b.
3. Engine: D2a, with D4 beside it, then D6 on top of D2a.

D7a (Stateright) needs only D1, D5a and MC-08 and no engine, so it can land in v0.3,
one release earlier than the road map's D7.

**Phase 2, v0.4 ("the replacements": D7, G16).** MC-18 on the engine; D11; D9 in the
order (b) `sync`, (a) `uuid` and `filters`, (c) `crdt`; D7b step 2; D7c if decision 6
claims the modules. The check of D10 ends with an empty allow-list, which is G16's second
sentence as a test.

**After v1.0.** D8a, D8b, D8c, MC-24, MC-25, the clause form of MC-19, the rest of D7c.

### 4.2 The order of retirement

| Step | Retired | Needs from this stream | Needs from prover.md | Needs from performance | Release |
| --- | --- | --- | --- | --- | --- |
| 1 | Stateright: `spec/stateright`, `model-check.yml` | D1 (replayed witnesses), D5a (`reachable`), MC-08 (counts in JSON) | Nothing that blocks; the closure evidence class (B10) if the rows are to be certified | Nothing: 1,657 states at most | v0.3 |
| 2 | TLC on generated modules: `ci.yml`, six tests | Decision 3, D3b; D2b so that the Oak explorer is the second opinion TLC was | `where` types and non-literal globals in the Oak parser and serializer | Nothing | v0.3 or v0.4 |
| 3 | TLC in `verification-poc.yml` | Decision 3 covers it (the experiment's TLC leg is dropped or the experiment is retired) | Nothing | Nothing | v0.4 |
| 4 | TLC and Apalache 0.63.0 on `spec/tla/sync`: `stdlib.yml` `sync-models` | D5a, MC-17, D1 (lassos), D5b, MC-21 | The inductive step takes the six `IndInv` (C1); an evidence class for liveness rows, or the statement that they have none (B10) | Nothing: 36,551 states at most | v0.4 |
| 5 | TLC by hand on `spec/tla/uuid` and `spec/tla/filters` (no workflow; claims in `stdlib/VERIFICATION.md`, `stdlib/README.md` and `95-extraction.md`) | D9(a): `concurrent` tests of the real code; D2c for a protocol of 230,862 states | NaN at the `modelcheck` sites that evaluate untracked (the prover session's item 5b) | The cost of a `concurrent` test at three threads on the interpreter (section 8) | v0.4 |
| 6 | TLC and Apalache 0.47.2 on `spec/tla/crdt`: `stdlib.yml` `crdt-tla` | D11 or MC-18, MC-17 (strong fairness of each receipt), D1, D2a | `IndInv` of `CausalContext` and `Hlc` by induction (C1, C2 for the clock arithmetic); B10 | F6 and G18's rate: the CI run's largest instance is 206,656 states, the full run's 18,819,926, which is 19 s at a million states a second and out of reach of an explorer that holds 3.5 KB a state | v0.4 |
| 7 | The downstream modules that are to be claimed (D7c) | D5a, MC-17; decision 6 | As step 4 | As step 6 for the larger modules | v0.4 or after |

Apalache has nothing of its own to retire: it leaves with steps 4 and 6, and what
replaces it is the inductive step (D5b and the prover stream's C1), not D8.

### 4.3 What runs in parallel, and the critical path

- Parallel from the start: the three tracks of phase 1; D10, MC-21, D2c and D7b step 1
  with anything; step 1 of the retirement with the engine work.
- Critical path to G16: decisions 1, 2 and 5 → D5a and MC-17 → the `sync` port (step 4),
  and beside it D2a → MC-18 or D11 → the `crdt` port (step 6) → the two `stdlib.yml` jobs
  and `ci.yml`'s Java deleted. The longest chain is D2a (L), MC-18 (L), D9(c) (L to XL).
- If decision 2 withdraws the `crdt` claims at v1.0, the path to G16's workflow clause
  ends at step 4 of section 4.2, and D2a is needed only for G18's rate.
- Critical path to G18's clause: D2a, then D6 with the performance stream's gate.

### 4.4 Totals by size

| | S | M | L | XL |
| --- | --- | --- | --- | --- |
| Before v1.0 (21 rows; D7b counted as S and M) | D10, D7b(1), MC-21, D2c, MC-08, D7a | D7b(2), D3a, D3b, D5a, MC-17, D5b, D1, D2b, D4, D6, MC-19 | D2a, MC-18, D11, D7c | D9 |
| After v1.0 (5 rows) | | MC-24 | D8a, D8b, D8c, MC-25 | |
| No size | D12 (a decision) | | | |

In numbers: before v1.0, 6 S, 11 M, 4 L and 1 XL (22 entries for 21 rows); after v1.0, 1 M
and 4 L. If decision 2 withdraws the `crdt` claims, D9 is L and D11 moves after v1.0.

## 5. Decisions needed

The road map's register (Q1 to Q37) has no entry for this stream; these are numbered for
this file. The report's question numbers are given where a decision is one of them.
The report's question 2 (may "holds on all N reachable states" stand without a
certificate) is OBSOLETE: gate G14 answers it, and the work is the prover stream's B10
(row MC-19).

| # | Question | Options | Blocks | Recommendation |
| --- | --- | --- | --- | --- |
| 1 | The four semantic decisions of D3 (report questions 1 and 4). (a) Several lines of one step from one state. (b) The order of effects. (c) Projected names: the step variant spelling (`decides_commit` is `.Decides_commit`), a step and a state with one variant name, liveness rows named by index. (d) What `fair step` means over a payload | (a) The first enabled line everywhere, as the code and `oak prove` do; or every enabled line in the checker, which `125-verification.md:1742` names as next. (b) Sequential, as Oak runs them; or simultaneous, as the export writes them. (c) Keep; or PascalCase, refuse the collision, label the entries. (d) Existential, as today; or per value | D3a, D3b, D5a, MC-17, D2a (the engine implements the answer), every port, the `STABILITY.md` row for protocols | First enabled line, sequential effects, PascalCase with labels, existential kept and a per-value, per-group form added |
| 2 | The TLA+ specifications added to the tree after the review, at v1.0; and the rule D10 | (a) Port all four directories: G16 as written, XL. (b) Port `sync`; replace TLC on `uuid`, `filters` and `crdt` by exploration of the Oak code itself (`concurrent` tests; MC-18 over `simulation.Net`), and withdraw at v1.0 whatever claim that does not reach. (c) Keep TLC and Apalache pinned for library models and reword G16, against commitment 2 | D9, D10, D11, the size of this stream, the date of G16 | (b), and D10 today |
| 3 | Does the TLA+ export survive (report question 3)? | Correct it and keep it; keep it as an unfrozen migration aid until the last module is ported, with no workflow running TLC on it; remove `--tla`, `--conform` and `--tlc` now | D3b, D7b step 2, retirement step 3, `STATUS.md:157`, whether `oak protocol` is in the frozen command line | Keep it unfrozen through D9 (`spec/tla/sync/README.md` names `--conform` as the next step of its own port), then remove it |
| 4 | How a property of a protocol is declared (report question 6; the prover session's decision on `types-as-proofs` F7) | An invariant recognized by its parameter list, as today, with new entries in the protocol body; or a kind word `invariant` and entries for `reachable`, a terminal state and a property stated not to hold, with a witness that passes | D5a, D1 (row names), the reserve list of the freeze (L1), MC-08's fields | The kind word and the entries; reserve the words now |
| 5 | Which explorers the one engine of D2 replaces (D12; report question 5) | (a) Protocols and step-machine scenarios on the engine; `concurrent` tests stay on the interpreter, where the weak-memory views live. (b) All four on one engine. (c) As today, D2 only replacing the protocol explorer | D2a's scope and acceptance, MC-18, D4 | (a) |
| 6 | Which downstream modules are "to be claimed" (D7's words; report question 7) | None at v1.0; five as an acceptance corpus; all 33 | D7c, the benchmark set of D6 | None: the in-tree corpus of decision 2 is now the acceptance corpus; keep the `Mpsc` port as a golden |
| 7 | The default exploration budget (report question 8) | `--cases` stays the bound; a separate limit at today's 65,536; a separate limit raised to 10 million when D2a lands | D2c's default; what "open" says at a bound | A separate limit now, raised with D2a; a bound reached is `open` and names itself |
| 8 | Is parallel search part of D2 at v1.0? The road map's row names it; PP-10's and MC-04's acceptance are single-core | In D2; after v1.0 | D2a's size | After v1.0 |
| 9 | Tamarin (report question 9) | Out of scope and pinned; or a native reading | Nothing here. The evidence statement says no claim rests on an external prover, and `crypto.yml` runs one for `stdlib/CRYPTO.md` | Out of scope; confirm with Q7 that the claims it backs are outside the v1 evidence |

## 6. Risks and unknowns

- **The gate is receding.** Between the review and the tip the tree gained 28 TLA+
  modules and two jobs that run TLC and Apalache, and the library session is still adding
  to `crdt`. Nothing stops a third job until D10 exists.
- **The engine has no owner.** D2a is the longest item on the path to G16 and the whole of
  G18's protocol clause, and the prover session lists it as work nobody has.
- **The external evidence is not being produced by CI.** None of the last 300 runs of
  `stdlib.yml` reached a verdict (`gh run list`: cancelled or queued), and the library
  session writes that its changes "merged without a completed CI run". The claims rest on
  local runs of `check.sh`.
- **Exploration verdicts are re-checked by the code that produced them.** The closure
  replay runs "the ordinary interpreter projections" (`125-verification.md`, "Finite
  reachability"), so a defect of the interpreter, as F1 was, passes both. The second
  opinion G14 asks for is the Oak explorer, and it takes no protocol with a payload
  (D2b), which is every protocol of the goldens, the remap port and the ports of D9.
- **A compiled engine explores what the compiled lanes build.** A protocol the C lane
  refuses is then outside the engine (road map Q22), and the agreement of the interpreter
  and the compiled lanes (G10) carries the twin check.
- **Fairness per thread multiplies the fairness conditions.** The crdt chapter records a
  TLC liveness run that did not finish: 914,536 states and eight conditions. The native
  search is exercised on graphs of at most 40 states (the goldens and the review's
  probes).
- **A port is a new model.** The remap port differs from Stateright's count by three boot
  states. Each port needs a recorded reason for a count that differs, or the comparison
  proves nothing.
- **Replacing a model check by a `concurrent` test changes the claim.** TLC explores every
  interleaving of a model at N threads; a `concurrent` test explores the code within a
  preemption bound of 2 and a stale-read bound of 1 by default, on the interpreter. The
  sentences in `stdlib/VERIFICATION.md` have to say which.
- **State size.** The prototype's 20 to 33 bytes a state are for a record of 23 scalars.
  A crdt state is several replicas and a network; the 32-byte target does not apply to
  it and nothing has been measured.
- **Syntax before the freeze.** The entry words of decision 4 and the spellings of
  decision 1(c) are surface. If L1's reservations land in v0.2 before these decisions,
  the words are not reserved.

## 7. Done since the review

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| MC-01 | A contextual variant is resolved by its checked type; verdicts no longer vary between runs | #835 (`22df34379`); row order by #877 | Verifier rows F1 `FIXED` at `712782a3` and `69d33c94` (20 runs of each case alike, under `go`, `self` and `sat`); `prove/variant_types_test.go:315` `TestSharedVariantNamesKeepTheirCheckedTypes` (its comment cites MC-01); `prove/soundness_battery_test.go:483` `TestProverFiftyRunDeterminism` includes a protocol invariant |
| MC-02 | An invariant that is not inductive is `open`, never `refuted` | #1019 (`badc61aa`) | Verifier rows F2 `FIXED` at both commits; road map landed log (B3); `125-verification.md` section 2a; my run of `p3/racy_lock.oak` prints "invariant is not inductive, and the step's failing state may be unreachable" beside the reachable violation |
| MC-25, first half | A linearizability tester, and checkers for sequential consistency, serializability and session guarantees | #896, #906, #976 | `stdlib/testing/simulation_history.oak:207-363`; `stdlib/testing/consistency.oak`; `110-testing.md` "Linearizability" |

OBSOLETE, not done: the report's question 2 (whether an exploration verdict needs a
certificate), answered by gate G14's "every settled row carries a certificate a kernel
written in Oak checked".

Done inside rows that remain PARTLY, for the merge: a replayed path for a refuted
invariant and `--certify` evidence of three kinds (#1092, `c07a05dc6`); `oak prove --json`
with `schema_version` 1 (`ce7731568`); `oak prove --timeout` (#873); refined payloads in
the inductive step (#1086, `6db091a6`); the Oak explorer's state text and bound (#1132,
#1131); exhaustive schedules in a library (#896) and `concurrent` tests (#980, #992,
#1007, #1073); one tuning of the Go explorer (`aa8283bac`).

## 8. Not determined

- **States per second at the tip.** The Go explorer changed in `aa8283bac`. I did not
  measure it: the brief for tonight allows one small `oak prove`, and the performance
  stream's second measurement (`perf2/report.md`) does not exist yet. The prover
  session's input repeats the review's 5,000 to 11,000.
- **Whether the `sync-models` and `crdt-tla` jobs have ever passed in CI.** Tried:
  `gh run list --workflow stdlib.yml --limit 300` (no run with a verdict) and the jobs of
  the six most recent cancelled runs (no TLA+ job had started).
- **What TLC reports on the three divergences of the export** (D3b). No Java runtime on
  this machine, as at the review; the generated text is the evidence.
- **Whether the Oak explorer's liveness search agrees with Go's beyond the goldens.**
  There is no differential test (MC-21) and I ran none.
- **Whether the six `IndInv` of `spec/tla/sync` fit the bit-level step at N = 4**
  (retirement step 4). Not tried: it needs the protocols of D9(b) first.
- **The cost of a `concurrent` test of `uuidshared_v7` or the shared Bloom insert at three
  threads** (retirement step 5). None exists to run.
- **`--solver wasm` on protocol rows.** No re-run has covered that mode (prover session's
  input, section 1).
- **A second `init` and a wildcard source state.** The first is still rejected
  (`parser/parser.go:3171`); for the second I found no parsing code and did not run the
  probe.
