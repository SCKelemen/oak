# Note: Quint and Lean, and Quint's examples as golden tests

**Status: golden suite landed with this note (`golden/quint/`,
`prove/quint_golden_test.go`, 3 files, 13 rows, all agreeing with
Quint's stated verdicts); the increments in "Plan" are proposals.**
2026-11-28, `specification` branch. Source read once, on Samuel's ask to
"take inspiration from Quint and Lean" and "use their examples as golden
tests": Gabriela Moreira, [Quint and Lean](https://quint.sh/posts/quint-and-lean)
(2026-11-27), the [quint-co/quint](https://github.com/quint-co/quint)
repository at `42c827c` (its `examples/` and `lean/` trees). Facts are
cited; assessments are marked.

## What the post describes

**An embedding, not a transpiler.** The Lean command `quint_module
"two_phase_commit.qnt"` reads the Quint file when Lean checks the proof
and elaborates it into Veil's state-machine representation. The post
chose this over generating Lean text because a generated file is a
second copy of the spec that can drift. Each Quint operator maps to a Lean
function (`lean/Quint/Embed.lean`, `lean/Quint/Builtins.lean`). The
trusted base is Quint's parser and type checker and the definitions of
its builtins, above Veil and Lean's kernel.

**Generated proof scaffolding.** `#gen_steps` emits one transition case
per action; `#gen_theorems` emits one obligation per (invariant, action)
pair. A proof bundles the target property with auxiliary invariants in a
structure, proves `inv_init` and `inv_step` by case analysis, and lifts
them to every reachable state.

**A ladder of claims, each named.** Simulation (no violation in N random
traces; not formal); model checking (every execution at a fixed parameter,
e.g. three participants); inductive invariants (any parameter, if the
property is inductive); Lean proof (any parameter, smallest trusted base).
A bounded symbolic check (`unsat trace { any 8 actions ... }`) sits
between them. An agent probes each method per property and recommends one.

**Counterexamples to induction point at missing invariants.** When a
property is not inductive the step yields a state that is unreachable, so
the fix is an auxiliary invariant. `#updr`, an IC3/PDR-style synthesizer,
found nine clauses for two-phase commit in 6.7 minutes and writes them
back into the Quint spec.

**Proof audit.** `quint verify --proofs` rejects a proof that changes the
theorem statement, uses `sorry`, uses axioms beyond `propext`,
`Classical.choice` and `Quot.sound`, or sets an option that changes the
spec. SMT results are trusted by default; `set_option veil.smt.trust
false` replays solver proofs in the kernel.

**Liveness and model checking.** Temporal proofs go through Lentil.
Veil's compiled explicit-state checker was faster than TLC on three of four
large benchmarks, and Veil proves in Lean that its violations come with
valid traces.

**Stated limitations.** The SMT encoding covers less of Quint than
Apalache's; `#updr` finds only universal clauses over names, enums and
integers; the solver cannot yet work on `#gen_steps` goals; fixed-parameter
model checking is not "any N"; proofs can take hours.

## What maps onto Oak

| Quint and Lean | Oak today | Gap (assessment) |
| --- | --- | --- |
| One spec, many readings | One `protocol` declaration drives the executable projection, typed test commands, `oak prove`, the TLA+ module, and the Tamarin projection (`112-protocols.md`) | The TLA+, Tamarin and Lean readings are generated text. Conformance (`112-protocols.md` §4a) checks hand-written modules, not regenerated ones |
| `#gen_theorems`: one obligation per (invariant, action) | One base and one step obligation per invariant theorem (`prove/protocols.go`) | The step is over every line at once: a failure does not name the action, and a Lean proof cannot be split per line |
| Ladder of named claims | `decided` / `refuted` / `proved` / `open`, with the rung in the detail (`holds on all 288 reachable states`, `step open (...)`) (`125-verification.md` §3) | The rung reached is prose in the detail, not a field a tool can read |
| Inductive invariants, counterexamples to induction | Step obligations decided by enumeration or at the bit level | **Open for array-valued data** (finding 2) |
| `#updr` synthesis | `oak prove --solver go --synthesize` (`125-verification.md` §2c), scalar data only | **Refuses array fields and imports** (finding 2) |
| Proof audit: statement, `sorry`, axioms | Axiom allow-lists in the LRAT and CNF Lean audits (`lrat_native_axioms_test.go`, `cnf_proof_audit_test.go`) | No statement-preservation check for projected protocol theorems |
| SMT trust toggle | Checked SAT certificates (LRAT) through the Go kernel and the Oak checker (`internal/lrat`, `prove/solver/lrat.oak`) | Oak is already stronger on this axis for the bit-level rung |
| Violations come with valid traces | A refuted invariant reports the violating state | **No trace** (finding 3) |
| Nondeterministic actions (`oneOf`) | `oak prove` decides the first-line reading; the TLA+ module states the every-line reading (`125-verification.md` §2b) | **Divergence on nondeterministic machines** (finding 1) |

## Quint's examples as golden tests

The suite (`golden/quint/README.md`) ports Quint examples to Oak and pins
every row `oak prove` reports with the status Oak must reach and the
verdict Quint's own sources give:

```text
// expect "<row>" <decided|refuted|open|proved> quint=<holds|violated|witness|none> ["<detail substring>"]
```

`quint=holds` requires `decided`; `violated` and `witness` require
`refuted` (an observation is written as an invariant whose refutation is
the witness state); `none` marks an Oak-only row. The row set is exact, so
a prover change that adds, drops or flips a row fails until the golden is
edited and reviewed. A deliberately wrong expectation fails twice, once
against Quint's verdict and once against Oak's.

| Port | Rows | Result |
| --- | --- | --- |
| Two-phase commit, three participants | 3 | `consistency` and `agreement` decided on all **288** reachable states; the all-committed observation witnessed at `stages: [2, 2, 2]` |
| Weak and strong fairness (`weakFairness.qnt`, `strongFairness.qnt`) | 5 | All five of Quint's stated verdicts reproduced: weak fairness makes `eventually Done` hold, its absence refutes it; the kettle needs strong fairness on the sensor step |
| EWD426 K-state ring, three nodes, K = 3 | 5 | Convergence and `tokenInv` hold; `RingDemon` pins the first-line divergence |

Porting decisions, stated in each file: a Quint message set becomes a flag
per message; a nondeterministic initial state becomes boot steps choosing
values through a refined payload; Quint's fairness on a disjunctive action
becomes Oak's per-step fairness (stronger), with the reason the verdict is
unchanged written beside it.

## Findings

**1. The first-line reading is not Quint's nondeterminism.** `oak prove`
explores a protocol through its projection, whose `next` takes the first
line whose guard holds (`prove/liveness.go`; `125-verification.md` §2b).
Quint's `nondet ... oneOf` and TLC's `Next` take every enabled line. In
EWD426 with the daemon's three moves under one step name (Quint's exact
fairness), Oak checks only the daemon that always moves the
lowest-numbered privileged node; the exclusivity row says so (`lines 0 and
1 can both fire`). The verdict agrees, because Dijkstra's theorem covers
every central daemon, but Oak checked fewer behaviors than Quint. The
faithful port gives each node its own step name. The specification already
lists "the every-line reading inside the compiler" as next work; Quint's
examples are nondeterministic by nature and are the right corpus to hold it
to.

**2. Arrays stop the inductive and synthesis rungs.** Every protocol here
with array data reports its step obligation `open (parameter d: field
stages: [3]u8 is not a finite scalar, enum, or record type)`, and
`--synthesize consistency` on two-phase commit refuses with `field stages
must have a fixed-width integer or Bool type`. Quint proves `agreement`
inductive and synthesizes its strengthening; Oak decides it only on the
reachable states of a fixed size. Fixed arrays are finite records, so
flattening them into the enumerator and the bit-level step is bounded work
(assessment).

**3. Refutations name a state, not a trace.** `never_all_committed` is
refuted "at the reachable state Committed with {...}". Quint, TLC and Veil
return the trace; Veil proves its traces valid. Oak can do the same by
construction: keep BFS parents, report the shortest trace, and replay it
through the compiled projection (`<name>_next`).

**4. The TLA+ projection drops legal theorems.** Two forms the prover
accepts leave a theorem to `oak prove` alone, and the module says so in a
comment: a qualified state name (`TwoPhaseState.Committed`; the projection
translates only `.Committed`), and an accumulator `ok = ok && e` that is
not directly inside a counted loop. Both were rewritten in the port so that
all three invariants reach TLC.

## Plan

Each increment names its acceptance evidence; none claims more.

| | Increment | Acceptance |
| --- | --- | --- |
| Q1 | Golden suite and this note | Landed: 13 rows agree with Quint; the format test refuses malformed lines |
| Q2 | Every-line reading in `oak prove` for reachable states and liveness | A golden protocol where the first-line reading passes and the every-line reading is refuted, pinned both ways; `RingDemon`'s liveness checked under every line |
| Q3 | Array-valued data in step obligations and synthesis | `agreement__step` decided; `consistency__step` refuted with a counterexample state that is unreachable (the post's narrative); `--synthesize consistency` returns a checked strengthening, compared with Quint's nine `#updr` clauses |
| Q4 | Counterexample traces | Refutations print the shortest trace; the trace replays through the compiled projection under the C and native AArch64 lanes, and under Wasm once it admits protocol code |
| Q5 | TLC cross-check of the golden suite | With `OAK_TLA2TOOLS_JAR` set (as `ci.yml` does), TLC's distinct-state count equals Oak's (288 for two-phase commit) and each invariant's verdict agrees. Not run on the authoring machine, which has no JVM |
| Q6 | Quint in CI at the pinned commit | `quint run` / `quint verify` re-derive each `quint=` verdict, replacing the transcription step |
| Q7 | More ports | TeachingConcurrency `mutex`, ReadersWriters, DiningPhilosophers5, the river puzzle (a witness), Bakery and ewd840 at small parameters |
| Q8 | Lean: one source of truth and statement audit | Generated Lean for a protocol carries the source digest, checked when Lean checks the file (the role `quint_module` plays); the projected theorem statement's digest must match the checked one; the existing axiom allow-list applies to protocol proofs; step obligations split per line, as `#gen_theorems` does |

## Relation to the end-to-end lanes

A protocol's projection is ordinary Oak: `<name>_next`, the guards and the
invariant theorems compile through the same lanes as any program. Q4 makes
the golden suite an end-to-end check as well: one counterexample trace,
replayed on C, native AArch64 and Wasm builds of the same projection, must
reach the same state everywhere. That is the protocol counterpart of the
lane matrix that compares exit codes across backends.
