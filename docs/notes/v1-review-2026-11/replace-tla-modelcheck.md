# replace-tla-modelcheck: what it takes to replace TLA+/TLC, Apalache and Stateright with Oak-native protocol checking

Reviewer: `replace-tla-modelcheck`. Snapshot `specification` @ `6152059b` (`$OAK`); every
reproduction was re-run with `$OAK_HEAD` (`40d236d3`). Nothing in my area changed between the
two (`git diff --stat 6152059b origin/specification -- prove compiler/protocol* evaluator
internal/protocolcmd` is empty; only `testrunner/native.go` moved).

**Verdict in six lines.**

1. The native checker is functionally closer to a replacement than the estate suggests. I ported
   the whole Stateright pilot (five policies) and one hand-written downstream TLA+ module to Oak
   protocols; `oak prove` reproduced every recorded state count and every safety verdict.
2. It is not yet trustworthy: a variant-name collision in the Go interpreter makes `oak prove`
   report a **false protocol invariant as `decided`, exit 0, in 11 of 20 runs** (F1), and a true
   invariant that is not inductive is reported `refuted` when the state bound is hit (F2).
3. It is not yet fast: 5,000 to 11,000 states per second and 3.4 to 3.8 KB per state, with a
   default bound of 65,536 states. Two-phase commit with 7 participants (296,448 states) takes
   44 s and 1.2 GB.
4. Fast is within reach, in Oak: a 140-line program **written in Oak** (the protocol plus about 110 lines of explorer), calling the compiled
   projection of the same declaration, explored the same 296,448 states in 0.13 CPU-seconds and
   10 MB (about 500 times less CPU, 120 times less memory), and 1,745,408 states in 1.2 s.
5. Counterexamples are a state, never a trace; `oak test` already owns a replayable trace format
   that `oak prove` should emit.
6. Four semantic decisions must be made before the freeze (several lines of one step, effect
   ordering, fairness over payloads, projected names). Everything else can be added compatibly.

**Where the assignment's questions are answered:** Q1 dependency map §A; Q2 hands-on §B and
findings; Q3 feature comparison §5.1; Q4 expressiveness §5.2 and §4; Q5 conformance §5.3; Q6 plan
§7; Q7 risks §4 and §8.

---

## 1. Scope covered

**Read in full:** `docs/spec/112-protocols.md`, `105-causal-frontier.md`,
`docs/notes/quint-lean-2026-11.md`, `prove/liveness.go`, `prove/protocols.go`,
`golden/quint/*`, `spec/stateright/README.md`, `src/lib.rs`, `results/2026-09-28.md`,
`stdlib/sim_sched.oak`, workflows `model-check.yml`, `invariant-synthesis.yml`, `temporal.yml`
(it is the time library, not temporal logic), the TLC part of `ci.yml`, issue #108, the
teammate digest and the testing reviewer's §5.2/§5.3.
**Read in part:** `125-verification.md` (§1 to §3), `110-testing.md` (choice tapes, simulation,
stateful commands), `prove/prove.go` (summaries, ladder entry), `compiler/protocol_tla.go`
(action and effect translation), `evaluator/evaluator.go` (variant evaluation),
`prove/solver/explore.oak` and `protocol.oak` (headers), `stdlib/testing.oak` (draw
primitives), `spec/tamarin/crypto/README.md`, `experiments/verification-poc/tools.lock.json`,
`STABILITY.md`/`STATUS.md` rows.
**Ran (about 110 commands):** `oak prove` on 30 scratch protocols under `--solver oak|go|self`,
`oak protocol --tla/--cfg/--conform/--tlc`, `oak prove --synthesize` with and without
`--candidates`, `oak test` property campaigns on two protocol packages, a Go baseline explorer
and an Oak-written explorer I built for comparison, read-only `gh` for workflow runs and for the
downstream `SCKelemen/os` TLA+ tree.
**Not covered:** TLC, Apalache, Quint, Tamarin and Stateright themselves (no JVM, no installs: I
read their inputs, CI definitions and recorded results); `prove/synthesis.go` line by line;
`compiler/protocols.go` (2,284 lines) beyond the pieces named; `stdlib/sim_storage.oak`; the Lean
protocol modules beyond theorem names; `oak prove` on N = 8 two-phase commit (extrapolated at
more than 4 minutes and about 6.5 GB, beyond the shared-machine rules).

All scratch files are under
`probes/replace-tla-modelcheck`
(called `$WORK` below). The reproductions that matter are pasted in full.

## 2. What is solid (checked)

- **Reachable-state counts are right.** `oak prove` and an independent packed-state explorer I
  wrote in Go agree exactly on two-phase commit for N = 3..7: 288; 1,568; 8,832; 50,816; 296,448.
- **The Stateright pilot is reproduced natively.** Table in §B.3: all five policies match the
  counts recorded in `spec/stateright/results/2026-09-28.md` (plus three boot states), and the
  pass/fail pattern of the three safety properties and three reachability properties is
  identical.
- **Liveness under weak and strong fairness gives the right verdicts** on the cases I built by
  hand: Peterson (holds under six weak-fairness assumptions; refuted when `fair exit1` is
  removed), a lock mutex (needs strong fairness per process; refuted under weak fairness), and
  the Quint goldens. I read `fairComponent` (`prove/liveness.go:316-395`) against Emerson–Lei
  and found no error: weak failure of a maximal component is inherited by subsets, strong
  failure refines by removing enabling states and recursing; stuttering makes singletons
  candidate traps; a step that does not change the state is not "enabled", as in TLA+.
- **Explicit exploration fails closed** on evaluation errors, on a step domain beyond `--cases`,
  and on a graph beyond `--cases` (apart from F2).
- **`--solver self` (the decider written in Oak) is deterministic and correct** on every case
  where the Go interpreter was wrong (F1), and certifies inductive steps with LRAT checked in Oak
  (`flags__step: ... an LRAT certificate of 1439 steps, lowered to clauses in Oak and checked in Oak`).
- **Random simulation finds and shrinks a planted protocol bug.** `oak test` found the racy-lock
  violation on attempt 22 and shrank it to the minimal four-step history, saved as a replayable
  artifact.
- **`oak protocol --conform`** behaves as specified: agreement on the generated module, a
  located difference on a changed guard, exit 2 with the four refinement files when no JVM exists.
- **Checked synthesis is honest about its boundary:** it reports `open`, not `refuted`, when no
  strengthening is found, and re-checks all three obligations on acceptance.

## 3. Findings

### F1. A variant name shared by two sum types makes `oak prove` report false protocol invariants as `decided` (and true ones as `refuted`), at random
**Severity: critical (unsound verdict). CONFIRMED. Reproduces at head.**

The Go interpreter resolves a contextual variant `.V` by scanning a Go map of every sum type and
taking the first that has a variant named `V`:

```go
// evaluator/evaluator.go:1588
func findADTTypeForVariant(variantName string, env *object.Environment) string {
	for name, adtType := range env.GetAllADTTypes() {   // map iteration: random order
		for _, variant := range adtType.Variants {
			if variant.Name == variantName { return name }
```

It ignores the type the checker resolved. Equality compares type names
(`evaluator.go:980`: `l.TypeName != r.TypeName || l.Variant != r.Variant`), so `s == .Open`
is false whenever the scan lands on another type. A protocol projects two sum types
(`NameState`, `NameStep`), so one protocol whose step `open` and state `Open` share a
capitalized name is enough; two protocols that both have a state `Closed`, `Idle` or `Running`
is the common case. The reachable-state rung (invariants evaluated on explored states, and the
predicates of `eventually` entries) runs only in this interpreter, with no cross-check on the
default solver. I observed wrong invariant verdicts; liveness entries whose sides are state
names were stable in 20 of 20 runs (a data-expression side that compares with `.V` goes
through the same code).

Reproduction 1, one protocol (12 lines), theorem is false:

```oak
Valve: protocol = {
  data { n: u8 }
  init { n: u8(0) }
  initial Closed
  open: Closed -> Open when data.n < u8(3) then { data.n = data.n + u8(1) }
  close: Open -> Closed
}

never_open: theorem (s: ValveState, d: ValveData) { s != .Open }

main: (): i32 = 0
```

```text
$ oak prove single.oak        # 1 run in 20 at head; the row contradicts itself
decided   never_open: invariant: holds on all 7 reachable states (invariant is not preserved:
          counterexample s = ValveState.Closed, d = {n: 0}, step = ValveStep.Open)
oak prove: 1 decided                                                        exit 0
```

Reproduction 2, add a second protocol with the same state names
(`Door: protocol = { initial Closed; open: Closed -> Open; close: Open -> Closed }`) and state
`valve_never_open: theorem (s: ValveState, d: ValveData) { !(s == .Open) }`:

| Case (20 runs each unless stated) | `decided` | `refuted` | `open` |
| --- | --- | --- | --- |
| False invariant, two protocols, default solver, snapshot | **12** (exit 0) | 8 | 0 |
| Same, head | **11** (exit 0) | 9 | 0 |
| True invariant `s == .Closed \|\| d.n > u8(0)`, snapshot and head | 15 | **5** | 0 |
| `golden/quint/ewd426.oak` plus one planted false invariant using `.Running`, head, 40 runs | **25** | 15 | 0 |
| False plain theorem over `A = Idle \| Busy`, `B = Idle \| Busy`, `--solver go`, head | **14** | 6 | 0 |
| Same, default solver (`oak`), head | 0 | 5 | 15 |
| False invariant, two protocols, `--solver self` | 0 | 5 of 5 | 0 |

The last three rows show the design working where it is applied: for plain theorems the Oak
enumeration disagrees with Go and the row fails closed to `open`
(`the Go interpreter disagrees with the Oak enumeration: Go decided (all 4 cases), Oak refuted`).
Protocol rows decided on reachable states have no such twin on the default path.

Exposure in the repository's own corpus (script `$WORK/gen/collide.py`): `golden/quint/ewd426.oak`
(`.Running` is in `RingState` and `RingDemonState`; `token_exists` uses `s != .Running`, so its
`decided` row is vacuous at random), `examples/testing/double_ratchet_security_test.oak` and
`security_protocols_test.oak` (`.Closed`).

Why it matters: this is the prover saying "holds" about a violated safety property. It also
makes verdicts differ between two runs of the same command, which no gate can tolerate.
Fix: evaluate `VariantExpression` with the checker's resolved type (the typed tree has it);
make equality of sum values compare the resolved type; add a determinism test that runs
`prove` 50 times on a collision corpus. See also F15 for the naming rule that creates the
collisions.

### F2. An invariant that is true but not inductive is reported `refuted` whenever the reachable-state fallback cannot finish
**Severity: high (wrong verdict, exit 1 on a correct protocol). CONFIRMED. Reproduces at head.**

`summarizeInvariants` turns a refuted step obligation into a refuted candidate
(`prove/prove.go:249-250`); `exploreInvariants` only appends the reason when the exploration
fails and leaves the status (`prove/liveness.go:560-563`). A counterexample to induction at an
unreachable state is not a counterexample to the invariant. `125-verification.md` §3 defines
`refuted` as "The theorem is false", and §2c says of synthesis that "a preservation
counterexample can be unreachable, so failed synthesis is `open`, not a refutation". §2a
specifies the behavior the implementation has, so the spec contradicts itself.

Reproduction: Peterson's algorithm over scalar data beside a free-running 8-bit counter
(5,120 reachable states). Same file, two bounds, opposite verdicts:

```oak
Peterson: protocol = {
  data { flag0: Bool, flag1: Bool, turn: u8, pc0: u8, pc1: u8, ticks: u8 }
  init { flag0: false, flag1: false, turn: u8(0), pc0: u8(0), pc1: u8(0), ticks: u8(0) }
  initial Run
  want0: Run -> Run when data.pc0 == u8(0) then { data.flag0 = true; data.pc0 = u8(1) }
  yield0: Run -> Run when data.pc0 == u8(1) then { data.turn = u8(1); data.pc0 = u8(2) }
  enter0: Run -> Run when data.pc0 == u8(2) && (!data.flag1 || data.turn == u8(0)) then { data.pc0 = u8(3) }
  exit0: Run -> Run when data.pc0 == u8(3) then { data.flag0 = false; data.pc0 = u8(0) }
  want1: Run -> Run when data.pc1 == u8(0) then { data.flag1 = true; data.pc1 = u8(1) }
  yield1: Run -> Run when data.pc1 == u8(1) then { data.turn = u8(0); data.pc1 = u8(2) }
  enter1: Run -> Run when data.pc1 == u8(2) && (!data.flag0 || data.turn == u8(1)) then { data.pc1 = u8(3) }
  exit1: Run -> Run when data.pc1 == u8(3) then { data.flag1 = false; data.pc1 = u8(0) }
  tick: Run -> Run then { data.ticks = data.ticks + u8(1) }
}
mutex: theorem (s: PetersonState, d: PetersonData) { !(d.pc0 == u8(3) && d.pc1 == u8(3)) }
main: (): i32 = 0
```

```text
$ oak prove peterson_u8.oak
decided   mutex: invariant: holds on all 5120 reachable states (invariant is not preserved: ...)   exit 0
$ oak prove --cases 4000 peterson_u8.oak
refuted   mutex: invariant is not preserved: counterexample d.flag0=1, d.flag1=1, d.pc0=3, d.pc1=2,
          d.turn=1, s.tag=0, step.tag=6 (reachable states: more than 4000 reachable states (raise --cases))
decided   mutex__base: all 1 cases
refuted   mutex__step: counterexample ...
oak prove: 1 decided, 2 refuted                                                                    exit 1
```

With a 16-bit counter the default bound gives the same `refuted`. Any real protocol exceeds
65,536 states, so most real, correct, non-inductive invariants get this row. The same happens
when the fallback refuses a `u32` payload (`e4_u32_payload.oak`). Fix: the candidate is
`refuted` only with a reachable violating state (or a failed base); otherwise `open` with
"not inductive: counterexample to induction at <state>, reachability unknown". The generated
`__step` row of a candidate should be advisory, like the exclusivity rows.

### F3. Refutations name one state; there is no trace, no lasso stem, and inductive counterexamples print raw tags
**Severity: high (blocks replacing TLC, Stateright and Quint, which all return traces). CONFIRMED.**

```text
refuted   mutex: invariant fails at the reachable state Run with {entries: 0, locked: true, pc: [2, 2]}
          (invariant is not preserved: counterexample d.locked=0, d.pc[0]=1, d.pc[1]=2, s.tag=0, step.tag=1)
refuted   peterson_live1: ... from Run with {flag: [true, false], pc: [1, 0], turn: 0} a fair behavior
          never reaches the target, staying within {Run with {flag: [true, true], pc: [2, 3], turn: 1}}
```

- Safety: the violating state is the breadth-first shallowest, but `liveGraph` keeps no parent
  (`prove/liveness.go:44-48`), so the four steps `check0, check1, take0, take1` are not shown.
- Liveness: the start state and the trap set are named; the path from the initial state to the
  start, the steps of the cycle, and which fairness assumption each state satisfies are not.
- The parenthetical inductive counterexample spells `s.tag=0, step.tag=1` instead of `Run`,
  `take0`, and does not say that it may be unreachable.
- Liveness rows print the desugared expression (`eventually (((data.pc)[0]) == u8(1)) -> ...`)
  and are named by index (`peterson_live1`), see R3.

`oak test` on the same protocol already produces what is missing: a minimal history and a
replayable artifact, though it prints the carrier words rather than step names:

```text
FAIL .../p5/PropertyRacyMutex (22 cases, 0 discarded, seed 1)
  correctness: invariant:7001
  replay: oak test --replay ".../testdata/oak/PropertyRacyMutex/e1432f15....json" ".../p5"
  command[0] kind=3 target=0 value=0      # check1
  command[1] kind=0 target=0 value=0      # check0
  command[2] kind=1 target=0 value=0      # take0
  command[3] kind=4 target=0 value=0      # take1
```

The artifact's `input_format` is `commands-v1-u32x3le`, which is exactly the encoding
`derive.test_encode` gives a protocol's `NameStep`. `oak prove` can write its trace in that
format and `oak test --replay` can run it through the compiled projection (work item MC-03).

### F4. The explorer is two to three orders of magnitude slower and heavier than a compiled one, and the default bound is 65,536 states
**Severity: high against "that needs to be fast". CONFIRMED (deterministic counts; times as ranges).**

`exploreProtocol` calls the AST interpreter for every (state, step value), deep-copies the data
record before each `legal` call although `legal` takes it by value
(`prove/liveness.go:216`), copies it again for `next`, builds a string key per successor
(`canonicalKey`, sorted field names) and stores full object graphs. Measurements in §B.1:
5,000 to 11,000 states per second, 3.4 to 3.8 KB per state; the default `--cases` stops at
65,536 states, which is two-phase commit with six participants. A protocol with invariants and
liveness entries is explored twice (`exploreInvariants` caches per protocol, `liveness.go:544`;
`checkProtocolLiveness` calls `exploreProtocol` again, `liveness.go:81`).

The prototype in §B.2 shows the fix is architectural, not tuning: compile the projection and
explore packed states.

### F5. The TLA+ module `oak protocol --tla` writes is not the machine `oak prove` checks, in three ways
**Severity: medium while TLC is a cross-check; it voids the claim "TLC and `oak prove` then check one statement" (`112-protocols.md` §4). CONFIRMED by generated text and exporter code; TLC itself not run (no JVM). Reproduces at head.**

1. **Effects are sequential in Oak and simultaneous in the module.** The exporter translates
   each stored value over unprimed variables and only rejects a field assigned twice
   (`compiler/protocol_tla.go:288-324`).

   ```oak
   Swap: protocol = {
     data { a: u8, b: u8 }
     init { a: u8(1), b: u8(2) }
     initial Run
     swap: Run -> Run then { data.a = data.b; data.b = data.a }
   }
   equal_after: theorem (s: SwapState, d: SwapData) { (d.a == u8(1) && d.b == u8(2)) || (d.a == u8(2) && d.b == u8(2)) }
   ```
   `oak prove`: `decided equal_after: invariant: base all 1 cases, step all 65536 cases`.
   Module: `Swap == state = "Run" /\ state' = "Run" /\ a' = b /\ b' = a`, a swap, under which
   `Invariant_equal_after` is false at `a = 2, b = 1`.
2. **Fixed-width arithmetic is exported as unbounded.** `+ - *` map to themselves
   (`protocol_tla.go:850`). `data.m = data.m - u8(1)` from zero is 255 in Oak and
   `m' = (m - 1)` in the module; Oak refutes `never_zero_again` at the reachable state
   `{m: 100}` after the wrap, while the module leaves the declared range at that step, so at
   best `TLCTypeOK` fails where Oak wraps and the states after the wrap are never explored.
   §4b states this abstraction for Tamarin; §4 does not state it for TLA+.
3. **Several lines of one step.** Oak takes the first whose guard holds; the module takes any
   (documented in §1 and `125` §2b). `pick.oak`: `decided never_seven`, exit 0, beside the
   advisory `refuted Pick: guards of go from Run`, while the module's `Go` has both disjuncts
   and reaches `x = 7`.

Also: the six TLC-backed tests pass `-deadlock`, which disables TLC's deadlock check, and none
compares TLC's distinct-state count with Oak's (planned as Q5 in the Quint note).

### F6. The Oak-written prover (`--solver self`) disagrees with the Go ladder on protocol rows and misprints array state
**Severity: medium (this is the path the native direction leads to). CONFIRMED. Reproduces at head.**

- **False disagreement, exit 1 on a correct protocol.** `oak prove --solver self peterson.oak`
  decides all six rows and then prints
  `oak prove: the Go ladder disagrees on mutex: Go open, Oak decided`, exit 1. The comparison
  reads the Go row before the reachable-state fallback. Same on `sem_named_weak.oak`
  (`agrees on 2 of 4 rows`). The default solver exits 0 on the same file.
- **Array fields are printed as one element.** Go: `from Run with {flag: [true, false], pc: [1, 0], turn: 0}`.
  Self: `from Run with {flag: true, pc: 1, turn: 0}`, and a trap set printed as
  `{Run with {locked: false, pc: 1}; Run with {locked: false, pc: 1}; Run with {locked: true, pc: 1}}`,
  two indistinguishable entries. The row comparison checks status only, so this passes as "agrees".
- **Payload steps are outside the Oak explorer's subset.** Every protocol with a payload step
  (all of 2PC, the remap port, Mpsc, `sem_payload`) is `open ... the probe is outside the Oak
  lowering's subset (reason 11)` or `(reason 114)`; the run then also prints
  `unrecognized Oak result row` for each obligation row.
- **Off by one at the bound.** A protocol with exactly 65,536 reachable states (`wrap.oak`:
  two `u8` counters) is explored by Go and refused by the Oak twin
  (`more than 65536 reachable states`).

### F7. Fairness can only be stated per step name, with the payload existentially quantified
**Severity: medium (expressiveness; additive to fix). CONFIRMED.**

`strongly fair acquire` on `acquire(p: Proc)` is `SF_vars(\E p \in P : Acquire(p))`
(`112` §1, §4). Process 0 can starve while process 1 keeps acquiring:

```text
$ oak prove sem_payload.oak
refuted   sem_live1: eventually ... pc[0] == 1 -> pc[0] == 2: counterexample under strongly fair acquire,
          fair release: ... staying within {...pc: [1, 0]}; {...pc: [1, 1]}; {locked: true, pc: [1, 2]}}
$ oak prove sem_named.oak        # acquire0/acquire1 as separate step names, strongly fair each
decided   sem_live1 ... decided   sem_live2 ...
```

Per-process fairness, the usual TLA+ idiom `\A p \in Proc : SF_vars(Acquire(p))`, therefore
requires one copy of every step per process, which defeats the payload. The EWD426 golden makes
the same trade (`move0`, `move1`, `move2`).

### F8. No deadlock detection
**Severity: medium. CONFIRMED. Reproduces at head.** Two locks taken in opposite orders
(`$WORK/p4/deadlock.oak`) reach `{a: true, b: true, pc0: 1, pc1: 1}` with no enabled step;
`oak prove` prints `3 decided`, exit 0. TLC reports deadlock by default; the repository's TLC
tests turn that off. The explorer has the information (a state with no changing edge).

### F9. Reachability ("sometimes") properties have no form, so a healthy model exits 1
**Severity: medium. CONFIRMED.** Stateright's pilot has three `sometimes` properties; Quint has
witnesses. In Oak they are written as invariants expected to fail, so the Safe remap policy
ends `oak prove: 6 decided, 3 refuted`, exit 1. The golden suite hides this behind `// expect`
comments checked by a Go test. Also absent: action properties (`[][A]_vars`, 15 definitions in
the downstream TLA+ corpus), which need the hand-written step-obligation shape.

### F10. `--cases` is one knob for two unrelated bounds, and its help text names only one
**Severity: low. CONFIRMED.** `oak help prove`: "largest parameter domain the exhaustive decider
enumerates". It is also the cap on step values and on reachable states (`liveness.go:185`,
`238`). Raising it to explore 300,000 states also raises theorem enumeration to 300,000 cases.

### F11. Invariant synthesis is Houdini over a fixed template pool
**Severity: medium against "replace Apalache/IC3-style tools". CONFIRMED.** On a three-variable
lock mutex (`$WORK/p7/sem_scalar.oak`) the built-in pool (equalities and orders between fields
and initial literals) ends `open mutex: no inductive strengthening established`; with
`--candidates` containing `d.locked == (d.pc0 == u8(2) || d.pc1 == u8(2))` it is accepted
(`oak_synth_step: at the bit level (1619 BDD nodes)`). It cannot invent a clause, refuses array
data and imports, and runs only under `--solver go` (the path F1 makes unsound).

### F12. The inductive step is refused for refined payloads and for invariants that compare the state with `==`; arrays are not the blocker
**Severity: medium. CONFIRMED at head.** The Quint note's finding 2 says "arrays stop the
inductive and synthesis rungs". Arrays stop enumeration and synthesis only. The bit-level step
handles them, including a payload-indexed store. Three probes isolate the two real causes:

| Probe | Step obligation |
| --- | --- |
| `e10`: plain `u8` payload indexing `[2]u32` data | `decided ... step at the bit level (9078 BDD nodes, parameters in blocks)` |
| `e9`: refined payload `Slot = u8 where value < 2`, scalar `u32` data, no array | `open ... bit-level: parameter step: RegStep is not a fixed-width scalar, record, or sum type` |
| Golden two-phase commit with `(p: Participant)` rewritten as `(p: u8)` | `consistency`: the step now runs and is refuted at an unreachable state (`stages[0]=7, commit_sent=1, abort_sent=1`), the result the note wants from Q3. `agreement`: `open ... the body contains a call to agreement whose body contains the aggregate s in scalar position`, because its body says `s == .Committed` |

So: (1) a refinement type inside a step's payload is refused, although a refined theorem
parameter is already read as "its base under the predicate as a hypothesis" (`125` §3); (2) a
sum-typed state compared with `==` or `!=` in the invariant is refused. Both are local
extensions of the lowering, smaller than "flatten arrays". Until then every protocol whose
process identity is a refined payload (all of the goldens, the remap port, Mpsc) falls to
explicit exploration, and a user can get the inductive rung today by spelling the payload `u8`.

### F13. TLC is unpinned in CI although a pinned copy is vendored, and the TLC tests skip silently
**Severity: low. CONFIRMED.** `ci.yml:62` downloads `releases/latest/download/tla2tools.jar`.
`experiments/verification-poc/tools/tla2tools.jar` (4.5 MB, sha256 in `tools.lock.json`, with a
note that upstream rebuilds the asset in place) is in the tree. Six tests
(`compiler/e2e_protocol_{array,liveness,invariants,record_payload,replica_logs}_test.go`,
`protocol_refine_test.go`) `t.Skip` when Java or the jar is missing; no `OAK_REQUIRE_TLC` exists.

### F14. `lib/rpc` declares no protocol; its "protocol verification" is interoperability and mutation testing
**Severity: low (claim wording). CONFIRMED.** Commit `c627dfb0` ("... with protocol
verification") adds no `protocol`, `theorem`, TLA+ or model. `lib/rpc/Makefile` runs race tests,
Go and Oak fuzzing, `tools/mutations.py` (four seeded faults), a virtual-time dispatcher
simulation and loopback interop. HTTP/2 framing and flow control are Go behind the FFI. The one
library that speaks real network protocols is outside the model-checking machinery.

### F15. Step names project to variants by capitalizing one letter, which produces `Decides_commit` and the collisions of F1
**Severity: medium (freeze). CONFIRMED.** `stepVariant` is
`strings.ToUpper(step[:1]) + step[1:]` (`prove/liveness.go:140-145`, mirroring the projection).
`decides_commit` becomes `.Decides_commit` (I wrote `.DecidesCommit` first and got
`OAK-T1401: variant DecidesCommit not found in ADT TwoPhaseStep`), while the protocol name goes
the other way by full case conversion (`TwoPhase` to `two_phase_`). A step `open` and a state
`Open` project the same variant name into two types.

### F16. No scheduled workflow has ever run (outside my scope, one line of evidence)
`gh run list -R SCKelemen/oak --event schedule --limit 5` returns `[]`, although
`model-check.yml`, `invariant-synthesis.yml` and others declare a nightly `cron`. The Stateright
job has seven runs on record, all from pushes or pull requests touching `spec/stateright/**`;
in the latest its work took 40 s after 44 minutes in the queue. See "Outside my scope".

---

## A. Dependency map (question 1)

| Tool | Where | What it checks | Who runs it | What rests on it |
| --- | --- | --- | --- | --- |
| **TLC** | Six Go tests in `compiler/` | The generated modules of a few small protocols "model-check as is"; fairness is load-bearing in one; a refinement of a hand-written module in one | `ci.yml` (Java 21, unpinned `latest` jar); skipped elsewhere | The claim that the TLA+ projection is checkable. No Oak component's correctness. No state-count parity |
| | `oak protocol --conform --tlc` | Refinement of a hand-written module against the projection | The user, when a JVM exists | `112` §4a's fallback for modules outside the normal form |
| | `experiments/verification-poc` | Parity of five toy models against TLC 1.8.0 (vendored jar), with Z3 and CaDiCaL | `verification-poc.yml` | An experiment; not the product |
| | **Downstream `SCKelemen/os`, `spec/tla/`** | **37 modules, 3,742 lines, 33 configs, 60 named invariants, 26 named properties.** Four modules are generated by `oak protocol --tla` (IrqLine, Preemption, Rendezvous, WakeupVcpu), four are hand-written property modules over those (`*Check.tla`), and 29 are hand-written models (scheduler, IPC, MPSC queue, rings, capability space, loader, virtual interrupts, timers) | That repository (read here through `gh api`, read-only) | The OS design. This is the real TLA+ estate; issue #108 calls it the acceptance corpus |
| **Apalache** | Nowhere | Nothing. Mentioned in checklists and `75-standard-library.md:42` | Nobody | Nothing |
| **Quint** | Nowhere | Three examples ported by hand to `golden/quint/` (13 rows); verdicts transcribed from Quint's comments | `go test ./prove -run TestQuintGolden` (Oak only) | A regression corpus for `oak prove` |
| **Stateright** | `spec/stateright` (673 lines of Rust, pinned 0.31.0 and Rust 1.91.1) | One hand-written remap/reclamation model, five policies, 4,247 states in total, three safety and three reachability properties, replayed witnesses | `model-check.yml`, on pushes to that directory | "Bounded model-checking evidence"; by its own README it grants no optimizer permission and discharges no Lean premise |
| **Tamarin** | `spec/tamarin/crypto` (three hand-written theories, 145 lines) | Symbolic secrecy and authentication of a signed DH and an ACME request, one negative control | `crypto.yml`, Tamarin 1.12.0 and Maude pinned by digest | Crypto protocol claims in `stdlib/CRYPTO.md`. `oak protocol --tamarin` is specified (`112` §4b) and not implemented |

What the downstream corpus uses (modules out of 37): `\E` 27, `\A` 17, `EXCEPT` 16, function
and record constructors 19, `FiniteSets` 11, `SUBSET` 5, `CHOOSE` 5, `Sequences` 4, `UNION` 2,
`RECURSIVE` 1; weak fairness 10, strong fairness 2, leads-to 11, `<>` 4, no `[]<>` or `<>[]`;
15 action properties; one `SYMMETRY`, one `CONSTRAINT`. Constants are tiny (`Cap = 2`,
`Threads = {t0, t1, t2}`).

Tamarin is symbolic cryptographic analysis (an adversary, equational theories, unbounded
sessions). It is not in the maintainer's replacement list and a state-space explorer does not
replace it. I recommend saying so in `112` §4b and keeping the pinned job.

## B. Hands-on measurements (question 2)

Machine: 16 cores, load average 12 to 212 during the runs. Counts are exact; times are ranges.

### B.1 `oak prove` today, two-phase commit with N participants (generator `$WORK/gen/gen2pc.py`, the shape of the golden port)

| N | Reachable states | Step values tried per state | Transitions (legal steps) | `oak prove` wall | CPU | Peak RSS | Go baseline, packed `u64` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 3 | 288 | 14 | 1,037 | 0.11 s | 0.10 s | 46 MB | 62 µs |
| 4 | 1,568 | 18 | 7,393 | 0.18 s | 0.18 s | 51 MB | 130 µs |
| 5 | 8,832 | 22 | 51,665 | 0.7–0.8 s | 0.9–1.0 s | 77–79 MB | 1.2 ms |
| 6 | 50,816 | 26 | 355,649 | 4.6–9.9 s | 6.9–9.9 s | 220 MB | 16 ms |
| 7 | 296,448 | 30 | 2,418,113 | 44 s (`--cases 400000`) | 63 s | 1,170 MB | 66 ms, 27 MB |
| 8 | 1,745,408 | 34 | 16,268,289 | not run | | est. 6.5 GB | 0.41 s, 135 MB |
| 9 | 10,340,352 | 38 | 108,441,857 | | | | 3.6 s, 731 MB |
| 10 | 61,515,776 | 42 | 716,983,297 | | | | 21 s, 3.3 GB |

- The transition column is the baseline's count of legal (state, step) pairs; `oak prove`
  reports states only.
- Largest state space decided within a minute: **296,448 states** (8.9 million legality
  evaluations and 2.4 million transitions), with the bound raised by hand. Default bound: N = 6.
- Rate: 5,000 to 11,000 states per second; 3.4 to 3.8 KB per state.
- N = 7 with the default bound is `open ... more than 65536 reachable states`, exit 1, after 4 s.

### B.2 A compiled explorer written in Oak (prototype, `$WORK/gen/genexplorer.py`, 142 lines of Oak with the protocol)

The program declares the same protocol, packs `(state, data)` into a `u64`, and runs breadth
first over an open-addressing table, calling the **compiled projection** `two_phase_legal` and
`two_phase_next` of that declaration. Built with `oak build` (C backend).

| N | States found | CPU | Wall | Peak RSS | Against `oak prove` |
| --- | --- | --- | --- | --- | --- |
| 6 | 50,816 | 0.02 s | 0.025 s | | about 300 times less CPU |
| 7 | 296,448 | 0.12–0.13 s | 0.14–0.47 s | 9.8 MB | about 500 times less CPU, 120 times less memory |
| 8 | 1,745,408 | 1.19–1.23 s | 1.8–2.1 s | 35 MB | `oak prove` not attempted |

That is 1.4 to 2.4 million states per second, single-threaded, at 20 to 33 bytes per state,
from Oak source through the existing backend, with the shipped transition function as the
model. The pack and unpack functions were written by hand for this model; the compiler can
derive them the way it derives `test_encode`.

### B.3 The Stateright pilot, ported (generator `$WORK/gen/genremap.py`, about 45 lines of Oak per policy)

| Policy | Stateright states (recorded) | `oak prove` states | Difference | Safety verdicts (ack / old refs / stale), Stateright violating-state counts | Oak verdicts |
| --- | --- | --- | --- | --- | --- |
| Safe | 182 | 185 | 3 boot states | 0 / 0 / 0 | decided / decided / decided |
| SkipPublicationWait | 1,053 | 1,056 | 3 | 0 / 210 / 57 | decided / refuted / refuted |
| SkipInflightDrain | 416 | 419 | 3 | 0 / 92 / 28 | decided / refuted / refuted |
| SkipInvalidation | 942 | 945 | 3 | 0 / 232 / 124 | decided / refuted / refuted |
| SkipCompletionWait | 1,654 | 1,657 | 3 | 808 / 360 / 268 | refuted / refuted / refuted |

The three reachability properties are witnessed in every policy. Each run takes 0.2 to 0.4 s.
What the Rust crate still gives that Oak does not: transition counts, counts of violating
states, replayed witness traces, a `sometimes` property form, four initial states without boot
steps, and one source for five policies.

### B.4 Other protocols

| Protocol | States | Result |
| --- | --- | --- |
| Peterson, two processes, six weak-fairness assumptions | 20 | `mutex` decided on reachable states (step refuted at an unreachable state); `flags` inductive at the bit level; both leads-to entries decided |
| Peterson without `fair exit1` | 20 | leads-to refuted, trap `{pc: [2, 3]}` |
| Lock mutex, payload steps, `strongly fair acquire` | 8 | starvation: refuted (F7) |
| Lock mutex, per-process step names, strong fairness | 8 | decided; with weak fairness refuted |
| Racy lock (planted bug) | | `mutex` refuted at `{pc: [2, 2]}`; `oak test` finds it on attempt 22 and shrinks to four steps |
| Two-phase commit N = 3, coordinator commits on any vote (planted) | | `consistency` refuted at `stages: [2, 3, 0]` |
| **Downstream `Mpsc.tla` ported** (`$WORK/p10/mpsc.oak`, Producers = 2, Cap = 2, MaxEnq = 4) | 624 | `exclusive`, `bounded`, `published_valid` decided in 0.4 s; the module's own mutation (delete the CAS guard) refutes `exclusive` at `pc: [2, 2], cpos: [0, 0]`, the failure its comment says TLC finds |
| Quint goldens | 288 / 40 | as pinned |

Random simulation (`oak test --runs 2000`, histories of at most 16 steps, Peterson): 7.4 s with
one worker, 4.3 s with four, build included; roughly 300 to 500 cases per second. It samples;
it reports no coverage of the 20 states and cannot say "complete".

What is refused: more than `--cases` states or step values; a `u32` payload in the
reachable-state rung; refined payloads and state equality in the bit-level step, arrays in
enumeration (F12);
array data and imports in synthesis; payload steps in the Oak-written explorer (F6);
loops, calls and some forms in the TLA+ export; `[N]T{...}` with a named constant `N` (parse
error, so sizes are literals); a second `init`; a wildcard source state.

---

## 4. Freeze risks

`STABILITY.md:44` lists protocol declarations, `fair`/`eventually` and invariant theorems as
"stabilizing". New body entries are compatible later (an entry has no colon, a transition line
does), so the list below is only what cannot be changed once programs and proofs depend on it.

| # | Surface | Why it cannot change later | Decision needed | Recommendation |
| --- | --- | --- | --- | --- |
| R1 | **Several lines of one step from one state.** Code and `oak prove` take the first enabled line; the TLA+ module and the planned "every-line reading" (Quint note, Q2) take any | It is the meaning of a declaration; verdicts flip (`pick.oak`) | One reading, everywhere | **Ordered lines everywhere**, like match arms. Nondeterminism is the choice of step and payload, which is also what a simulation tape draws. Make the exporter emit `g1 /\ ~g0`. Drop Q2. The checker then verifies the behaviors of the code, not a superset, which matters for liveness |
| R2 | **Effects are sequential statements** (a later store reads an earlier one) | Same | State it in `112` §1 | Sequential (it is Oak). The exporter must substitute or refuse a read after a write (F5) |
| R3 | **Projected names**: `NameState`, `NameStep`, `name_legal`, `name_next`, `NameMonitor`, `name_observe`, `name_handle`, `To<State>`, `name_liveK_from/to`, the step variant spelling, and the `oak prove` row names `name_liveK` | Programs call them; gates grep rows. Index-named liveness rows renumber when an entry is inserted | Fix the spelling rules now | Step variants in PascalCase (`decides_commit` to `DecidesCommit`); reject a step whose variant equals a state name of the same protocol, or qualify; optional labels on `eventually` entries (`progress: eventually P -> T`) and label-named rows |
| R4 | **`fair step` over a payload is existential** | Verdicts depend on it (F7) | Confirm, and reserve the universal form | Keep the existential meaning, add `fair each step` (per payload value) before or after 1.0; write the quantifier into `112` §1 in words, not only as a TLA+ formula |
| R5 | **`oak prove` verdict vocabulary and exit status**: `refuted` for "not inductive" (F2); advisory rows; witnesses as `refuted` rows (F9) | CI scripts key on the exit status and the four words | Define each word once | `refuted` only with a reachable or universal counterexample; "not inductive" is `open`; add `reachable` entries so a witness is a pass |
| R6 | **`--cases`** bounds theorem domains, step values and states | A flag in the frozen CLI | Split | `--cases` for theorem domains; `--max-states` (and a time budget) for exploration |
| R7 | **The choice tape never learns a draw's arity** (`stdlib/testing.oak:133`; testing reviewer R3) and the command carrier holds at most two scalars per command | Corpora and replay artifacts depend on the bytes | Add the hook before the format is frozen | `oak_test_host_choice(arity)`; freeze replay, not generation; let a `commands-v2` carry record payloads so every protocol step is encodable |
| R8 | **`oak protocol --tla/--cfg/--conform/--tlc/--map/--against-cfg`** | Frozen CLI for a tool the direction retires | Stability label | Mark the command experimental in 1.0; do not promise the module's text |
| R9 | **`refuted`/`decided` row detail text** is the only carrier of states, rungs and counts | Tools will parse prose | Machine output | `oak prove --json` with status, rung, states, transitions, depth, digest and the trace, versioned (shared with the testing reviewer's TI-11) |

## 5. Gaps against what a 1.0 user would expect

### 5.1 Feature comparison (question 3)

P = present, p = partial, A = absent. "After 1.0?" says whether it can be added compatibly.

**TLC**

| Capability | Oak today | Notes | After 1.0? |
| --- | --- | --- | --- |
| Explicit-state safety over all reachable states | P | Correct counts; slow (F4); unsound under F1 | n/a |
| Error trace | A | State only (F3) | yes, but it is the first thing a user needs |
| Liveness under weak and strong fairness | P | `<>T` and `P ~> T` only; fairness per step name (F7) | yes |
| General temporal formulas (`[]<>`, `<>[]`, nested) | A | Not used by the downstream corpus | yes |
| Action properties `[][A]_vars` | A | Hand-written step theorems only | yes |
| Deadlock check | A | F8 | yes |
| Symmetry reduction | A | One downstream module uses it | yes |
| State and action constraints | p | Guards and `--cases` | yes |
| Simulation mode | P | `oak test`: typed command histories with shrinking and strict replay, which TLC's simulation mode does not have | n/a |
| Multiple initial states, `CONSTANT` parameters | A | Boot steps; literal sizes | yes |
| Refinement between specifications | A | Only through TLC itself (`--conform --tlc`) | yes |
| Parallel, disk-backed, checkpointed search | A | Single-threaded, in memory | yes |
| Coverage statistics, state-graph dump | A | | yes |

**Apalache**

| Capability | Oak today | Notes | After 1.0? |
| --- | --- | --- | --- |
| Inductive invariant check | p | Base and step at the bit level (BDD, or CNF with LRAT under `--solver self/sat`); refused for refined payloads and for state equality in the invariant (F12) | yes |
| Symbolic bounded checking (k steps) | A | No transition-relation unrolling; the only BMC is Z3 in `experiments/verification-poc` | yes |
| Counterexamples for wide data (`u32`, unbounded payloads) | p | Inductive counterexamples only, possibly unreachable (F2) | yes |
| Type checking of specifications | P | Stronger: guards and effects are ordinary Oak through every compiler gate | n/a |
| Certificates | P (inductive rung) | LRAT checked by two kernels; Apalache trusts Z3 | n/a |

**Stateright**

| Capability | Oak today | Notes | After 1.0? |
| --- | --- | --- | --- |
| `always` over a `Model` | P | B.3 | n/a |
| `sometimes` | p | Negated invariant, exit 1 (F9) | yes |
| `eventually` | P | Fair-cycle search with declared fairness; Stateright has no fairness assumptions and documents limits on cycles (from its documentation, not re-checked here) | n/a |
| Replayable discoveries | A | F3 | yes |
| Actor models with a network (loss, duplication, reordering), timers, crashes | p | Protocols have no channel primitive; `SimQueue`, `SimDisk`, `SimSched`, `SimProcess` exist for scenarios but scenarios are only sampled | yes |
| Linearizability and sequential-consistency testers | A | | yes (a library) |
| Symmetry reduction by representative | A | | yes |
| Explorer UI | A | | yes |
| The model is the running code | **P, uniquely** | The projection compiles; Stateright runs actors over UDP, Oak compiles the machine | n/a |

**Quint**: typed specification language P (it is Oak); REPL p (`oak repl` exists, no protocol
stepping); random simulator P (`oak test`); nondeterministic `oneOf` p (payload choice; R1);
`quint verify` through Apalache A (see Apalache); inductive strengthening by `#updr` p (F11).

**Tamarin**: out of scope (see §A).

### 5.2 Expressiveness of the protocol language (question 4)

| Need | Today | Evidence | Syntax decision before the freeze? |
| --- | --- | --- | --- |
| Unbounded or parametric process counts | A. Fixed arrays, literal sizes; I needed a Python generator to move from N = 3 to N = 8 | `[N]Bool{...}` with `N: u32 = 3` is a parse error | No (a parameter list on `protocol` is additive) |
| Data in state | P. Scalars, `Bool`, enums, fixed arrays, records, arrays of records, 2-D arrays | `e1`, `e6`, remap port | No |
| Sets, sequences, maps | A as types; encoded as flag arrays and array-plus-length | Mpsc port: `published \subseteq 0..MaxEnq` became `[5]Bool` | No |
| Message channels, network faults | A as constructs; flags per message, extra steps for loss | Quint port's own note | No |
| Nondeterministic choice | Payload or separate step names only | R1 | **Yes (R1)** |
| Nondeterministic initial state | A; boot steps add states and force invariants to hold in them | `protocol declares its initial data once` | No |
| A step from any state | A; one line per source state (nine lines for three steps in the golden) | `reset: * -> Idle` is a parse error | No |
| Refinement between two protocols | A | | No |
| Composition of protocols | A; a theorem over two state types is a plain universal statement (`two_protocols.oak`) | | No |
| Stuttering | P; implicit, TLA+-style | `liveness.go` comment and tests | Already fixed by semantics |
| Action fairness | p; per step name, existential over payload | F7 | **Yes (R4)** |
| Effect ordering | Sequential | F5 | **Yes (R2)** |
| Guards calling program functions | P for the prover; refused by the TLA+ export | `e3` | No |

### 5.3 Conformance between the model and the running code (question 5)

| Link | What it establishes | How far it is checked today |
| --- | --- | --- |
| The code calls the projection (`name_next`, or the static `name_t` on a typed handle) | The implementation's transitions are the model's by construction | The checker runs the same functions, but in the Go interpreter, not the compiled ones; `--witness` covers exhaustive theorem rows only. Table lowering is compared with the branch tree on every state and byte for data-less machines (`spec/oak/protocols.oak`), with abstract Lean statements (`Oak.Protocol.runSink_correct`, `ProtocolClasses.lowering_correct`) not tied to the compiler's output |
| Typestate (`via`, §5a; static projection §2b) | An illegal control transition is a type error | Compile time, control state only: a `via` line carries no guard, so data guards are not enforced on hand-written callables |
| Conformance monitor (`name_observe`, `name_conforms`) | A run fed to the monitor took only legal steps | **No `.oak` file in the repository calls it**; three Go end-to-end tests do. It is trace validation of the runs someone feeds it |
| Typed-command histories in `oak test` | Model and implementation agree on sampled histories | Sampled; a handful of example files (`examples/testing/protocol_test.oak`, `protocol_data_test.oak`, `irq_test.oak`, `examples/timesim/lease_test.oak`) |
| `oak protocol --conform` | A hand-written TLA+ module's text equals the projection's normal form, or refines it under TLC | Text against text; says nothing about code |
| Lean extraction | | No protocol-specific statement is generated (`112` §6) |

So: for an implementation that *is* the projection, conformance is by construction but the
checked artifact is the interpreter's reading. For a hand-written implementation (the
downstream OS scheduler, `lib/rpc`, anything with data guards) conformance is sampled or
absent. The native design can close both: explore with the compiled projection (the checked
function is the shipped function), and explore the product of a small implementation scenario
and its monitor exhaustively through `oak test --explore`.

## 6. Debt and maintainability

- **Three explorers, none authoritative**: the Go interpreter loop (`prove/liveness.go`, 601
  lines), the Oak term-probe twin (`prove/solver/explore.oak`, 2,034 lines, data-less and
  payload-less subset, F6), and the random runner. Pick a primary (compiled) and one twin.
- **No formal statement and thin tests for the fair-cycle search.** No Lean module mentions it;
  "strongly fair" appears once in the Go tests of `prove/`. Named test to add:
  `TestFairTrapAgainstBruteForce`, random graphs of at most eight states with random weak and
  strong step sets, compared with an explicit lasso enumeration.
- **No test runs `prove` twice.** F1 is invisible to a single run. Named test:
  `TestProveVerdictsAreDeterministic` over a corpus with shared variant names, 50 runs.
- **Row comparison under `--cross go` checks status only** and reads the Go row before the
  reachable-state fallback (F6).
- **The TLC tests are sanity checks of an exporter**, each with its own copy of the
  `exec java -cp ... tlc2.TLC -deadlock` block, and skip silently (F13).
- **`liveGraph` stores every state three ways** (object graph, string key, map entry) and
  `canonicalKey` sorts field names for every successor.
- **Golden expectations live in comments** parsed by a Go test (`// expect "row" decided
  quint=holds`), because the tool has no machine output and no witness form.
- **`temporal.yml` is the time library**, a name that will confuse once temporal properties
  have a workflow.

## 7. Plan and recommended work items (question 6)

### 7.1 One engine, two front doors

The unifying idea is a transition system whose **choices announce their arity**.

- In a protocol the choices are the step and its payload; arities come from `NameStep` and the
  refined payload types. The state is the data record.
- In a `Sim` or `Property` scenario the choices are the draws. Today `test_range` hides the
  bound in Oak code; with `oak_test_host_choice(arity)` the host sees it. The state is whatever
  the scenario hashes through an optional `testing_state(view)` hook.
- Three drivers over that interface: **random** (today's tape), **replay** (today's strict
  replay), **enumerate** (new: breadth first over explicit states for protocols; depth first
  by re-execution or fork for scenarios, pruned by state hash).
- One counterexample: the list of choices. For a protocol that is a typed step list in the
  existing `commands-v1` artifact, so a trace from `oak prove` is a regression test for
  `oak test --replay`, and a failing tape from `oak test` can be printed as states by the prover.

`oak prove` gives complete verdicts on declared protocols (reachability, invariants, action
properties, deadlock, liveness under fairness). `oak test --explore` gives bounded-complete
verdicts on scenarios (`explored: 18,432 states, depth <= 12, complete`), which is what
replaces Stateright's actor models: actors, a network with faults and a scheduler written as
ordinary Oak over `SimQueue` and `SimSched`.

### 7.2 Algorithms, in the order they pay

1. **Compiled explicit-state engine** (prototype measured in §B.2). The compiler derives a
   canonical pack and unpack for the data record and a step enumerator from `NameStep` (the
   `derive` mechanism); the runtime, written in Oak, is an open-addressing table of packed
   states, a frontier, and a parent index plus step per state for shortest traces. Edges are
   kept only when liveness entries exist; Tarjan runs iteratively over them.
2. **Traces and lassos** from parents; replay through the compiled projection as an
   independent check of every refutation.
3. **Inductive rung for real protocols**: admit refined payloads and state equality in the
   bit-level step (F12), arrays in enumeration and synthesis (the Quint note's Q3), and split
   the step obligation per line so a failure names the action.
4. **Bounded checking and k-induction** on the transition relation as clauses, using the
   existing Tseitin encoder, the CDCL solver in Oak and LRAT. This is the Apalache role, and
   the only way to get traces for `u32` data that enumeration cannot cover.
5. **IC3/PDR** over the same clauses, replacing the template pool of `--synthesize`. Its output
   is an inductive invariant, which the three existing obligations re-check.
6. **BDD reachability** (needs a relational product and renaming beside `apply`, `ite`,
   `restrict` in `asm/bdd.go`), mainly as a certificate producer: see 7.3.
7. **Symmetry reduction** by declaring an index type symmetric and canonicalizing the arrays
   it indexes, with a syntactic check that the protocol does not order or name its values.
8. **Scenario exploration** in `oak test`, then sleep sets or DPOR.

### 7.3 Trust story

| Verdict | Evidence today | Proposed for 1.0 | Later |
| --- | --- | --- | --- |
| `refuted` with a trace | None (a state) | Self-certifying: replay the trace through the compiled projection and evaluate the property | |
| `refuted` liveness | None | Self-certifying lasso: replay stem and cycle, evaluate each fairness condition on the cycle | |
| `decided`, inductive | BDD uncertified, or LRAT in two kernels | LRAT for every protocol obligation; split per line | Lean statement of the obligation shape |
| `decided`, all N reachable states | One interpreter (F1 shows the risk) | Two independent explorers (compiled, interpreted) must agree on state count, transition count, depth and an order-independent digest of the state set, as the Stateright pilot does with its second traversal | The reachable set as an inductive invariant (BDD or clause set) with three LRAT checks: Init inside it, closed under every step, inside the property |
| `decided` liveness | One implementation | Twin agreement on the component structure; brute-force differential test | Ranking certificates |

### 7.4 Counterexample presentation

Shortest trace, one line per step with the step name, payload and only the fields that
changed; `--json` with full states; the artifact path and the `oak test --replay` command;
for liveness the stem, the cycle, "back to state k", and the fairness assumption that would
have broken the cycle if stated; for a failed induction the words "may be unreachable" and
the names `Run`, `enter1` instead of tags.

### 7.5 Performance targets and benchmark set

Targets for the reference machine (single thread unless stated). The explicit-engine numbers
are bracketed by the prototype of §B.2; the others are proposals to be confirmed by the first
implementation:

- Explicit engine: at least 1 million states per second on the two-phase commit family; at
  most 32 bytes per state including the parent link; 10 million states in 60 s (N = 9);
  100 million within 16 GB.
- `oak prove` on every protocol in the repository and the golden suite: under 1 s each.
- Liveness: fair-cycle search over a million-state graph in under 10 s.
- Inductive: `agreement__step` for N = 7 two-phase commit decided with a certificate in under
  10 s; IC3 finds the lock-mutex strengthening of F11 without candidates in under 1 s.
- Interpreted twin: required to agree up to 100,000 states, sampled above.

Benchmark set (`benchmarks/model-check/`, counts recorded in the file, a CI job that fails on a
count change and reports states per second): two-phase commit N = 3..9 (288; 1,568; 8,832;
50,816; 296,448; 1,745,408; 10,340,352), Peterson, Bakery at 2 and 3, EWD426 (40) and EWD840,
dining philosophers at 5, the remap model (185; 1,056; 419; 945; 1,657), Mpsc (624; mutant
1,402), single-decree Paxos (three acceptors, two proposers, two values, two ballots), Raft
(three servers, two terms, log length two), and five downstream modules (Scheduler, IPC, Ring,
VirtQueue, Mpsc) once ported.

### 7.6 Order of retirement

1. **Stateright**: first. The native port already matches every recorded number; it needs
   traces, transition counts and a `reachable` form (MC-03, MC-07, MC-08). Then delete
   `spec/stateright` and `model-check.yml`.
2. **TLC in this repository's tests**: replace the six TLC blocks by the twin-agreement check
   and recorded counts; until then pin the vendored jar and fail instead of skipping (MC-18).
3. **The downstream TLA+ modules**: port the 33 hand-written ones, record TLC's distinct-state
   counts once for parity, retire. The four generated ones retire with the export.
4. **Apalache**: nothing to remove; its role is filled by items 3 to 5 of §7.2.
5. **Quint**: nothing runs; the goldens stay as corpus.
6. **`experiments/verification-poc`** TLC parity: retire with the experiment.
7. **Tamarin**: stays.

### 7.7 Work items

| ID | Title | Why | Acceptance criterion (testable) | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| MC-01 | Resolve contextual variants by checked type in the interpreter | F1 | `single.oak`, `shared_states.oak`, `two_adts.oak --solver go` refuted in 200 of 200 runs; `TestProveVerdictsAreDeterministic` (50 runs, collision corpus) passes; `ewd426.oak` plus the planted invariant is refuted every run | S | P0 | |
| MC-02 | "Not inductive" is `open`, never `refuted` | F2 | `oak prove --cases 4000 peterson_u8.oak` prints `open mutex: not inductive (counterexample to induction at ...; reachability unknown: more than 4000 states)`; `__step` rows of candidates are advisory; `125` §2a agrees with §2c and §3 | S | P0 | |
| MC-03 | Counterexample traces and lassos, written as replay artifacts | F3 | `racy_lock.oak` prints `check0, check1, take0, take1` with changed fields; `oak test --replay` of the written artifact fails with the same invariant on the C and native lanes; a liveness refutation prints stem and cycle and replays | M | P0 | MC-08 |
| MC-04 | Compiled exploration engine in Oak, shared by `oak prove` and `oak test` | F4, direction | Benchmarks of §7.5 meet the targets; counts equal the table in §B.1; the interpreter path remains as twin | L | P0 | MC-06 |
| MC-05 | Freeze the four semantic decisions in `112` | R1, R2, R3, R4 | Spec text for ordered lines, sequential effects, the fairness quantifier, PascalCase step variants, labeled `eventually` entries; a step whose variant equals a state name is `OAK-M0301`; goldens updated | M | P0 | maintainer |
| MC-06 | Choice arity and state hooks in the test host | R7 | `oak_test_host_choice(arity)` and `testing_state(view)` exist; replay of every stored corpus entry is unchanged; a `Sim` test can be enumerated to depth 8 | M | P0 | testing reviewer TI-07 |
| MC-07 | Property forms: deadlock row, `reachable`, action properties | F8, F9 | `deadlock.oak` reports the state and trace; `remap_Safe.oak` with three `reachable` entries exits 0; an action property over the downstream `GenerationMonotone` shape is decided | M | P0 | MC-04 |
| MC-08 | `oak prove --json`, versioned | R9 | One record per row: status, rung, states, transitions, depth, digest, trace; the Quint golden test reads JSON instead of comments | S–M | P0 | TI-11 |
| MC-09 | Inductive step: refined payloads as base-under-hypothesis, state equality as a tag comparison, one obligation per line; arrays in enumeration and synthesis | F12 | `e9` decides at the bit level; `agreement__step` of the unmodified golden decided; `consistency__step` reported "not inductive" with its state; `--synthesize consistency` returns a checked strengthening | M | P0 | MC-02 |
| MC-10 | Self-hosted explorer parity | F6 | `--solver self` exits 0 on `peterson.oak`; state text equals Go's byte for byte on arrays; payload steps explored; the bound is inclusive in both | M | P0 | |
| MC-11 | Benchmark suite and CI gate | §7.5 | `benchmarks/model-check/` with recorded counts; a job that fails on a count change and publishes states per second | M | P0 | MC-04 |
| MC-12 | Retire Stateright | §7.6 | `remap` policies in `golden/`, counts 185/1,056/419/945/1,657 pinned, nine counterexamples and fifteen witnesses replayed; `spec/stateright` and `model-check.yml` removed | S | P0 | MC-03, MC-07 |
| MC-13 | TLC in CI: pin, require, then replace | F13 | `ci.yml` uses the vendored jar by digest; `OAK_REQUIRE_TLC=1` fails a skip; later the six tests use twin agreement and Java leaves `ci.yml` | S, then M | P0 | MC-04 |
| MC-14 | Separate `--max-states` from `--cases`; explore once | F10, F4 | Help text names both; a protocol with invariants and liveness reports one exploration | S | P0 | |
| MC-15 | Bounded checking and k-induction with LRAT | Apalache role | A `u32` counter protocol violated at depth 12 is refuted with a replayed trace; a 2-inductive property is decided with certificates | L | P1 | MC-09 |
| MC-16 | IC3/PDR in place of the template pool | F11 | `sem_scalar.oak` strengthened with no candidates; the Quint two-phase commit strengthening found and re-checked | L | P1 | MC-15 |
| MC-17 | Fairness per payload value | F7 | `sem_payload.oak` with `strongly fair each acquire` decides both leads-to entries | S–M | P1 | MC-05 |
| MC-18 | `oak test --explore` for scenarios | Stateright actors | The event-driven log scenario explored to a stated depth with a completeness line; a seeded bug found with the shortest history | L | P1 | MC-04, MC-06 |
| MC-19 | Reachable-set certificate | §7.3 | For Mpsc and N = 5 two-phase commit, three LRAT-checked obligations replace "holds on all N reachable states" | M–L | P1 | MC-09 |
| MC-20 | Symmetry reduction | TLC, Stateright | N = 7 two-phase commit explored in the quotient with the same verdict; a protocol that orders participant ids is refused | M–L | P1 | MC-04 |
| MC-21 | Differential test of the fair-cycle search | §6 | `TestFairTrapAgainstBruteForce` over 10,000 random graphs | S | P1 | |
| MC-22 | Port the downstream TLA+ corpus | §7.6 | Five representative modules in `golden/tla/` with TLC's counts recorded; then the remaining 28 in the OS repository | L | P1 | MC-07, MC-17 |
| MC-23 | TLA+ export: correct or label | F5 | Read-after-write refused or substituted; wrap emitted or declared in the header; ordered lines emitted | S–M | P1 | MC-05 |
| MC-24 | Protocol parameters, nondeterministic `init`, wildcard source | §5.2 | One source file checks two-phase commit for N = 3..7 | M | P2 | |
| MC-25 | Linearizability tester library; parallel search | Stateright, TLC | Register and queue histories checked; 8-thread speedup above 5 | L | P2 | MC-18 |

## 8. Open questions for the maintainer

1. **Ordered lines or nondeterministic lines (R1)?** The Quint note plans the every-line
   reading in the prover. Recommended: ordered lines everywhere; choice is a payload. It keeps
   one meaning for code, prover and simulation, and costs a small exporter change instead of a
   second semantics.
2. **Is "decided on all N reachable states" acceptable for 1.0 without a certificate?**
   Recommended: yes, with two independent explorers agreeing on a digest and every refutation
   replayed; the reachable-set certificate (MC-19) follows.
3. **Does the TLA+ export survive TLC's retirement?** Recommended: keep it one release as an
   experimental, non-gating export with its abstraction stated; remove `--conform` when the
   last hand-written module is ported.
4. **`fair step` over a payload: keep existential (R4)?** Recommended: keep, add
   `fair each step`.
5. **Where does a user go: `oak prove` or `oak test`?** Recommended: both doors, one engine and
   one trace format (§7.1); `oak prove` for declared protocols, `oak test --explore` for
   scenarios.
6. **Status vocabulary.** Recommended: keep four words, add a machine-readable rung, and make
   witnesses `reachable` entries that pass.
7. **Is the downstream OS corpus part of the v1 gate?** Recommended: five ported modules in
   this repository as the acceptance corpus; the rest tracked in the OS repository.
8. **Default exploration budget.** Recommended: `--max-states` 10 million once compiled, with a
   time budget and a clear `open` when either is reached.
9. **Tamarin.** Recommended: state in `112` §4b that symbolic cryptographic analysis is not a
   1.0 goal and that the three theories stay on the pinned external tool.

## Outside my scope

- **The interpreter's variant resolution (F1) is not specific to `oak prove`.** Anything that
  evaluates Oak in the Go interpreter (the REPL, compile-time evaluation if it goes through
  `evaluator.Eval`, the differential witnesses' reference side) reads `.V` the same way.
  Evidence: `evaluator/evaluator.go:1559-1596`. Owner: compiler-pipeline or type-system.
- **Scheduled workflows never run.** `gh run list -R SCKelemen/oak --event schedule` is empty
  for the repository; at least `model-check.yml`, `invariant-synthesis.yml` and `temporal.yml`
  declare a `cron`. Owner: ci-release.
- **A 4.5 MB third-party jar is committed** (`experiments/verification-poc/tools/tla2tools.jar`,
  TLA+ tools, MIT) with its provenance in `tools.lock.json` and no license notice beside it.
  Owner: repo-hygiene.
- **A typed array literal with a named-constant length does not parse** (`N: u32 = 3`,
  `[N]Bool{ true, false, false }`), which is what blocks parametric protocol sizes today.
  Owner: syntax-frontend.

## Appendix: scratch files

Under `$WORK` (the absolute path in §1): `p1/tpc{3..8}.oak`, `p2/peterson*.oak`,
`p2/sem_{payload,named,named_weak}.oak`, `p3/racy_lock.oak`, `p4/{wrap,swap,pick,deadlock}.oak`,
`p5`, `p6` (test packages), `p7/sem_scalar.oak`, `p8/peterson_{u8,big}.oak`, `p9/e*.oak`
(expressiveness probes), `p10/mpsc{,_mutant}.oak`, `p11/remap_*.oak`,
`p12/{single,shared_states,shared_true,two_adts,two_protocols}.oak`, `p13/explore{6,7,8}.oak`,
`baseline/main.go`, `gen/{gen2pc,genremap,genexplorer,collide}.py`, `os-tla/` (the downstream
modules, fetched read-only).
