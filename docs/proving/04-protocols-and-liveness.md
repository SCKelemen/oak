# 04. Protocols, Invariants, and Liveness

A `protocol` declaration defines a state machine once — control states, data
record, initial state, guarded transitions with effects, fairness assumptions,
and liveness goals — and projects every view from that single declaration:

- **Dynamic executable scaffolding**: `NameState`, `NameStep`, `NameData`,
  `name_initial()`, `name_initial_data()`, `name_legal(...)`, `name_next(...)`.
- **Runtime conformance monitor**: `NameMonitor`, `name_monitor()`,
  `name_observe(...)`, `name_conforms(...)` (counting illegal steps with a
  saturating `u32` counter while keeping the last legal state).
- **Static typestate handles** (for protocols without a `resource` clause):
  phantom-indexed `Name[S]`, sealed constructor `name_handle()`, and
  state-advancing transition functions that make illegal transitions compile-time
  type errors.
- **Proof obligations in `oak prove`**: inductive invariants, reachable-state
  BFS exploration, guard-exclusivity checks, and fair-trap liveness checking.
- **TLA+ export**: `oak protocol --tla` and `--conform`.

## Writing a protocol with inductive invariants and liveness

The `invariant` keyword, not parameter names, selects protocol-invariant
semantics. Its parameter types identify the protocol as `(s: NameState,
d: NameData)` — or `(s: NameState)` for a data-less protocol. A plain `theorem`
is always a universal claim. Before type-checking, `prove.Obligations` generates
two helper obligations for each explicit invariant:

- `<inv>__base: theorem ()` — the invariant holds at `name_initial()` and
  `name_initial_data()`.
- `<inv>__step: theorem (s: NameState, d: NameData, step: NameStep)` — whenever
  `inv(s, d)` and `name_legal(s, d, step)` hold, `inv` holds after `name_next`.

When both obligations are `decided`, the invariant holds for **every** reachable
state at arbitrary execution depth — even when the data record holds `u32`
fields, because `<inv>__step` discharges at the bit level!

```oak prove
Quantum: protocol = {
  data { budget: u32 }
  init { budget: u32(2) }
  initial Running
  tick: Running -> Running when data.budget > u32(1) then { data.budget = data.budget - u32(1) }
  tick: Running -> Yielded when data.budget <= u32(1) then { data.budget = u32(2) }
  resume: Yielded -> Running
  fair tick
  fair resume
  eventually Yielded
  eventually Running -> Yielded
}

// Inductive invariant over a u32 record: base and step both decide!
budget_bounded: invariant (s: QuantumState, d: QuantumData) {
  d.budget >= u32(1) && d.budget <= u32(2)
}
```

In this single block, `oak prove` discharges five items automatically:
`budget_bounded`, `budget_bounded__base`, `budget_bounded__step`, the
guard-exclusivity advisory `Quantum: guards of tick from Running`, and the two
liveness properties `quantum_live1` (`eventually Yielded`) and `quantum_live2`
(`eventually Running -> Yielded`).

## Inductive failure vs. reachable-state BFS exploration

Many true safety invariants are **not inductive** on their own: an arbitrary
state satisfying the invariant might step to a violating state, even though no
run starting from `initial` can ever reach that predecessor.

When `<inv>__step` is `refuted`, `oak prove` does **not** immediately refute the
invariant. Instead:

1. The parent row stays `open` inductively ("invariant is not inductive, and the
   step's failing state may be unreachable").
2. `oak prove` runs finite **reachable-state BFS exploration** from `initial`
   (bounded by `--cases`, default 65,536 states) over the executable projection.
3. If every reachable state satisfies the invariant and the graph closes within
   the bound, the parent invariant becomes **`decided`** on all reachable states,
   and its superseded `__base`/`__step` rows are folded into the parent detail
   so `oak prove` exits `0`.
4. If exploration reaches a violating state, the parent becomes **`refuted`**
   with a concrete, replayable trace of action ranks from `initial` (and its
   superseded obligation rows are folded away). If the graph exceeds `--cases`
   without closing, `<inv>` stays `open` and `<inv>__step` stays visible as
   `refuted`.

Compare a non-inductive true invariant (decided by BFS) with a genuinely broken
invariant (refuted at a reachable state with an action-rank trace):

```oak prove expect=cycle_bounded:decided,Cycle: guards of advance from Run:decided
// Reachable states are n = 0 and n = 2; n = 1 -> 3 breaks induction but is unreachable
Cycle: protocol = {
  data { n: u8 }
  init { n: u8(0) }
  initial Run
  advance: Run -> Run when data.n == u8(0) then { data.n = u8(2) }
  advance: Run -> Run when data.n == u8(2) then { data.n = u8(0) }
  advance: Run -> Run when data.n == u8(1) then { data.n = u8(3) }
}

cycle_bounded: invariant (s: CycleState, d: CycleData) { d.n <= u8(2) }
```

```oak prove expect=bad_cap:refuted
// The `invariant` keyword, not parameter names, selects invariant semantics
// (a claim about reachable states).
// Reaches count = 3 from initial count = 0 in three steps -> refuted with trace!
Counter: protocol = {
  data { count: u8 }
  init { count: u8(0) }
  initial Active
  inc: Active -> Active when data.count < u8(4) then { data.count = data.count + u8(1) }
}

bad_cap: invariant (s: CounterState, d: CounterData) { d.count <= u8(2) }
```

When you want an **inductive** proof of a non-inductive invariant over wider
data (so it holds without enumerating reachable states), `oak prove` also offers
Houdini-style inductive strengthening (`--solver go --synthesize NAME file.oak`,
optionally with `--candidates predicates.json`) and replayable JSON safety
evidence (`--certify NAME` and `--replay evidence.json`).

## Guard-exclusivity advisory checks

When two or more guarded transition lines share the same step name and source
state:

- **Oak's executable projection** takes the **first** matching line in
  declaration order.
- **Model checkers like TLA+ / TLC** explore **every** line whose guard holds.

For every multi-line `(step, From)` group, `oak prove` automatically states
pairwise guard-disjointness theorems and folds them into one **advisory** row
named `<Protocol>: guards of <step> from <State>`. When the guards are pairwise
exclusive, the two readings coincide (`decided`). When two guards can both fire
on some input, the row is `refuted` with the overlapping witness — informing you
that first-match and every-line semantics diverge there without failing the exit
status of `oak prove`.

## Liveness (`eventually`) and fairness (`fair`, `strongly fair`)

A protocol can declare temporal progress properties and fairness assumptions:

- `eventually Target` — every fair run starting from `initial` eventually
  reaches `Target` (a state name or a `Bool` predicate over `data`).
- `eventually From -> Target` — whenever a fair run reaches `From`, it
  eventually reaches `Target` (TLA+'s leads-to `~>`).
- `fair step` (weak fairness) — if `step` stays continuously enabled, it must
  eventually be taken.
- `strongly fair step` (strong fairness) — if `step` is infinitely often
  enabled, it must eventually be taken.

`oak prove` checks every `eventually` entry directly on the finite reachable
graph (bounded by `--cases`) via a fair-trap strongly connected component search
(Emerson–Lei refinement). Stuttering is always permitted, and a transition that
changes neither state nor data does not count as enabled for fairness — matching
TLA+ semantics. Generated liveness rows are named `<prefix>_live1`,
`<prefix>_live2`, etc.

Watch how strong fairness closes an intermittently enabled transition, while
omitting fairness produces a fair-trap refutation — and how overlapping guards
produce an advisory refutation:

```oak prove expect=Door: guards of open from Closed:refuted,door_live1:refuted,toggle_live1:decided
// Overlapping guards (count == 0 and count < 2 both fire at count = 0)
// and no fairness declared -> stuttering/staying Closed refutes `eventually Open`
Door: protocol = {
  data { count: u8 }
  init { count: u8(0) }
  initial Closed
  open: Closed -> Open when data.count == u8(0) then { data.count = u8(1) }
  open: Closed -> Open when data.count < u8(2) then { data.count = u8(2) }
  close: Open -> Closed
  eventually Open
}

// `go` is only enabled in A (intermittently as flip/flop alternate):
// strong fairness ensures Done is eventually reached
Toggle: protocol = {
  initial A
  flip: A -> B
  flop: B -> A
  go: A -> Done
  fair flip
  fair flop
  strongly fair go
  eventually Done
}
```

## Executing the same protocol and monitor in application code

The exact same `protocol` declaration compiles directly into runtime functions
and a conformance monitor:

```oak
Lock: protocol = {
  data { enters: u32 }
  init { enters: u32(0) }
  initial Free
  acquire: Free -> Held then { data.enters = data.enters + u32(1) }
  release: Held -> Free
}

main: (): i32 {
  mon: [1]LockMonitor = [1]LockMonitor{ lock_monitor() }
  buf: [1]LockData = [1]LockData{ lock_initial_data() }
  ok1: Bool = lock_observe(span(&mon), span(&buf), LockStep.Acquire)
  ok2: Bool = lock_observe(span(&mon), span(&buf), LockStep.Release)
  (ok1 && ok2 && lock_conforms(span(&mon)) && buf[0].enters == u32(1)) ? i32(0) | i32(1)
}
```

## Exporting and checking TLA+ (`oak protocol --tla`)

When you want to model-check a protocol in TLC alongside `oak prove` — or extend
it with external environment assumptions — export the TLA+ module and
configuration directly from the same `.oak` file:

```sh
oak protocol --tla Quantum -o Quantum.tla --cfg Quantum.cfg quantum.oak
```

- Invariant theorems in the guard and bounded-loop subset are exported
  automatically as `Invariant_<name>` definitions and added as `INVARIANT` lines
  in `Quantum.cfg`.
- The last argument names a program as it does for `oak prove`: a source file
  (the root package of that one file, with the packages it imports) or a
  package directory (with its `*_test.oak` files). The module states every
  invariant that program holds over the protocol, wherever the theorem stands,
  so give the directory when a theorem is in another file of the package. A
  protocol of a nested module or of an imported package is named through it
  (`--tla m.Gate`).
- Refined `u8`/`u16` payloads export as defined sets rather than unconstrained
  constants so the TLC domain cannot drift from Oak.
- If a hand-written TLA+ module exists beside your Oak protocol, check agreement
  with:

```sh
oak protocol --conform Quantum --against HandWritten.tla quantum.oak
oak protocol --conform Quantum --against HandWritten.tla --tlc --map state=st quantum.oak
```
