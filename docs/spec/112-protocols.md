# Protocols: one declaration for the machine, every view derived

Status: implemented subset (this document is normative for it). The protocol
axis of the constitution — *how state may legally evolve* — gets a source
form whose single declaration drives the executable scaffolding, the typed
test commands of `110-testing.md`, and the model-checker module, over a
control graph with a declared data record, guards and effects. Typestate
APIs over resources are bound through the same declaration (§5).

## 1. Declaration

```oak
Quantum: protocol = {
  data { budget: u32, pending: Bool }
  init { budget: u32(2), pending: false }
  initial Running
  tick: Running -> Running when data.budget > u32(1) then { data.budget = data.budget - u32(1) }
  tick: Running -> Yielded when data.budget <= u32(1) then { data.budget = u32(2) }
  resume: Yielded -> Running
  park: Running -> Parked when !data.pending
  signal(on: Bool): Parked -> Parked then { data.pending = on }
  signal(on: Bool): Running -> Running then { data.pending = on }
  wake: Parked -> Running when data.pending then { data.pending = false }
}
```

A finite control graph alone:

```oak
VirtualIrq: protocol = {
  initial Idle
  inject: Idle -> Pending
  acknowledge: Pending -> Active
  eoi: Active -> Idle
  program(compare: u16): Idle -> Idle
  program(compare: u16): Pending -> Pending
}
```

`protocol` is contextual, like `tag`: only `Name: protocol = {` reads as a
declaration, and `protocol` stays a legal identifier elsewhere. The body is a
sequence of entries separated by newlines or commas:

- `initial S` — exactly once. The initial control state.
- `data { field: T, ... }` and `init { field: value, ... }` — together or not
  at all: the machine's data record (an ordinary record type body; fields
  may be fixed arrays `[N]T`, declared records, and arrays of declared
  records whose fields may themselves be fixed arrays — a per-replica log
  is `replicas: [2]Replica` with `Replica: type = struct { log: [3]u8,
  len: u8 }`) and its initial value (a record literal setting every field;
  arrays as typed array literals, records as record literals).
- `resource T` — zero or more nominal types the protocol governs (§5).
- `name(param: T)?: From -> To (when guard)? (then { effects })? (via callable)?`
  — one transition line. The guard is a Bool expression over data paths
  of any depth — `data.field`, `data.field[i]`, `data.field[i].sub`,
  `data.leader.log[j]`, `data.replicas[i].log[data.replicas[i].len]` —
  the payload, and the **quantifier forms** below; the effects are
  statements storing through the same paths, `data.path = e`, and the
  payload. Both use ordinary Oak and are checked by every gate once
  projected; the model-checker module reads a path as the same path over
  the variable and folds the stores below one field into one `EXCEPT` on
  it (`replicas' = [replicas EXCEPT ![who].log[replicas[who].len] = ...,
  ![who].len = ...]`). A property over the logs — every replica's log is a
  prefix of the leader's — is a theorem over the projection with loops
  over the indices, which `oak prove` decides on the reachable states
  (`125-verification.md` §2a; `prove/replica_logs_test.go`).
- Quantifier forms over a fixed array field: `count(data.f)` (`u32`, the
  number of true slots of an `[N]Bool` field), `all(data.f)`,
  `any(data.f)`, `none(data.f)`, and over an array of records
  `count(data.peers, acked)`, `all(data.peers, acked)`,
  `any(data.peers, acked)`, `none(data.peers, acked)`, where the second
  argument names a `Bool` field of the element record. Each distinct use
  projects one bounded helper (`name_count_acks: (data: NameData): u32`,
  a `while` over the array) that the guard calls, so the Oak gate sees a
  plain fold; the model-checker module writes `Cardinality({k \in 0..N-1 :
  f[k]})` (adding `FiniteSets`) and the bounded `\A`/`\E`. A quorum guard
  is therefore declared once — `commit: Normal -> Normal when
  count(data.acks) >= u32(2)` — and both gates read it. `Oak.ProtocolQuorum`
  fixes the shared meaning over a Bool vector: `count ≤ N`; `all`, `any`,
  `none` are exactly `count = N`, `count > 0`, `count = 0`; acknowledging
  a slot never lowers the count (`quorum_stable`). Shape errors
  (`OAK-M0301`): a form over a field `data` does not declare, over a
  non-array field, a one-argument form over non-`Bool` elements, a
  two-argument form whose element is not a declared record or whose named
  field is not `Bool`. The **predicate form** binds each element:
  `count(data.peers, p, p.acked && u32(p.view) == data.view)`,
  `all(data.peers, p, ...)`, `any`, `none` — the second argument names the
  element, the third is a `Bool` predicate over it and `data` (width
  conversions and operators, no payload, no nested form), so a quorum over
  an indexed path is declared once rather than unrolled by hand. Its helper
  binds `p: Peer = data.peers[i]` and folds the predicate; the module
  writes `Cardinality({k \\in 0..N-1 : pred[p := peers[k]]})` and the
  bounded quantifiers over the same substitution. A binder that is `data`,
  `state`, `step` or a data field, a predicate that reads anything else,
  or one that nests a form is `OAK-M0301`. A **record payload** carries several fields per
  step: `write(cmd: Cmd)` with `Cmd: type = struct { slot: u8, value: u8 }`
  a declared record whose fields are command scalars, read as `cmd.slot`
  in guards and effects; the model-checker module quantifies it over the
  record set `Cmd == [slot: CmdSlot, value: CmdValue]`, one constant per
  field for the configuration to assign (`CmdSlot = {0, 1, 2, 3, 4}`, one past the largest literal, §4), and
  reads the fields as `cmd.slot`; the typed-command derive generates and encodes it
  field by field, and `oak prove` enumerates it with the step when its
  fields are 8- or 16-bit. A field outside the command scalars is a shape
  error naming it. An index into an `[N]T` path is **bounded by its
  line**: for every non-constant index `i` the line's guard or effects
  use, `i < u32(N)` is conjoined to the line's guard, inner indexes
  before the paths that use them: the bound of an index of the guard in
  front of the guard, and the bound of an index of the effect behind
  it. Every reading takes its guard from there — `name_legal` and
  `name_next`, the static projection
  (§2b), the exclusivity theorems, the model-checker module (§4), the
  monitor (§2c) — so a step whose index is out of range is illegal
  everywhere, never a trap in one reading and an evaluation error in
  another. A guard may still spell the bound (`u32(who) < u32(2) &&
  data.parked[u32(who)]`); it is then stated twice. A constant index out
  of range is a shape error.

  A bound says what the line will index, and the guard is evaluated
  before the effect, so the bound of an index is written for where the
  index is read:

  - **An index of the effect is evaluated under the guard, and so is
    its bound.** The bounds of the effect's indexes stand behind the
    guard, in the order of the statements, so a guard that keeps a
    statement from trapping keeps its bound from it: with `when data.d
    != 0 then { data.cells[n / data.d] = v }`, `name_legal` says no at
    `d == 0` and divides nothing. Where nothing traps the conjunction
    is the same either way. A bound that an index of the guard already
    states, in front, is not stated again.
  - An index of the guard that reads a name an arm of the guard binds,
    `pick(to) ? | .Got(k) => data.cells[k] == 0 | .Gone => false`, has
    its bound at the head of that arm, where `k` is the arm's. An arm
    whose body is no Bool by its form (a call, a nested match) cannot
    take the bound: `OAK-M0301`, write the comparison inside the arm.
  - An index of the guard that reads a name a quantifier of the guard
    binds, a binder of `forall` or `exists` or the binder of a
    quantifier form's predicate, is refused (`OAK-M0301`):
    `forall (i: u8) { u32(i) >= 4 || data.cells[u32(i)] == 0 }`. The
    binder may be spelled as an outer name is, so in front of the guard
    the index would read another binding; where the bound of such an
    index should stand is not decided (requests note, D102). An index
    in a quantifier's body that reads no binder has its bound in front,
    and so has an index that binds a name itself, as one that is a match
    or a quantifier does.
  - **An effect is read in order.** The projection runs the statements
    of an effect one after the other, and a statement reads what the
    earlier ones stored; a bound reads the same. After `data.pos =
    data.pos + 1`, the bound of `data.cells[data.pos]` is `data.pos + 1 <
    u32(N)` over the record before the step. A read of an element after
    a store of one is the stored value where the two indexes are equal
    and the element otherwise; a field stored twice is read as its last
    value; a local of the effect is its value. The value is written
    with the type its place gave it, as the construction of that type
    (`u32(1)` for a literal stored in a `u32` field). A constant that
    the reading makes of an index is held to the range as a written one
    is.
  - **A statement is read where it stands and as the effect runs it**:
    at the top of the effect, in a branch, or in a block that a value
    holds. A bound is an expression over the payload and the record
    before the effect, and what a statement leaves is said or not said
    by its kind:
    - *A store*, `p = v` or `p[i] = v`. The indexes of `p` are read from
      left to right, then `v` (`10-syntax.md` §3d). At the top of the
      effect and with a value a bound can say, the path is that value
      from there on. In a branch, in a loop or in a block of a value, or
      with another value, the path is not said from there on, until a
      store at the top says it again. A store of a whole leaves its
      parts unsaid, and a store of a part leaves the whole unsaid.
    - *A local.* It is its value until its block ends; with no value, or
      with one no bound can say, it is not said.
    - *An assignment.* A local assigned in the block that declares it is
      its new value. A local assigned in a branch or a loop, a name that
      is no local of the effect (the guard reads a global before the
      effect assigns it) and the record assigned whole are not said from
      there on.
    - *A conditional and a match.* The arms are alternatives: what one
      stores or assigns is not stored or assigned for another, and after
      them what any of them stored or assigned is not said. The names
      the pattern of an arm binds are the arm's.
    - *A loop*, and the body of `forall` and `exists`. The body runs
      again, so what it stores and assigns (and what a loop's condition
      does) is not said in the body, in the condition and after it.
      Nothing else is unsaid by a loop. A `break` stores nothing.
    - *A function the effect declares*, as a statement or written in an
      expression. Its name and its parameters are no names of the guard.
      Its body runs when the function is called, after any statement
      that follows the declaration: in it a path that some statement of
      the effect stores, and a local that some statement assigns, are
      not said, and any other is what it was before the effect. What the
      body stores into or assigns outside itself is not said from the
      declaration on, and no later store says it again. A function that
      no expression of the effect names is not called. (The compiled
      lanes refuse a function that captures the record or a local,
      `OAK-T0401`; the checker does not, and `oak prove` runs one.)
    - *A declaration*: a type, an interface, an import, a tag schema, a
      set of literals. It stores nothing, and its name is no name of the
      guard. A module, a protocol and a concurrent test in a body are
      the checker's to refuse.
    - *A reference* `&place` that can be stored through, as
      `span(&place)` is. What is done through it is not followed: from
      it on the place, the whole record or the name, is not said.
    - *A view* of a place, the builtin's `view(&place)`. Nothing is
      stored through a view (`50-borrowing.md` §7), so it is a read of
      the place, and the place stays said after it. A view is its place
      where it is read, and no value: a name that is given a value
      which takes one is not said, unless the name's type is a number
      or a Bool. The call is the builtin's by its binding
      (`83-modules.md` §3.4): where the effect declares a `view` that a
      call reaches, the reference is one that can be stored through.
    - *A quantifier form*, `count`, `all`, `any` or `none` over a field.
      It is evaluated over the record whole, so it is said where no
      statement before it stored the field or what its predicate reads.
      Its binder is its own.
    - *Any other kind* of statement or expression is one the projection
      does not read: nothing is said after it, an index in it is
      refused, and the refusal names the kind.

    A text that is written again, an index (in its bound) and the value
    a statement gives a place (where a later statement reads it), may
    bind names of its own: an arm of a match in it, a binder of a
    quantifier, a parameter of a function, a local of a block. They stay
    as written there. Such a text is not said where it holds a statement
    that stores into the record or assigns a name that is not its own,
    or takes a reference that can be stored through (`span(&place)`) to
    the record or to such a name: the guard is evaluated by `name_legal`
    on a copy of the record and by `name_next` on the record the effect
    runs on, so a bound that held the statement would make the store
    before the effect makes it again, and one that took the reference
    would hand it to a call there, before the effect's own call. A
    reference to a local the text declares itself stays as written, and
    a view of a place is read in both. The same holds for an index of
    the guard, whose bound stands in front of it: one whose text holds
    such a statement or takes such a reference is refused.

    An index of a line is so written twice, in its bound and where it
    stands, and a call in it is made each time. What a function of the
    program stores when it is called the projection does not follow: an
    index that calls a function which assigns a global is bounded by one
    call and indexes by another (requests note, D102).
  - What no bound can say is refused at the clause (`OAK-M0301`), with
    what left it unsaid and what to write instead: the index over the
    payload and data, or a line of its own for the case with the case's
    condition as its guard. An index is refused where it reads a name or
    a path that the list above leaves unsaid, and where it reads a value
    whose type is given by the place it was stored at and that has no
    construction to say it, unless the index is that constant (a variant
    in a field of a declared type; a literal in a field of `int`,
    `uint`, `ptr` or `uptr`, whose constructions the compiled lanes do
    not lower, `90-backend.md` §5b; a literal in a local declared with
    no type). An index that reads the payload and the record before the
    effect alone has its bound wherever it stands in the effect, in a
    branch or a loop as at the top.

  The projection reads an effect in order because the program does:
  `name_next` runs the statements as written, the exploration and the
  scalar induction of `oak prove` follow it, and two protocols of the
  prover's tests hold theorems that are true in order and false at once.
  Whether the statements of an effect mean in order or at once is not
  decided by that (requests note, D102).

- `fair step` and `strongly fair step` — a fairness assumption on one step
  name: every line of the step, its payload quantified. The model-checker
  module conjoins `WF_vars(Step)` or `SF_vars(Step)` to `Spec` (§4); the
  projection into Oak reads neither, since fairness is a claim about the
  environment, not about the program.
- `eventually target` and `eventually from -> target` — a liveness
  property, where each side is a state name or a `Bool` expression over
  `data` in the guard subset: `eventually Yielded`, `eventually Running ->
  Yielded`, `eventually Running -> data.budget == u32(1)`. The module
  states them as `<>` and `~>` (leads to) under the property `Liveness`,
  which TLC checks against the declared fairness, and `oak prove` decides
  them itself for a finite machine (`125-verification.md` §2b), over the
  reachable states of the projection. Each side is also projected as a
  Bool predicate over the state and data (`name_live1_from`,
  `name_live1_to`, ...). A state no path from `initial` reaches, an
  unknown step, or data in a protocol that declares none is a shape error
  (`OAK-M0301`).

States are the names `initial` and the transition lines mention, in order of
first appearance with the initial state first; they are spelled like variants
(initial capital), because they become variants. Transition names are spelled
like functions; several lines may share a name (one step from several
states), and all lines of one name carry the same payload or none. A payload is one fixed-width scalar or `Bool`, a refinement of `u8` or
`u16` (`Replica: type = u8 where value < u8(2)`, `20-types.md` §12), or a
declared record of those — the shapes typed test commands carry — named so
the model-checker module can quantify over it. A refinement is the way to
say a payload's domain once: the Oak projection carries the refined type
(a step with an inadmissible value cannot be constructed), the
model-checker module defines the domain as the set the predicate carves
from the base (§4), `oak prove` enumerates exactly the admitted values
(two replicas, not 256 — the difference between a replication model whose
reachable graph is decided in a second and one that is refused as too
wide), and the typed-command derive generates, packs and decodes the field
through the predicate (`110-testing.md`, "Typed commands"). A `u32` base
is refused: the generator scans the base range for an admitted value.

**A type written in a declaration is read once.** The type of a payload,
of a field of a record payload and of a field of the data is a position a
type is written in, and a builtin type's name written there is the
builtin type, whatever the program declares under the name (`20-types.md`
§11.0c). Every form the declaration is read in holds to that: the
projection, which the checker types; the shapes this section admits; the
typed-command derive; and the model-checker module with its configuration
(§4). Beside `u8: type = i8 where value > 5` a step `set(to: u8)` takes
every `u8`, in the built machine and in the module alike: the refinement
is the type of a payload only where the payload is written with a name
that is the refinement's alone. A payload annotated `u64` is refused
(`OAK-M0301`) with and without a refinement or a record declared under
that name. Several lines may
share both name and source state when every such line carries a guard: in
Oak the first line whose guard holds is taken, in declaration order; the
model checker explores every line whose guard holds. `oak prove` decides
whether the two readings coincide: for every such group it states one
theorem per pair of lines — the guards never hold together, over the data
record and the payload — and reports one advisory row per group,
`Name: guards of t from S`, decided when the guards are pairwise exclusive
and refuted with the data and payload at which two lines can both fire.
The row informs and never fails the run: overlapping guards are a
legitimate declaration whose model-checker reading is the wider one.

Shape errors (`OAK-M0301`): no `initial`, no transitions, a lowercase state,
a payload that is not a scalar or a record of scalars, a payload that changes between lines of one
step, a `(name, from)` pair declared twice without guards, `data` without
`init` or `init` without `data`, an `init` that misses or invents a field, a
guard or effect that names `data` when none is declared, a data field named `state`, `step` or `data` (the projection's own names), a payload
named `state`, `step`, `data`, `handle` or `m` or starting with `oak_`
(the projections' parameters and locals, §2), a `via` without a
`resource`, a `when` guard on a `via` line (§5), an initial state no
transition leaves, a state no path of transitions reaches from the
initial state, a constant index out of range, a projection whose name the
program already declares, and two projections that spell one name — a
state `State`, a step `monitor`, a protocol `FooBar` beside a state `Bar`
of protocol `Foo` — found over every protocol of the program before any
is appended, so the checker never reports a redeclaration of code the
program did not write.

## 2. Projection into Oak

The declaration is replaced, before type checking, by ordinary declarations
built as typed syntax (compiler/synth.go, the derive mechanism) and checked
by every gate. For `Name` with `name` its snake_case:

| Projection | Shape |
| --- | --- |
| `NameState` | `type = S0 \| S1 \| ...` in state order |
| `NameStep` | `type = T0 \| T1(payload) \| ...`, one variant per step name (initial capital), payload as declared |
| `name_initial` | `(): NameState`, the initial state |
| `name_legal` | `(state: NameState, step: NameStep): Bool`, true exactly on declared `(from, step)` pairs |
| `name_next` | `(state: NameState, step: NameStep): NameState`; asserts legality (a located trap), then the declared target |

With `data`, the record joins the signatures:

| Projection | Shape |
| --- | --- |
| `NameData` | the declared record type |
| `name_initial_data` | `(): NameData`, the `init` value |
| `name_legal` | `(state: NameState, data: NameData, step: NameStep): Bool`: some line of the step leaves `state` and its guard holds on `data` |
| `name_next` | `(state: NameState, data: [*]NameData, step: NameStep): NameState`: asserts legality on `data[0]`, copies the record out, applies the first matching line's effects to the copy, writes it back through the span, returns its target |

`pub` on the declaration exports every projection. The projections are
members of the declaring package (`83-modules.md` §6.1): private to it
without `pub`; named by an importer through the import's alias
(`m.name_legal`, `m.NameState`) or bound by a selective or an open import;
and two packages may each declare a protocol of one name. In a package that
is not the root they stand in the program under the package's internal names
(§7 there). One function says where a projection stands in the elaborated
program, `compiler.ProtocolProjection`: a tool asks it and does not make the
name from the protocol's. For the tools that still do, each function that a
package's protocol projects has a second name the program cannot write,
`__oak_protocol__<path>__<name>`, that calls it, and the declaration of a
package's protocol carries the package's name for it. `oak protocol --tla
m.Name` projects a protocol of the package the program's root binds `m`
to, a module nested in it or a package it imports, with its invariants
(§4). The
projections are the
executable state-machine scaffolding: a scenario keeps a `NameState` (and a
one-element `NameData` array it spans), asks `name_legal` before acting, and
moves with `name_next`; an illegal step is a bug in the caller and traps like
any failed assertion.

The projections' parameters are `state`, `step` and `data` (`handle` in
§2b, `m` in §2c); their locals carry the `oak_` prefix (`oak_done`,
`oak_result`, `oak_record`, `oak_from_i_k`, `oak_d`), which no payload may
take (§1), so a guard that names its payload always reads the argument and
never a generated binder. Every projected name of every protocol in the
program is collected before any is appended (§1).

The projections call builtins of their own: `u32(n)` for a typed constant
and an index, `assert` for the legality of a step in `name_next`, `len`
in `name_run`, and `u8(0)` for the handle of a static projection without
data (§2b). Each is the builtin's call whatever the program declares under
the name (`83-modules.md` §3.4): a protocol beside
`u32: type = u8 where value > 5` or beside a refinement under `assert` is
the protocol it is without them. A guard, an effect and an initial value
are the program's text, carried into the projections as written, and a
call in them means what it means where the program wrote it.

### 2c. The conformance monitor

The declaration also projects its machine as something an implementation
runs beside itself — TigerBeetle's state checker, derived rather than
written (`docs/notes/tigerbeetle-2026-09.md` finding 7):

| Projection | Shape |
| --- | --- |
| `NameMonitor` | `struct { state: NameState, violations: u32 }` |
| `name_monitor` | `(): NameMonitor`, the initial state and no violations |
| `name_observe` | `(m: [*]NameMonitor, [data: [*]NameData,] step: NameStep): Bool`: when `name_legal` admits the step from the monitor's state (and data), moves with `name_next` and returns true; otherwise counts a violation (the count saturates at the `u32` maximum rather than wrapping to zero), leaves the state where the last legal step put it, and returns false |
| `name_conforms` | `(m: [*]NameMonitor): Bool`, no violation observed |

An implementation or a scenario feeds the monitor every transition it
takes — the same `NameStep` values the typed-command derive generates and
the scenario replays — and asserts `name_conforms` at the end, or
`test_check(name_observe(...), id)` at each step. A violation is a
correctness failure by construction: the declaration did not admit what
the implementation did. Because the monitor keeps the last legal state,
one violation does not hide the ones after it, and because the count
saturates, no run is long enough to wrap back to conforming. A step the guard refuses
(`write` with a slot out of range) is a violation like a step from the
wrong state (`write` after `seal`); both are what `name_legal` says
(`compiler/e2e_protocol_monitor_test.go`). Cross-replica convergence — the
same monitor's state agreeing across replicas — is the scenario's
comparison of monitors, not a projection.

### 2a. Lowering: the declaration dictates the code

A machine without a `data` record is lowered by the C backend from a
**transition table the compiler computes from the declaration**
(`90-backend.md` §14); the Oak projections above remain its meaning for
the interpreter and the Lean extraction, and the backend's code is proved
to compute the same function (`Oak.Protocol`). The symbols of the table
are the step tags — a payload no guard reads leaves its step one symbol —
or, for a machine with exactly one step whose `u8` payload guards read, the
256 payload values: every guard is evaluated at compile time for every
value, so a byte-driven machine (a UTF-8 validator, a tokenizer) becomes a
table indexed by the input byte. A guard outside the evaluator's vocabulary
(the payload, literals, width conversions, `+ - * / %`, comparisons,
`&& || !`) leaves the branch-tree projection in place.

**Mixed symbols.** A machine whose steps mix payload-less steps with
steps whose guards read a `u8` or `u16` payload lowers too. Each step
owns a range of symbols: one for a step whose payload no guard reads,
and one per *class* of payload values for a step whose guards read it,
where two values are in the same class exactly when every guard of the
step decides them alike — computed by evaluating the step's guards over
the whole payload domain at compile time (256 or 65,536 values) — so the
first line that fires from any state is the same for both
(`Oak.Protocol.Classes.lowering_correct`), and one representative per
class fills the table row. The symbol at run time is the step's base
plus the class of its payload, read from one flat class table; a step
with more than 255 classes, a payload wider than `u16`, a signed payload,
or an unevaluable guard keeps the branch tree. A machine with exactly
one byte-driven step keeps the direct 256-symbol form above, which needs
no class lookup. Measured on a four-step machine with nine symbols
(`benchmarks/state-machines/` workload E), the lowered step runs at a
quarter of the branch tree's time.

Two forms, chosen by the machine's size and never by the program's use:

| Form | When | `next` | `legal` |
| --- | --- | --- | --- |
| shift DFA | states plus the sink at most ten | `(rows[symbol] >> state) & 63`: one load, one shift, one mask | the same, compared with the sink |
| dense table | otherwise, up to 254 states and 64 KiB | `table[state][symbol]`: one load | one load, one compare |

Under the shift form the state type's tags are the field offsets `6 * i`
(`ADTType.TagValues`), a representation choice matching compares by name
and nothing else observes. The sentinel is the sink, one past the last
state; `next` traps on it exactly where the branch tree asserted.

The branch-tree realization stays beside the lowered one as
`name_legal_tree` and `name_next_tree` (the same projected bodies, never
lowered), so a program holds both realizations of the declaration and
`spec/oak/protocols.oak` states that they agree on every state and byte —
decided in the interpreter and witnessed in the compiled program, where
`name_next` is the table (`125-verification.md` §6).

A byte-driven machine also projects **`name_run`**:

```oak
utf8_run: (state: Utf8State, bytes: []u8): Utf8State
```

which steps the whole view with the sink absorbing and checks once at the
end: it ends in the declared final state when every step was legal and
traps when any was not — `Oak.Protocol.runSink_correct` — so the loop body
carries no branch. Measured on the UTF-8 validator below, the emitted code
runs at the speed of the hand-written shift DFA it is modeled on
(`benchmarks/state-machines/`).

Payload guards without a data record are honored: `legal` is the
disjunction of the step's lines whose source state and guard hold, and
`next` takes the first such line, in declaration order — the same
first-match rule as the data-carrying projection. (Until 2026-09-12 the
projection dropped these guards; the byte-driven shape below did not work.)

```oak
Utf8: protocol = {
  initial Accept
  byte(b: u8): Accept -> Accept when b < u8(128)
  byte(b: u8): Accept -> Two when b >= u8(194) && b <= u8(223)
  byte(b: u8): Two -> Accept when b >= u8(128) && b <= u8(191)
  ...
}
```

### 2b. The static projection: the machine in the handle's type

Besides the dynamic projection of §2 — a `NameState` value stepped by
`name_next` behind a run-time legality trap — a protocol **without a
`resource` clause** projects the same machine statically: the state lives
in the type of a handle, a transition is a function from the handle at its
source state to the handle at its target state, and an illegal step is a
type error rather than a trap. This is the typestate discipline of §5a
applied to the protocol's own machine, and it reuses §5a's checker.

| Projection | Shape |
| --- | --- |
| `Name[S]` | `type = struct { data: NameData }` with `data`, else `struct { at_: u8 }`: the handle, one phantom parameter, one representation for every state (`20-types.md` §9) |
| `NameS0`, `NameS1`, … | one marker type per state, prefixed with the protocol's name so no declaration of the program is shadowed (`DoorClosed: type = struct { closed_: u8 }`) |
| `name_handle` | `(): Name[NameInitial]`: the generated initial-state constructor, holding `init`'s data |
| `name_t` | one per **source state** of step `t(p: P)`: the step's lines from that state, tried in declaration order as `name_next` tries them. When the group is one unguarded line `From -> To`: `(handle: Name[NameFrom], p: P): Name[NameTo]`, the line's effects applied to the data. A step with several source states projects `name_t_from_s` per state |
| `NameTOutcome`, `name_t` | when the group has a guard: `NameTOutcome: type = ToS1(Name[NameS1]) \| ToS2(…) \| Refused(Name[NameFrom])` — one variant per target state reached by a line up to and including the first unguarded one, spelled `To` plus the state so it never collides with `NameState`'s variants, and `Refused` only when no line is unguarded (`NameTFromSOutcome` per source state when there are several) — and `name_t: (handle: Name[NameFrom], p: P): NameTOutcome`: the guards are decided on the handle's data at run time, the first line that holds moves the handle into its target's variant, and `Refused` hands the same handle back |

The generated constructor is sealed by a structural resource fact:
`SealedInitialConstructor` designates `name_handle` through resolution, SemIR,
and resource-flow checking. Its unique transition must be a nontrusted fresh
initial-to-initial result of the exact generated handle type. Direct literals
outside that constructor or the tail results of checked same-resource
transitions are rejected
(`OAK-B0121`), as are zero-initialized handles, including handles nested in
value aggregates and fixed arrays. A nested closure or same-named local
callable inherits no constructor permission. Alternate fresh or trusted
result contracts cannot manufacture the sealed type. Ordinary generated
guarded transitions and protocol cycles still consume and return the handle.
The designated constructor must have one actual Oak body; absent, foreign,
and assembly-backed definitions are refused. A transition cannot use its
result-construction permission to mint an extra local handle.

This is a construction restriction, not backing-storage authority. It proves
no allocation uniqueness, ordinary RAM, fault-free mapping, observer exclusion,
or publication ordering. `Oak.SealedTypestate` separately proves that abstract
handle derivations retain their designated-constructor premise and preserve
resource/origin identity through transitions. That premise and nontrusted
transition validation are explicit inputs; the calculus is not yet a
refinement theorem for the Go checker or an arbitrary foreign ABI.
Uncontracted or foreign calls can still yield typed values with unknown
resource provenance; the designation does not turn those values into fresh
authority or serve as a general interprocedural origin certificate.

The handle parameter is spelled `handle` and the outcome variants
`To<State>` and `Refused`; a payload may not be named `handle` (§1), and
the guards of a group are the lines' effective guards, index bounds
included (§1), so a step with an index out of range is `Refused`.

The projection registers these as a resource protocol over `Name`
(`typechecker.ResourceProtocolDeclaration`, spoken in marker names):
`name_handle` returns fresh authority, every transition consumes its
handle and returns it under a new name — directly or inside its outcome
sum, whose variants the flow analysis tracks as paths. So the §5a rules
hold for the machine itself: the source-state handle is dead after the
call (`OAK-B0111` on reuse), a handle at a non-initial state can only come
from a transition into it (`OAK-B0121` on a literal elsewhere), and a step
from the wrong state is an ordinary type error. `Oak.Typestate.run_sound`
and `run_legal` are the calculus this instantiates: the machine state
always equals the static index, and `name_next`'s trap is unreachable
from code that moves only through the static transitions.

The two projections agree by construction, both built from the same
lines: a static transition applied to a handle in `From` yields the data
`name_next` yields from `From` with the same step, and a guarded transition
is `Refused` exactly when `name_legal` is false
(`compiler/e2e_protocol_static_test.go` drives a machine through both).
Model checking is unchanged — TLC and `oak prove` read the declaration and
the dynamic projection. Zero tag: a handle without `data` is one byte the
backend never reads, a handle with `data` is the data record and nothing
else; the state is not stored. A program that must switch on the state at
run time keeps the dynamic projection; the two coexist. A protocol with a
`resource` clause keeps §5a alone: its handle is the resource.

## 3. Deterministic-simulation actions

`NameStep` satisfies the typed-command shape of `110-testing.md`, so
`derive.test_generate`, `derive.test_encode` and `derive.test_decode` apply
to it unchanged. A generated history is then a sequence of protocol steps,
`name_legal` is the generator's legality predicate, and `name_next` is the
model. `examples/testing/protocol_test.oak` drives the machine above through
generated histories against a hand-written oracle of the same table.

## 4. Model-checker module

```text
oak protocol --tla Name [-o out.tla] dir|file.oak
```

renders a TLA+ module from the declaration alone, as the program its
argument names holds it ("The theorems the command reads", below): one `VARIABLE` per
data field plus `state`, `vars`, `States`, `Init` from `initial` and `init`,
one action per step name — the disjunction of its lines, each
`state = "From" /\ guard /\ state' = "To" /\ field' = value ... /\ UNCHANGED
<<rest>>`, with a parameter for the payload — `Next` as the disjunction of the actions with payloads quantified over a
declared `CONSTANT` per payload name (`on` -> `On`) — or, for a refined
payload or a refined field of a record payload, over a **defined set**
rather than a constant (a payload is refined where its type is written
with a refinement's own name, and never where the name is a builtin
type's: §1): `Op == {value \in 0..255 : (value < 2)}`, the
predicate translated like a guard with `value` as its variable, so the
configuration assigns nothing for it (`oak protocol --cfg` omits it) and
the domain cannot drift from the declaration — `TypeOK` (`0..255`, `0..65535`, `0..4294967295` and the signed ranges by field width, `BOOLEAN`; `Nat` and `Int` for 64-bit fields), a conservative executable `TLCTypeOK` that widens `u32`/`u64` to `Nat` and `i32`/`i64` to `Int` because TLC cannot represent the complete 32-bit intervals, and
`Spec`. Guards and effects translate from the subset a line may use: field,
element and element-field reads (`peers[i].acked`), the payload, literals,
width conversions, `+ - * / %`, comparisons, `&& || !`, the quantifier
forms (`Cardinality({k \in 0..N-1 : f[k]})` with `EXTENDS FiniteSets`,
`\A k \in 0..N-1 : f[k]`, `\E`, and `~f[k]` under `\A` for `none`),
`data.field = expr`, `data.field[i] = expr` and `data.field[i].sub = expr`
(element and element-field stores on one array fold into one
`[field EXCEPT ![i] = v, ![j].sub = w, ...]`), a local of the effect
that such a store reads, and the conditional `c ? a | b` (`IF c THEN a
ELSE b`). The step is what the statements leave, read in order as the
projection into Oak reads them (§1): every right-hand side and every
index is written over the record before the step, with what the
statements before it stored, so after `data.pos = data.pos + 1` the
store `data.cells[data.pos] = v` is `cells' = [cells EXCEPT ![(pos + 1)]
= v]`, and `data.a = data.a + 1; data.b = data.a` is `a' = (a + 1) /\
b' = (a + 1)`; a field stored twice takes its last value, and the
stores below a field fold in order onto what the field holds before
them. A statement that reads a path stored both as a whole and in part
stops the export; an `[N]T` field is a
function `[0..N-1 -> T]`, initialized as one arrow when every element
agrees and as a `CASE` otherwise, and an element record `R` is the record
set `[f1: D1, f2: D2]` from the program's declaration (`oak protocol --tla`
reads it in the program, whichever file or package declares it; `ProtocolTLAWithRecords` takes it);
anything else stops the export naming the line. The module is complete for what the declaration says and
checkable as is (TLC checks the modules of both examples above). Declared
fairness joins `Spec` — `Spec == Init /\ [][Next]_vars /\ WF_vars(Tick) /\
SF_vars(Resume)`, a payload step as `WF_vars(\E on \in On : Signal(on))` —
and declared liveness is the property `Liveness`, one conjunct per entry:
`<>(state = "Yielded")`, `((state = "Running") ~> (state = "Yielded"))`, a
data side through the same translation as a guard. `oak protocol --tla Name
--cfg out.cfg` also writes the TLC configuration: `SPECIFICATION Spec`,
`INVARIANT TLCTypeOK`, `PROPERTY Liveness` when the declaration states one,
and a small domain per payload constant (`{TRUE, FALSE}`; for a scalar
the integers from 0 through one past the largest literal the
declaration's guards and effects mention, at least `{0, 1, 2, 3}`, clipped
to the type's range, so every boundary a guard tests and the value beyond
it are explored) to widen as the model needs. Scenarios extend the module for
environment assumptions beyond the declared fairness in a module of their
own, so regenerating never overwrites hand-written properties. The
generated header names the source it came from. Conformance (§4a)
compares the machine and skips `Spec` and `Liveness`.

**Invariant theorems reach TLC.** A theorem whose parameters are the
projected state and data (`125-verification.md` §2a) is stated in the
module as `Invariant_<name>` and listed in the configuration as an
`INVARIANT` when its body is in the **invariant subset**: a Bool
expression over the state (`s == .Locked` is `state = "Locked"`), data
paths, literals, conversions, arithmetic and comparisons — the guard
subset — or the accumulator form of bounded loops,

```oak
agree: theorem (s: ReplState, d: ReplData) {
  ok: Bool = u32(d.replicas[u32(0)].len) <= u32(d.leader.len)
  i: u32 = 0
  while i < u32(2) {
    k: u32 = 0
    while k < u32(d.replicas[i].len) && k < u32(3) {
      ok = ok && d.replicas[i].log[k] == d.leader.log[k]
      k = k + u32(1)
    }
    i = i + u32(1)
  }
  ok
}
```

which is `Invariant_agree == (replicas[0].len <= leader.len) /\ (\A i \in
0..1 : (\A k \in 0..2 : (k < replicas[i].len) => (replicas[i].log[k] =
leader.log[k])))`: each loop over a counter from zero is a bounded
universal quantifier, a literal bound is the domain, every other bound
guards the body, and each `ok = ok && e` is a conjunct. TLC and `oak
prove` then check one statement — the prover on the reachable states of
the projection, TLC on the module — and a false theorem is refuted by
both. A theorem outside the subset (a call, an `if`, a store) is left to
the prover, and the module says so in a comment. Conformance (§4a)
compares the `Invariant_*` definitions by their canonical text.

**The theorems the command reads.** The command reads the program that
`oak prove` reads for the same argument, and checks it as the prover
does: a file is the root package of one file with the packages it imports
(`115-tooling.md` §1), and a directory is the package with its test files
(`125-verification.md` §4.2). The protocol is `Name` in the root package;
`q.Name` in the package the root binds `q` to, a module nested in it
(`83-modules.md` §3.5) or a package it imports under that name, and so on
through the packages a longer name passes; and `path.Name` in a package
of the program by its import path (`example.com/app/m.Name`), for one the
root binds no name to. Its invariants are found in one place, the
elaborated program, by the one function that says which theorems are a
protocol's (`compiler.InvariantTheorems`): a theorem over its state and
data is its invariant wherever it stands, as it is to the prover. That is
beside the protocol; in another file or a test file of its package; in the
package that encloses or imports its own, which writes the types through
the name of the module or of the import (`m.NameState`, `m.NameData`), or
with no qualifier under a selective or an open import; and in any other
package of the program. Each is stated in the module under the name its
source gives it and listed in the configuration, so a model checker given
the two is asked every invariant the prover decides for the same argument,
and refutes one exactly where the prover does.

The command read the parsed file it was given, and for `m.Name` the
declarations of the module `m` alone. A theorem that stood anywhere else
was in neither the module nor the configuration, with exit status 0 and
no word, and a check of the module passed an invariant the prover
refutes; one that stood elsewhere in the same file was refused by name
(requests note, D89 and D105).

**The reach is the program the argument names.** A file given alone is
the root package of one file: `oak protocol --tla Gate m/m.oak` reads
neither another file of the package `m` nor the package's importer, as
`oak prove m/m.oak` reads neither. The package's directory names the
package (`--tla Gate m`), and the root the program that imports it
(`--tla m.Gate .`).

Two things are said and not left out. Two packages may each state an
invariant of one name over one protocol, and a module holds one
definition of a name; the command names both and writes nothing,

```text
oak protocol: two invariants of m.Gate are named bounded (example.com/held/m.bounded and bounded): the module would state both as Invariant_bounded
```

with exit status 1 under `--tla` and 2 under `--conform` (§4a), which
compares the same theorems. How two such invariants would be told apart in
a module is not settled. And a file whose program does not check has no
elaborated program: the prover reads nothing of it, and the command writes
its module from the parsed declaration, as it always has, with the
invariants that stand beside the declaration. One line on standard error
names the program's first error and says what was not read,

```text
oak protocol: main.oak does not check (OAK-T1001 at main.oak:13:17): the invariants are those declared beside the protocol alone, and no other module, file or package was read for one
```

and the exit status is that of the module written. A protocol the
command refuses says its refusal alone. A directory that does not check
names no one file to read in the program's place, and is refused with the
program's errors. The module's header names the argument it was generated
from, a directory with `/` after it.

The language server's lens over a protocol counts the verdicts of the same
theorems, found by the same function in the program of the document's own
package: at the document's top and in a module nested in it. **The lens's
reach is that package**, as `oak prove` of the package: an invariant that
the package's importer states is no part of that program, and is said
where it is stated, at the theorem in the importer's file. A property
that has no verdict yet, after a call that proved one theorem alone, is
not counted with the decided: the lens then says how many of the
protocol's properties are decided, and not that the protocol is.

## 4a. Conformance of a hand-written module

```text
oak protocol --conform Name --against Custody.tla [--json] dir|file.oak
```

A module written before the declaration, or kept beside it for the
properties it states, must agree with the projection — and the checker,
not a reviewer, says whether it does. Both texts are read into the
projection's **normal form**: constants, variables, `States`, `Init` as a
set of conjuncts, one action per step with one disjunct per line — each a
conjunction of `state = "From"`, guard terms, `state' = "To"`, primed
assignments (`EXCEPT` forms included) and `UNCHANGED` — `Next` as a set of
disjuncts, and `TypeOK`. Spellings that differ only in whitespace,
redundant parentheses, conjunct or disjunct order, or comments are the
same line; a guard compares by its canonical text, so `who < 2` and
`(who) < 2` agree and `who < 3` does not. The report names every
difference with its kind, action and disjunct: a missing or extra action,
a missing or extra line (with the closest line on the other side, so a
changed guard, target or effect shows what it was changed from), and
`Init`, `TypeOK`, `Next`, constants, variables or states that differ.
Exit 0 means agreement; 1 a difference or an unsupported form; `--json`
prints the report as data.

What the reader does not understand it reports as **unsupported** by line
— a disjunct without the state conjuncts, a quantifier outside a guard, a
definition it cannot place — and never judges: for such modules **TLC
refinement is the check, and the tool runs it**. When the report has an
unsupported form (or on `--tlc`, for any module), the projection is written
as a module of its own, `<Name>Projection`, and a refinement module
`<Module>Refinement` extends the hand-written module, instantiates the
projection under the state mapping — `INSTANCE <Name>Projection WITH state
<- state, count <- n` (`--map state=st,...` renames, and a value may be any
TLA+ expression over the module's variables — `--map 'count=Cardinality({k
\\in 0..1 : acked[k]})'`, commas inside brackets belonging to the
expression, `<-` accepted for `=`, `--map @file` reading the pairs from a
file one per line, the refinement mapping of a hand-written MC module;
unmapped variables keep their names and must be declared by the module) — and states
`RefinementSpec == Projection!Spec`; its configuration is `SPECIFICATION
Spec`, `PROPERTY RefinementSpec`, the module's own constant values from
`--against-cfg module.cfg`, and the projection's payload domains at their
defaults unless the module declares the same constant. TLC then decides
whether **every behavior of the hand-written module is a behavior of the
projection**: "No error has been found" is agreement (exit 0); a violated
action property is a behavior the projection does not admit, reported with
TLC's counterexample (exit 1); and without a Java runtime and
`tla2tools.jar` (`OAK_JAVA`, `OAK_TLA2TOOLS_JAR`, or
`~/.cache/tla2tools/tla2tools.jar`) the four files wait in the directory
the report names (`--out-dir dir` to choose it), exit 2. A set-and-function
module — `Parked == {k \in 0..1 : parked[k]}`, `Halt == ... Parked = 0..1
...` — is thereby checked against the same projection the normal form
reads, and a module that halts one parked slot early is caught at the
`Halt` step (`compiler/protocol_refine_test.go`). Helper operators
inlined in the hand-written module compare as their expanded guard text
only when the projection spells the same text; a module that names a
quorum predicate of its own is therefore reported as a guard difference,
which is honest (the checker compares what the two texts say), and the
quantifier forms of §1 exist so that the projection can say it too.

`Oak.ProtocolConformance` (`spec/lean/Oak/ProtocolConformance.lean`)
states what the verdict means: two machines with the same line sets have
the same step relation under every interpretation of guards and effects
(`steps_of_lines`), and with the same initial states reach the same states
(`conform_reachable_equal`); the report is complete — a line on one side
only is a reported line, and an empty report means the line sets agree
(`report_complete`, `empty_report_agrees`).

## 4b. The Tamarin projection

```text
oak protocol --tamarin Name.spthy [--check [--tamarin-binary tamarin-prover]] file.oak
```

A third reading of the declaration, beside the model-checker module (§4)
and `oak prove` (`125-verification.md` §2a): the machine as a multiset
rewriting theory in Tamarin's input language, one rule per transition
line, with the invariant theorems as lemmas. It is a **state-machine
sanity export** — the same closed machine under a symbolic prover's
every-line reading — not a security reading; what a security reading
needs is listed at the end and in §7. This section specifies the
projection; it is not implemented (STATUS: S only).

**The state.** One linear fact `St(state, data…)` holds the control state
as a public constant (`'Running'`) and the data fields in declaration
order. Linear facts are consumed and re-produced, which is exactly a
state that moves; the initial rule produces `St('Initial', init…)` from
nothing and marks itself with an `Init()` action so a lemma can
require it once.

**A line.** `name(p): From -> To when g then { e }` is one rule:

```text
rule name_From_To:
    [ St('From', f1, …, fn), In(p) ]
  --[ Step_name(p), Guard(g') ]->
    [ St('To', f1', …, fn') ]
```

`In(p)` reads the payload from the public channel, as the model-checker
module lets the environment choose it (§4). The guard becomes a
restriction `Guard(x) ==> x = 'true'` over the action `Guard(g')`, where
`g'` is the guard rewritten over the fact's arguments; the effects give
the primed arguments, a field the line does not store carried through
unchanged. A line without a payload has no `In`; without a guard, no
`Guard` action. Two lines with the same name and source are two rules
(`tick_Running_Running`, `tick_Running_Yielded`): Tamarin explores every
enabled rule, so the projection is the every-line reading TLC takes, and
the §1 exclusivity rows say where that differs from the code's first-line
reading.

**Data and payload types.** `Bool` is the constants `'true'` and
`'false'`; a payload-free sum type is its variant names as constants; a
fixed-width integer is a natural of the `natural-numbers` builtin — `+`,
`%1`, and the order are available, subtraction and the fixed width are
not. Every arithmetic guard and effect over widths is therefore an
**abstraction whose direction is stated in the file's header comment**:
the naturals reading admits every trace the width reading admits and
more (a counter that would wrap keeps counting), so a lemma verified
there holds here for the width reading only when no field reaches its
width — `oak prove` decides the width reading exactly, and a row it
refutes at the width (`paid__step` at `coins: 255`) is a difference the
projection cannot see. Subtraction `a - b` under a guard `a >= b` is the
natural `a` written as `b %+ d` in the premise with `d` fresh-bound by
the guard; without such a guard the line is not projected and the file
says why. `/`, `%`, bit operations, and index bounds are not projected: a
line using them leaves a comment in its place, and the file counts them
in its header. `[N]Bool` fields and the quantifier forms over them are
unrolled to N arguments, as §4 unrolls them.

**Lemmas.** For every control state, an `exists-trace` lemma says the
state is reachable (the sanity check that the rules are not vacuous):

```text
lemma reach_Yielded: exists-trace "Ex d1 … dn #i. State('Yielded', d1, …, dn) @ i"
```

over an action `State(s, d…)` every rule emits with its produced fact.
Every invariant theorem of the declaration's file (§4: a Bool function of
`(state, data)` in the guard subset) is an `all-traces` lemma over the
same action:

```text
lemma budget_bounded: all-traces "All s b p #i. State(s, b, p) @ i ==> (b = '0' | b = '1' | b = '2')"
```

with the predicate rewritten as the guards are; a theorem outside the
subset is omitted and named in the header. The `eventually` entries and
`fair` are out of scope — Tamarin is a trace-safety tool — and are listed
as not projected.

**`--check`.** With `--check`, the command runs `tamarin-prover --prove
Name.spthy` (the binary on PATH or named by `--tamarin-binary`), reads the
summary of the lemmas back by name — `verified (N steps)`,
`falsified - found trace (N steps)`, or a timeout — and prints one row per
lemma in the `oak prove` row shape: `verified`, `falsified`, or `open`
with the prover's words. A falsified `all-traces` lemma is a trace over
the naturals reading, to be replayed against `oak prove` before it counts
as a refutation of the declaration; a falsified `exists-trace` lemma is an
unreachable state, which the model-checker module (§4) would also report.
Without the binary, the file is written and the check is skipped by name,
as `--lean --check` skips without Lean.

**The worked example.** The `Quantum` declaration of §1 projects to:

```text
theory Quantum
begin
builtins: natural-numbers
// oak protocol --tamarin: Quantum, spec/oak/machines.oak
// Reading: fixed-width fields as naturals (u32 budget); 0 lines not projected.

rule Init:
    [ ] --[ Init(), State('Running', %1 %+ %1, 'false') ]-> [ St('Running', %1 %+ %1, 'false') ]

rule tick_Running_Running:
    [ St('Running', budget, pending) ]
  --[ Step_tick(), Guard(budget), State('Running', budget %+ %1, pending) ]->  // budget > 1: budget = d %+ %1 %+ %1 …
    [ St('Running', budget, pending) ]
…
restriction Init_once: "All #i #j. Init() @ i & Init() @ j ==> #i = #j"
restriction Guards: "All x #i. Guard(x) @ i ==> x = 'true'"

lemma reach_Running: exists-trace "Ex b p #i. State('Running', b, p) @ i"
lemma reach_Yielded: exists-trace "Ex b p #i. State('Yielded', b, p) @ i"
lemma reach_Parked: exists-trace "Ex b p #i. State('Parked', b, p) @ i"
end
```

The full text, line by line, is in `docs/notes/tamarin-projection-2026-09.md`,
where the comparison rule "the naturals reading admits every trace of the
width reading" is worked for `tick`.

**What the export is not.** Message terms with an equational theory,
cryptographic primitives, fresh names (`init` constants and enumerated
payload domains are not unguessable), channels and an adversary, roles
over unbounded sessions, and properties over the trace rather than over
`(state, data)`: the declaration has no spelling for them
(`docs/notes/provers-2026-09.md`, "What maps onto a protocol
declaration"). Adding them is the language decision §7 records; until
then this projection is a sanity reading to compare pairwise with TLC and
`oak prove` (`docs/checklists/correctness.md` §2).

## 5. Resource protocols (`via`)

A transition line ending in `via f` binds the transition to the function `f`
that performs it. With at least one `resource T`, the declaration projects a
resource protocol fact (typechecker/resource_resolution.go): the protocol's
states, initial state, and one transition per `via` line, checked against the
typed program by the existing resource resolution. Lines without `via` stay
executable-only. A `via` line carries no `when` guard: the callable's
contract decides the step, and a guard the resource checker cannot read
would hold in the dynamic projection alone (`OAK-M0301`).

The callable may carry its **resource parameter modes** in parentheses:

```oak
Lifecycle: protocol = {
  resource Handle
  initial Open
  look: Open -> Open via inspect(borrowed h)
  shut: Open -> Closed via close(consumed h)
  join: Open -> Open via merge(borrowed mut receiver, borrowed other)
}
```

Each entry is a mode — `borrowed`, `borrowed mut`, or `consumed` — followed
by the name of one of the callable's parameters, or `receiver` for a
method's receiver slot (`50-borrowing.md` §9). Names resolve against the
callable's declaration: an unknown parameter, a name marked twice, or
`receiver` on a function without one is a protocol shape error
(`OAK-M0301`, `CodeProtocolShape`). A marked parameter must have a resource
type, which resource resolution checks. Because protocol declarations are
elaborated with the program's internal names, a protocol declared in one
package binds the same contract in every importer — through a qualified
call, an open or selective import, or a sealed signature — so imports and
sealing cannot erase modes.

### 5.1 The whole `via` clause

The clause carries every fact of a callable's resource contract. Its
grammar, with the callable's own declaration deciding what each name means:

```text
via [unsafe] callable [ '(' entry {',' entry} ')' ] [ ':' result ]

callable := IDENT                  a function declared in the program
          | IDENT '.' IDENT        Type.method — a method of the resource type
entry    := mode IDENT             a resource parameter, or `receiver`
          | IDENT '(' [cmode {',' cmode}] ')' [':' 'fresh']
                                   a callable contract on a function-typed parameter
mode     := 'borrowed' ['mut'] | 'consumed'
cmode    := mode | '_'
result   := 'fresh'                a new authority class no caller name shares
          | 'alias' IDENT          the same class as that argument
          | 'borrow' IDENT {',' IDENT}        a shared borrow of those arguments
          | 'borrow' 'mut' IDENT {',' IDENT}  a mutable reborrow of them
```

```oak
ArenaLifecycle: protocol = {
  resource Arena
  resource Cursor
  initial Open
  make:    Open -> Open   via open(): fresh
  cursor:  Open -> Open   via cursor_of(borrowed a): borrow a
  edit:    Open -> Open   via mut_cursor(borrowed mut a): borrow mut a
  same:    Open -> Open   via peek(borrowed a): alias a
  each:    Open -> Open   via with_each(op(borrowed), borrowed a)
  look:    Open -> Open   via Cursor.read(borrowed receiver)
  release: Open -> Closed via free(consumed a)
  raw:     Open -> Open   via unsafe cursor_raw(borrowed a): alias a
}
```

- **Methods** are spelled `Type.method`, the uniform-call spelling, and
  resolve to the checker's `Type::method` identity; `receiver` in the
  entry list marks the receiver slot (`50-borrowing.md` §9). A bare method
  name is not a callable of the program (`OAK-M0301`).
- **Result identities** are the `: result` clause. Its names must be
  explicit parameters of the callable (identities over the receiver are
  not admitted yet), listed at most once; `alias` takes exactly one. Their
  semantics — validation of the body (`OAK-B0117`), the caller's
  classification, dependency and suspension (`OAK-B0118`, `OAK-B0119`) —
  are those of `50-borrowing.md` §9, and the resolution rules there apply
  unchanged: an alias or borrow names a resource-typed parameter of a
  resource-returning callable, a borrow's origins are `borrowed` or
  `borrowed mut`, a mutable reborrow's origins are all `borrowed mut`.
- **Callable contracts** are the `name(cmode, …)` entries on a
  function-typed parameter. The modes are positional over the parameters
  of the function type, one word per parameter, `_` leaving a position
  unmarked; `: fresh` requires the callable to return fresh authority. A
  contract that marks nothing, one whose count differs from the function
  type's arity, or one on a parameter that is not function-typed is
  `OAK-M0301`. A function value passed for the parameter must carry the
  contract by exact agreement (`OAK-B0116`).
- **`unsafe`** marks the result identity as **trusted**: the compiler
  records the claim and does not validate the body against it
  (`OAK-B0117` is not raised for that callable), so a primitive whose body
  has no tracked provenance — a cursor built over an arena's storage, an
  asm-backed accessor — can state what its result is. Everything else
  about the callable is checked as before: entry authority and retention
  (`OAK-B0114`), exclusivity (`OAK-B0112`), and the caller's reasoning,
  which never depends on whether a claim was validated or trusted. The
  marker requires a result clause (`OAK-M0301`); it is the visible unsafe
  boundary of `00-constitution.md`, recorded in SemIR as the
  `resource.return-trusted` effect beside the identity it trusts, so tools
  and proofs can see where the assumption enters. `Oak.ResourceResult`
  (`spec/lean/Oak/ResourceResult.lean`) states this precisely:
  `Accepted true c p` holds for every body while `Accepted false c p` is
  exactly `Admits c p`, and the caller's classification is definitionally
  independent of the flag.

Every word in a mode or result position must be one of the words above;
anything else is a parse error naming the vocabulary, not a silently weaker
contract downstream. The clause elaborates to the same
`ResourceTransitionDeclaration` facts, callable by callable, that the
compiler's internal declaration path carries, which the tests check by
comparing the two (`compiler/e2e_protocol_via_results_test.go`).

### 5a. Typestate-indexed resources

When a governed resource type is a **record template with one type
parameter**, the protocol puts its state into the handle's type:

```oak
Segment[S]: type = struct { id: u32, generation: u32 }

Custody: protocol = {
  resource Segment
  initial Fresh
  publish: Fresh -> Published via publish(consumed s)
  offload: Published -> Offloaded via offload(consumed s)
  evict: Offloaded -> Evicted via evict(consumed s)
}

publish: (s: Segment[Fresh]): Segment[Published] = Segment { id: s.id, generation: s.generation + u32(1) }
evict: (s: Segment[Offloaded]): Segment[Evicted] = Segment { id: s.id, generation: s.generation + u32(1) }
```

The rules:

1. The projection declares one **marker type per state** (`Fresh: type =
   struct { fresh_: u8 }`, ...), never instantiated as a value, so
   `Segment[Fresh]` and `Segment[Evicted]` are distinct nominal types
   (`20-types.md` §5.1) with one representation (§9, phantom). A program
   that already declares a state's name is `OAK-M0301`.
2. A `via` callable is held to its line: every parameter of the indexed
   type must be `Segment[From]`, a return of the indexed type must be
   `Segment[To]`, a bare `Segment` or a type-variable index is rejected
   (`OAK-M0301`). Calling `evict` on a `Segment[Published]` is therefore an
   ordinary type error, and the legality trap of `custody_next` is
   unreachable from well-typed code (`Oak.Typestate.run_legal`).
3. A transition that consumes one `Segment[From]` and returns
   `Segment[To]` hands back the **same resource in its next state**: its
   result is an alias of the consumed argument by construction
   (`50-borrowing.md` §9, result identity), so the old-state handle is dead
   (`OAK-B0111` on reuse) and nothing is duplicated.
4. A literal of the indexed type — `Segment { ... }`, which takes its type
   arguments from the expected type like a list literal takes its shape
   (`10-syntax.md` §2c), or is an error asking for an annotation — may be
   written anywhere in the **initial state**, and otherwise only inside a
   via callable of a transition **into** that state (`OAK-B0121`). Only the
   transition may make the claim its target state represents.

   This initial-literal compatibility rule applies to explicit-resource
   protocols. Compiler-generated static handles use §2b's stricter sealed
   constructor rule.

5. A transition may **fail and hand the handle back**: its via callable
   returns `Result[Segment[To], Segment[From]]` — the handle in the target
   state on success, the same handle in the source state on failure
   (`try_publish: (s: Segment[Fresh]): Result[Segment[Published],
   Segment[Fresh]]`). The return type is the whole declaration; there is no
   `fallible` keyword to disagree with it. The consumed argument's
   authority flows into whichever arm is matched (`Ok(p)` or `Err(f)`), so
   the old name is dead on both paths and nothing is duplicated; `try`
   composes through its ordinary lowering, re-raising the source-state
   handle. A failed step is a step that did not take: the projection's
   machine advances only on `Ok`, and the model-checker module needs no
   new form (the failure is a stutter). Arms in other states, or a
   type-variable state, are `OAK-M0301`; a later failure that would
   re-raise a handle in a state the function's failure type does not name
   is an ordinary type error — the failure type must say which state the
   resource is left in, a sum over those states when several are possible,
   never a flag (`compiler/e2e_typestate_fallible_test.go`). The `Result`
   is read as a `try` reads it (`10-syntax.md` §2d), by the declaration at
   the head of the type: the library's, or a program's own under the name,
   in the package that declares it or in one that imports it. The reading
   took the text of the identifier, which names a member of a package that
   is not the root by an internal name, so a transition over such a
   package's own `Result` was read as one that cannot fail: the handle an
   arm of its result binds had no provenance for the next transition
   (`OAK-B0112`, "requires consuming authority, but its resource
   provenance is not traceable"), where the same declarations in the
   root build (requests note, D86).

6. A handle may carry **fact indices** beyond its state: a `fact F = A | B`
   clause names a further type parameter of the resource template and the
   closed set of markers it ranges over, projected to marker types like
   the states. `Segment[S, F]: type = struct { ... }` with `fact F = Open |
   Sealed` makes `Segment[Published, Sealed]` a type: a sealed segment is
   a fact the types see, never a flag the guards test. The template's
   first parameter is the state and each further one a declared fact, in
   order; a template with any other parameter count (region parameters,
   ordinary generics) is not typestate-indexed, as before. A via callable
   may move a fact (`seal: (s: Segment[Published, Open]): Segment[Published,
   Sealed]`) or leave it polymorphic (`publish[F]: (s: Segment[Fresh, F]):
   Segment[Published, F]`); the state position still names a concrete
   state, and a fact position names a marker of its set or a type variable
   (`OAK-M0301` otherwise). Construction (rule 4) is keyed on the state;
   a transition into a state may construct it with any fact. The
   protocol's machine, module and monitor read no fact: facts are
   type-level, and the model-checker module is unchanged
   (`compiler/e2e_typestate_facts_test.go`).

A typestate resource may also carry **region parameters**
(`50-borrowing.md` §8c): `Node[R, S]: type = struct { data: View[f32, R],
n: u32 }` with `initial Lazy` and `realize: Lazy -> Realized` gives
`realize[R]: (x: Node[R, Lazy]): Node[R, Realized]`, the same borrows in
the next state, and an operation that needs its operand in storage takes
`Node[R, Realized]` — a wrong order is a type error, not a run-time trap
(ml F7). Region parameters are erased before the state is applied, so
each state's instantiation borrows exactly as the template declares.

`Oak.Typestate` (`spec/lean/Oak/Typestate.lean`) states the calculus —
construction at the initial state, transitions along legal lines — and
proves that the machine state always equals the static index
(`run_sound`), that every applied transition is legal (`run_legal`), and
that a handle at a non-initial state can only come from a transition into
it (`construct_initial_or_transition`). Terminal-state obligations and
parameter modes apply unchanged: `Segment` names every instantiation.

A protocol may also declare **terminal states** (the resolved
`ResourceProtocolDeclaration.Terminal`; source spelling pending with the
other authority spellings): the states an owned resource must reach before
its last name leaves scope (`50-borrowing.md` §9, terminal-state
obligations). The obligation is emitted as the protocol guarantee named
`terminal`, `eventually(S1 or S2 ...)`, so the model checker and the flow
analysis read one fact. Without terminal states the protocol imposes no
obligation.

## 6. What is not derived

Environment assumptions beyond fairness on the declared steps (device
progress, timing) are the TLA+ extension module's. `oak prove` decides
safety invariants (`125-verification.md` §2a) and, for a finite machine,
the `eventually` entries under the declared fairness (§2b) — over the
projection's reading, the first line whose guard holds; TLC checks the
same entries over the declaration's every-line reading. Guards and effects beyond the translated subset — loops, calls into
the program, indices computed from other fields — stay in hand-written
models. The declaration does not generate Lean definitions, state
diagrams, or debugger decoding (constitution: the same fact should
eventually drive them); the run-time monitor it does generate (§2c) is
the first of those to land.

## 7. Direction

- A source spelling for callable contracts on function-typed parameters
  and for fresh-return facts (`50-borrowing.md` §9 names the modes;
  `via` binds them to a protocol's transitions).
- Invariant theorems outside the invariant subset (§4): a call, an `if`, a
  store in the body leave the theorem to `oak prove` alone; a wider
  translation, or a declarative quantifier form in the guard subset, would
  let TLC check them too.
- Payloads and data beyond the current shapes: a record payload with array
  fields, nested records more than one level deep, and a domain the
  configuration chooses per step rather than the default four values.
- A symbolic-prover reading (`docs/notes/provers-2026-09.md`). States,
  lines, payloads, and data map onto Tamarin's multiset rewriting one rule
  per line — the every-line reading TLC also takes — and the sanity export
  (`exists-trace` for each state, the invariant theorems as `all-traces`
  lemmas) is specified as §4b, a third reading to compare with TLC and
  `oak prove`, not yet implemented. A
  security reading needs what the declaration has no spelling for: message
  terms with an equational theory, fresh names, channels, an adversary,
  roles over unbounded sessions, and properties over the trace rather than
  over `(state, data)`; the constitution's rule that one declaration
  drives every view argues for adding them to the declaration, not to a
  side file. Fixed-width arithmetic, division, and index bounds — decided
  exactly here — have no exact counterpart there, so any export is an
  abstraction whose direction must be stated.

Landed since this list was first written: mixed-symbol lowering (§2a:
steps with classed `u8`/`u16` payloads beside steps without), the static
projection of the machine into a handle's type (§2b), typestate-indexed
handles (§5a),
conformance of modules outside the normal form through TLC refinement
(§4a), record payloads and per-replica log data (§1), and invariant
theorems in the model (§4).
