# Verification: theorems, models, and the discharge ladder

Status: implemented subset (§2–§5 are normative for it; §6 is direction).
Oak's verification surface is built from the language it already has. A
proposition is a `Bool` expression. Universal quantification is a parameter
list. A model is a `protocol` declaration. A contract is an `assert`. The
one new word is `theorem`, in the kind slot where `type` and `protocol`
already sit. Everything else — how a statement is discharged, what a
status means, where the proof lives — is a pipeline behind that surface,
and the pipeline reuses the pieces the compiler already trusts: the
interpreter the differential witnesses hold to the compiled program, the
extent facts and the assembler's bit-blaster with their Lean laws, and the
Lean extraction of `95-extraction.md`.

## 1. Principle: one semantic definition, many projections

The constitution (`00-constitution.md`) forbids reconstructing lost facts.
A theorem is therefore not an annotation string: it is a checked
declaration in the program's own type system, with the program's own
scoping, imports, and name resolution, so the same statement drives the
exhaustive decider, the property test, the Lean theorem, and the
documentation. Proof status is never collapsed into a `verified` bit; the
ladder of §3 names what was actually done.

## 2. Theorems

```oak
add_commutes: theorem (x: u8, y: u8) { x + y == y + x }

wraps: theorem (x: u8) = x + u8(255) == x - u8(1)

Color: type = Red | Green | Blue
next: (c: Color): Color = c ? | .Red => .Green | .Green => .Blue | .Blue => .Red
cycle: theorem (c: Color) { next(next(next(c))) == c }
```

`name: theorem (params) body` declares a theorem. `theorem` is contextual,
like `protocol` and `tag`: only `IDENT ':' theorem '('` reads as one, and
`theorem` stays a legal identifier elsewhere. The parameters use the
function grammar (`10-syntax.md` §3, grouped names included); the body is a
brace block or `= expr`, exactly as a function's. The result type is `Bool`
and is never written.

Semantics. A theorem is the claim that its body is `true` for every
assignment of its parameters over their types. It is checked as the
function `(params): Bool` it is — the body types as `Bool`, borrowing and
discipline apply — and it compiles as that function, so a program may call
it (a test, a debug assertion). The logic is Oak's `Bool`: conjunction
`&&`, disjunction `||`, negation `!`, implication spelled `!a || b` or
`a ? b | true`, equality `==` including the structural equality of sum
types and records (`30-adts-patterns.md` §14, `40-records.md` §16), and
case analysis by `match`, and the bounded quantifiers `forall (x: T) {
… }` and `exists (x: T) { … }` over finite domains — `Bool`, the 8- and
16-bit integers, payload-free sum types (`10-syntax.md` §3e). There is no
separate proposition language: the outer `∀` is the parameter list, a
quantifier inside the body is an ordinary `Bool` expression the program
can evaluate, and an existential over a wider type is stated by the
function that produces the witness. In the exhaustive rung a quantifier
uses the interpreter's ordered enumeration. The symbolic rung requires the
body and its reachable calls to be free of observable writes, and it
proves them free of traps before eliminating the binder: the trap
conditions the body records, each under the body's own guards, are
closed over the binders by an existential, and the bit level decides
under the theorem's hypotheses that no assignment of the binders makes
one hold (`asm/theorem.go` `dischargeObligations`; in the lowering
written in Oak, `driver.oak` `discharge_obligations` over the
`LOWER_REACH` problem). So `forall (i: u8) { i >= u8(4) || a[u32(i)] <=
… }` over a `[4]u32` is decided: its reads are in range wherever they
run. Where a trap is possible the theorem is open at the bit level,
whether or not an earlier assignment decides first: a trap the
enumeration reaches refutes, one past the deciding assignment never
runs, and telling the two apart is ordered execution's, which can still
settle a finite claim within budget. At the
bit level each admitted binder is a fresh
leaf of the blast and the quantifier is eliminated from the body's
diagram bit by bit — `forall` the conjunction and `exists` the disjunction
of the two cofactors at each of the binder's variables (Shannon's
expansion; the clause engine has no cofactor and declines, so the
certificate rung leaves a quantified theorem to the diagrams) — so
`exists (x: u8) { u32(x) == (y & u32(255)) }` over a `u32` parameter
decides in a few hundred nodes, and a counterexample names the theorem's
parameters only. A binder over a sum type is decided by enumeration (the
bit level takes `Bool` and the integers); the Lean projection (§5)
renders a quantifier as `List.all`/`List.any` over the explicit list of
the domain, so `decide` evaluates the same enumeration. The prover
written in Oak (§7) takes quantifiers the same way: its parser reads the
binder form, its serializer lays out a fresh leaf `name@qk` per binder
after the parameters' leaves (the Go serializer's twin, word for word; a
binder inside a callee stays with the Go decider), its lowering emits a
quantifier term (kind 7 of the problem words) whose evaluator enumerates
the domain by restarting the body at the leaf's parameter term, and its
blaster eliminates the leaf's variables by an explicit-stack cofactor
memoized in the apply cache — the same nodes the Go blaster creates, so
the verdicts agree node for node over the Go-serialized problem
(`spec/oak/quantifiers.oak`).

Shape (`OAK-V0001`): a theorem is monomorphic (state it at the types it is
about), has no receiver, no variadic tail, no effect clauses, and no
foreign binding. Whatever else the body may do is the deciders' concern:
each fails closed on its own subset and says so in the status.

### 2a. Protocol invariants

A protocol (`112-protocols.md`) is the model. A **theorem is always
universal**: its body must hold for every assignment of its parameters,
whatever their names or order. A parameter called `s` of type
`TurnstileState` does not turn it into a statement about reachable states,
and neither does writing the state first or second. The reachable-state
reading is explicit: an `invariant` declaration names the protocol through
its projected parameter types — `(s: NameState, d: NameData)`, or
`(s: NameState)` for a machine without data — and `oak prove` reads that
declaration as a claim about reachable states rather than every state.
The protocol is found by those types, never by the parameter spellings,
and parameter order carries no meaning; the compiler canonicalizes it to
state then data before generating obligations. Before checking, the
prover adds the two obligations the declaration determines, as ordinary
theorems over the projections (`prove/protocols.go`):

```oak
paid: invariant (s: TurnstileState, d: TurnstileData) { s == .Locked || d.coins > u8(0) }

// generated
paid__base: theorem () { paid(turnstile_initial(), turnstile_initial_data()) }
paid__step: theorem (s: TurnstileState, d: TurnstileData, step: TurnstileStep) {
  buf: [1]TurnstileData = [1]TurnstileData{ d }
  !(paid(s, d) && turnstile_legal(s, d, step)) || paid(turnstile_next(s, span(&buf), step), buf[0])
}
```

The candidate's own row is `decided` when both obligations hold. A failure
of preservation supplies an input to the generated step theorem. The parent
stays `open` until exploration establishes closure or replays a reachable
violation. An exhausted `--cases` budget can therefore leave a `refuted`
step row and an `open` parent. For the 0–2 cycle in
`prove/testdata/unreachable-cycle.oak`, the 1–3 step fails preservation at
1. One case leaves the invariant open. Sixteen cases establish it on both
reachable states.

A step over a `u32` record can decide at the bit level (§3). Exploration
tries legal actions on the executable projection. A violation includes the
action ranks from initialization, in order. A rank identifies a variant and
its concrete payload in the finite step domain. Replay recomputes the
initializers, checks legality at each step, executes the successor, and
checks the original property at the endpoint. An empty path checks the
initial state. A complete graph on which the property holds decides safety
for that fixed instance.

Steps that carry a payload enumerate it with the step (`program(compare:
u8)` is 256 steps). A candidate in the invariant subset is also stated in
the protocol's model-checker module as `Invariant_<name>` and listed in
its configuration (`112-protocols.md` §4), so TLC checks the same
statement: the command that writes the module reads the program the
prover reads, and finds a candidate wherever in it the theorem stands.
Nothing is added to the language: the generated
theorems are the ones a programmer would write, produced so the
preservation shape is never misspelled. The generation is a syntax
rewrite on the parsed program (`Compilation.WithSyntaxRewrite`), so a
build never sees it. Only the names are not a programmer's: `__` is a
sequence no source may write (`83-modules.md` §7), so a file that
declares `paid__base` itself is refused (`OAK-M0108`), alone or in a
package, and no declaration of the program stands in for an obligation.

### 2b. Protocol liveness

A protocol's `eventually` entries (`112-protocols.md` §1) are checked by
`oak prove` over the reachable states of the projection, without TLC. The
prover runs `name_initial`, `name_legal`, and `name_next` in the
interpreter over every step value — payloads enumerated like a theorem's
parameters, the whole exploration bounded by `--cases` — and labels each
transition by its step and by whether it changed the state or the data.
Each entry is then a fair-trap search: `eventually T` fails when a fair
behavior avoiding `T` exists from the initial state, `eventually P -> T`
when one exists from a reachable `P` state. A behavior may stutter
forever, so every state is a candidate trap; a strongly connected set is
fair when every `fair` step is disabled somewhere in it or taken inside
it, and every `strongly fair` step is disabled everywhere in it or taken
inside it (a set that fails only through a strongly fair step is refined
by dropping the states where that step is enabled, as Emerson and Lei
do). A step that never changes the state — `signal(on): Running ->
Running` with no effects — is never enabled as a step, so fairness on it
asks nothing, as in TLA+.

```text
decided   quantum_live2: eventually Running -> Yielded: holds on all 3 reachable states under fair tick, strongly fair resume
refuted   quantum_live1: eventually Yielded: counterexample with no fairness declared: from Running with {budget: 2} a fair behavior never reaches the target, staying within {Running with {budget: 1}; Running with {budget: 2}}
```

The verdict is about the projection, whose `next` takes the first line
whose guard holds; the TLA+ module states the same entries over the
declaration's every-line reading, so a machine with several enabled
lines of one step from one state can pass here and be refuted by TLC —
never the reverse for a deterministic machine. An entry whose state
space exceeds the bound, or whose projection the interpreter cannot run,
is `open` with the reason. Each side of an entry is projected as a Bool
predicate (`name_liveK_from`, `name_liveK_to`) so the check evaluates
the same expression the guards use.

### 2c. Checked invariant synthesis

`oak prove --solver go --synthesize NAME file.oak` searches for an inductive
strengthening of an existing protocol invariant theorem. The source is read
once and never rewritten. The report binds its exact bytes with SHA-256 and
names the original property and protocol. This initial route accepts one
self-contained file, scalar protocol data (fixed-width integers and Bool),
and a pure scalar predicate as the target. Imports and resource `via`
callables are refused. It proves properties of the generated protocol
projection, not of arbitrary implementations of the protocol.

The built-in candidate pool contains equalities and order relations between
same-typed data fields and against literal initial values. An agent or user
can supply a JSON array of predicate strings with `--candidates predicates.json`.
A supplied empty array disables templates; `null`, trailing data, more than
64 candidates, predicates over 4096 bytes, and input files over 1 MiB are
refused. Predicates use the target theorem's parameter names. The allowed
syntax is scalar literals, state variants, data-field reads, arithmetic,
comparisons, Boolean operators, and built-in integer casts. Declarations,
mutation, loops, user-function calls, and assumptions cannot be introduced.
Candidate types and all generated obligations still pass the compiler gates.

The search uses Houdini-style conjunct elimination. Its current invariant is
the **unchanged original property conjoined with retained candidates**. For
each candidate, it checks initialization and preservation under that whole
conjunction. Refuted or unsupported candidates are removed. Removing a
candidate weakens the induction hypothesis, so every remaining candidate is
checked again in the next round. Success requires fresh checks of all three:

1. The complete invariant holds initially.
2. Every legal transition preserves the complete invariant.
3. The complete invariant implies the original property.

Only `decided` results from the existing Go interpreter/BDD ladder count.
There is no reachable-state fallback, imported solver verdict, or new proof
authority. A preservation counterexample can be unreachable, so failed
synthesis is `open`, not a refutation of the original property. Candidate
rejections retain their obligation and counterexample for the next proposal.

Before searching, multiple lines of one step from one state require pairwise
guard-exclusivity obligations to be decided. Unguarded alternatives, overlaps,
and undecided exclusivity leave synthesis open. Thus this first scope avoids
claiming that the executable first-match interpretation proves properties of
a different nondeterministic transition relation. Fairness and liveness are
not synthesized.

`--synthesis-rounds N` bounds pruning rounds (zero selects candidate count plus
one). Exhaustion is `open`; this is a search budget, not an execution horizon.
An accepted inductive invariant covers arbitrary transition counts for the
declared types and fixed configuration, not arbitrary system sizes.
`--cases N` controls the existing exhaustive rung. `--synthesis-json` emits the
structured source identity, retained/rejected predicates, final obligations,
and status. Exit status is 0 only on acceptance, 1 for an open search, and 2
for usage, input, or compilation errors. Other solver backends, Lean output,
compiled witnesses, and CNF output are explicitly refused in this initial
route. The ordinary `oak prove` path remains unchanged.

Example:

```sh
oak prove --solver go --synthesize ordered examples/verification_synthesis.oak
```

The example increments two wrapping counters together. The inferred equality
strengthens the ordering property. The search report describes decisions
made by the Go ladder.

### Replayable safety evidence

`--certify NAME` produces JSON on stdout for one theorem in a self-contained
source file. Generation checks the evidence before writing it. Replay takes
the same theorem name and source bytes. It reconstructs the obligations and
uses the Go and Oak LRAT checkers for each nonconstant UNSAT result. It runs
without a SAT solver or candidate search. A proved property exits 0, a
replayed violation or an incomplete reachability search exits 1, and rejected
evidence exits 2.

The v10 source-evidence profile uses the Go frontend to check a self-contained
Oak source file before reconstructing its obligations. The table gives the
public CLI entry points for the four JSON evidence kinds: scalar, induction,
trace and closure.

| CLI mode | JSON evidence | Outcome |
| --- | --- | --- |
| Default (`--solver oak`) or `--solver sat`, with default `--cross go` | Produces v10 and replays v1–v10 | Reports a checked proof or a replayed counterexample. An exhausted protocol search can report `open` and emit no evidence. |
| `--solver self --cross none` | `--certify` and `--replay` exit 2 | Runs the standalone Oak proof engine on frontend-validated input. On the cycle fixture with one case, the parent stays open and the failed induction step is refuted. |
| `--solver go`, `--solver wasm`, or `--solver self --cross go` | `--certify` and `--replay` exit 2 | These modes report their ordinary ladder verdicts. |

CI replays archived producer output with SAT search disabled. For example, the
same byte-division protocol checks three induction obligations under v9 and six
under v10. Removing its v10 scalar preservation step makes replay exit 2.
The corpus also covers the signed counterexample at `x = -128`, the 288-state
closure, and a ten-action violation that replays with `--cases 1`.
[CLI compatibility tests](../../prove_evidence_test.go) · [Archived source and evidence](../../prove/testdata)

```sh
oak prove --certify ordered --cases 1 examples/verification_synthesis.oak > ordered.json
oak prove --certify ordered --replay ordered.json examples/verification_synthesis.oak
oak prove --certify consistency golden/quint/two_phase_commit.oak > consistency.json
oak prove --certify consistency --replay consistency.json golden/quint/two_phase_commit.oak
```

- **Scalar theorems.** The checker reads the checked expression and its
  fixed-width types independently of the ordinary theorem lowerer and
  word-level simplifier. It supports Bool and signed and unsigned integers
  at 8, 16, 32, and 64 bits. It checks exact literals, widening, named
  integer `trunc`, `saturating`, and `bits` conversions, wrapping addition,
  subtraction, multiplication and negation, saturating and trapping addition
  and subtraction, saturating and trapping multiplication through 32 bits,
  division and remainder by positive and negative powers of two, unsigned byte
  division and remainder with any divisor, zero-divisor traps, comparisons,
  Boolean operations, unsigned bitwise operations and shifts, checked assertions,
  two-arm Boolean conditionals, and initialized scalar locals. Each operation
  runs at its checked width. A shift count at or above the operand width and
  a failed assertion trap only on paths that reach them. The checker requires
  the source and the lowered claim to trap on exactly the same inputs and to
  return the same Boolean on every other input. The translation obligation
  must fold to true or have a checked LRAT refutation of any difference.
  A second obligation checks the production CNF verdict. For a counterexample,
  replay runs the original theorem with the decoded inputs and checks the
  expected false return or trap.
  The ordinary `--solver sat` rung uses this translation check on the
  admitted fragment. It replays each SAT model through the interpreter
  and displays signed inputs at their declared types. Other expressions
  use its existing proof boundary.
  A request to certify a scalar theorem outside this profile exits 2. For
  example, general runtime `u16` division and trapping 64-bit multiplication
  are outside the v10 profile.
  The widening fixture refutes `no_wrap` at `x = 4294967295` and proves
  the matching rewrite when a 16-bit input widens before the addition.
  For the guarded eight-bit shift, excluding `k >= 8` proves the theorem.
  Excluding only `k > 8` replays a shift trap at `k = 8`.
  [Widening fixture](../../prove/testdata/scalar-widening.oak) · [Shift and assertion fixtures](../../prove/testdata/scalar-shifts.oak)
  For a signed byte, truncating a sign-extended word recovers the original.
  Reinterpreting the byte as unsigned before widening changes the result for
  negative inputs. The boundary fixture replays that difference at `x = -128`.
  [Signed and unsigned conversion fixtures](../../prove/testdata/scalar-conversions.oak)
  For same-signedness saturating narrowing, the checker extends the retained
  bits back to the input width. If they recover the input, it returns those bits.
  Otherwise it returns the destination bound selected by the input's sign.
  At `x = -129`, saturating to `i8` returns `-128` and truncating returns `127`.
  [Saturating conversion fixtures](../../prove/testdata/scalar-saturation.oak)
  For `u64_trapping_add(x, 1)`, a guard excluding the largest `u64` proves
  the increment safe. Without the guard, replay runs the theorem at
  `x = 18446744073709551615` and confirms the overflow. For signed subtraction,
  replay confirms that `i8_trapping_sub(-128, 1)` traps.
  [Arithmetic overflow fixtures](../../prove/testdata/scalar-overflow.oak)
  For saturating and trapping multiplication, the checker compares the full
  double-width product with the result type's bounds. On signed bytes,
  multiplying `-128` by `-1` wraps to `-128`, saturates to `127`, or traps,
  according to the operation. Wrapping multiplication also covers 64-bit operands.
  [Multiplication fixtures](../../prove/testdata/scalar-product.oak)
  For unsigned division and remainder, replay accepts a divisor whose value
  expression computes a power of two using only constants. The checker reads
  its bits at each operation's declared width. For example, a local of type
  `u16` initialized with `u8(255) + u8(9)` holds `8`. Replay shifts the dividend
  to obtain the quotient, then subtracts the whole multiple to recover the
  remainder. This covers `1` through the highest single bit of each word.
  For signed and unsigned words, a constant zero divisor traps on the path
  that evaluates the operation. A replayed counterexample includes the
  interpreter's division-by-zero or modulo-by-zero message. Traps while
  computing the divisor also carry the path that evaluates them.
  [Division and remainder fixtures](../../prove/testdata/scalar-division.oak) · [Computed divisor fixtures](../../prove/testdata/scalar-computed-divisors.oak) · [Lean proof](../../spec/lean/Oak/IntegerDivision.lean)
  For signed inputs, the theorem lowerers add `|d| - 1` to a negative dividend
  before shifting, so the quotient rounds toward zero. The source checker divides
  the unsigned magnitudes and restores the signs. For example, `-7 / 4` yields
  `-1` and `-7 % 4` yields `-3`. Dividing the signed minimum by `-1` wraps at
  the operation's width, including when its result subsequently widens.
  [Signed division fixtures](../../prove/testdata/scalar-signed-division.oak)
  For a `u8` dividend and divisor, the theorem lowerers read the dividend
  one bit at a time and subtract the divisor when it fits the partial remainder.
  The source checker starts with the whole dividend and tests shifted copies of
  the divisor, largest first. Lean checks both calculations against unsigned
  division and remainder for every nonzero byte divisor. A runtime zero divisor
  traps only if execution reaches the operation. For example, replay proves
  `d == 0 || x % d < d` and refutes `x / u8(3) < u8(85)` at `x = 255`.
  [Unsigned byte fixtures](../../prove/testdata/unsigned-byte-division.oak) · [Lean proof](../../spec/lean/Oak/IntegerDivision.lean)
- **Induction.** The synthesizer proposes predicates, optionally supplied
  with `--candidates`. Replay reconstructs the conjunction from the
  requested property and those predicates. It checks all required guard
  pairs, initialization, preservation over the full typed action domain,
  and implication. For supported integer and Boolean data predicates and
  field updates it also reconstructs a scalar base, one preservation
  obligation per declared transition, and a scalar implication directly
  from the protocol lines. It evaluates the guard in the pre-state and
  runs the field writes in order on the enabled branch. Replay checks the
  exact number, order, and identity of the obligations against the supplied
  evidence. Version 2 added preservation checks for supported shift effects.
  Version 3 also checks signed fields, integer truncation, and bit
  reinterpretation in predicates and transition effects. Version 4 extends
  those checks to saturating integer narrowing. Version 5 adds saturating
  and trapping addition and subtraction in predicates, guards, and field updates.
  Version 6 extends these checks to the supported multiplication forms.
  Version 7 adds the supported division and remainder forms.
  Version 8 also checks divisors computed from constant expressions.
  Version 9 checks signed division and remainder by power-of-two magnitudes.
  Version 10 also checks unsigned byte division and remainder with runtime
  divisors in predicates, guards and field updates. Replay rebuilds the
  original obligations, including the opaque quotients used by older versions.
  [Byte division protocol](../../prove/testdata/unsigned-byte-division-protocol.oak) · [Version 9 evidence](../../prove/testdata/unsigned-byte-division-protocol-v9.json)
  [Guarded shift protocol](../../prove/testdata/guarded-shift-protocol.oak) · [Signed field protocol](../../prove/testdata/signed-protocol.oak)
- **Finite reachability.** A trace carries action ranks as nonnegative 64-bit
  integers. Replay decodes only the supplied actions, using declaration order
  for variants and varying the final record field fastest. A one-step trace can
  replay with `--cases 1` even if its action has two 16-bit payload fields.
  A closure certificate carries one predecessor and action per discovered
  state after initialization. The checker reconstructs these states, checks
  the property on every member, and independently tests every step from
  every member for closure. This uses the ordinary interpreter projections.
  The three-participant two-phase-commit example checks 288 states this way.

The trusted code includes the Oak frontend, the source reconstruction, the
term and CNF semantics, and the evidence checkers. The protocol claims concern
safety of the declared projection and instance. Existing Lean results cover
parts of the CNF and LRAT pipeline. Lean also proves that the Boolean
translation obligation distinguishes a trap, a false result, and a true
result. Given the encoding of that obligation and a checked allocation
trace, a proven fold or an accepted clause proof gives equal outcomes.
Lean also proves the reader's two-width complement rule for signed widening
and the sign-extension/truncation round trip for any ordered pair of widths.
[Boolean outcome theorem](../../spec/lean/Oak/ScalarTranslation.lean)

For unsigned `u8`, `u16`, `u32` and `u64`, Lean proves that literals,
parameters, widening and wrapping addition have the same value in the source
model and in the reader's term model. The proof covers all six comparisons.
For assertions, Boolean branches and short-circuit OR with total guards, it
also proves that a trap term fires exactly when evaluation reaches a failing
assertion. Formal CI projects the checked Go AST and the actual reader terms
separately and checks their agreement on all sixteen operand-width pairs,
the widening laws and the guarded assertion fixture. The Go frontend and
those projections remain trusted. Composing this result with the Boolean
outcome theorem still requires evidence that the actual bit projection and
gate encoding preserve the claim and traps.
[Unsigned source proof](../../spec/lean/Oak/ScalarSourceTerms.lean) · [Go correspondence test](../../asm/scalar_source_lean_test.go)

### Offline mixed-width rewrite pilot

The pilot encodes a source and destination width as contiguous low-bit masks
in a single 64-bit theorem. It checks that truncating a sign-extended word
recovers its low bits, that zero extension preserves those bits, and that
sign extension fills the upper bits according to the source sign. The guard
covers all 2,080 ordered width pairs with `1 <= from <= to <= 64`.
At the example rewrite site, Oak checks the bounds and both substituted
masks before returning the low word. The 64-bit case has an explicit mask
to avoid an out-of-range shift. The optimizer does not invoke the pilot.
[Oak fixture](../../experiments/mixed-width/roundtrip.oak) · [Bhat et al.](https://grosser.science/pub/10.1145/3839511/)

```sh
OAK_SAT_SOLVER=cadical oak prove --certify masked_roundtrip experiments/mixed-width/roundtrip.oak > roundtrip.json
oak prove --certify masked_roundtrip --replay roundtrip.json experiments/mixed-width/roundtrip.oak
oak run experiments/mixed-width/roundtrip.oak
```

The translation obligation folded to true. The theorem produced a
3,969,215-byte text LRAT proof accepted by both the Go and Oak checkers.
The last command exercises valid substitutions, reversed widths, an
incorrect mask, and the width boundaries.

## 3. The discharge ladder

Every theorem is placed on one rung, from the strongest evidence down:

| Status | Meaning |
| --- | --- |
| `decided` | The compiler decided the statement itself, one of two ways. **Exhaustively**: it evaluated the body on every element of its finite parameter domain and every case held — domains are `Bool`, `u8`, `i8`, `u16`, `i16`, payload-free sum types, and declared records of those (the product of the field domains), with the product of the parameter domains bounded (`--cases`, 65536 by default); the evaluator is the interpreter the differential witnesses hold to the compiled program. The interpreter reports a trap as a failed evaluation like any other, so a body whose evaluation fails at some input goes on to the bit level, where a trap is an obligation: a theorem whose body traps on an input of its domain is `refuted` at that input, in the Go ladder and in the solver written in Oak alike, and a failure the bit level does not explain leaves the theorem `open` with both reasons. A case in which a floating-point operation yields a NaN is settled for every NaN the operation may yield, or leaves the theorem open (section 3, the NaN of an operation). **At the bit level**: for parameters that are fixed-width scalars or `Bool` of any width, the body was lowered to the assembler verifier's term language (`94-assembler.md` §8; wrapping arithmetic, bitwise operators, comparisons, conditionals, typed locals, counted loops, data-dependent loops unrolled, calls to program functions of the same shape inlined; no views or recursion) and bit-blasted. A data-dependent loop is unrolled to 4 iterations, then 16, then 64: each iteration runs the body under the loop's condition and keeps the state otherwise, so a loop that has exited stays exited however many iterations follow, and the condition after the last, under the path to the loop, is an obligation the decider proves false before the unrolled loop stands for the loop (`asm/verify.go` `unwindLoop`, `asm/theorem.go` `dischargeObligations`; `prove/solver/lower.oak` `step_while`, `driver.oak` `discharge_obligations`). A theorem over a search, a halving, or a scan of a short array is decided this way; a loop not proved to exit within 64 iterations leaves the theorem open at the bit level (`a loop may run more than 64 iterations (at x=127)`), and the exhaustive rung may still settle it. The loops are unrolled further only when the check is refuted, at an input where a loop is still running: a check that exceeds the node budget is not repeated at more iterations, which only enlarge it, and the row reads `the decider could not show that every loop exits within 4 iterations (the bit-level decision exceeded its node budget)` (reason 61 in the lowering written in Oak); a binary search over four `u32` elements was such a row. Past the node budget, the claim and its traps are tried once more over the control skeleton (`asm/skeleton.go`): every comparison of a parameter's value, other than through a condition, becomes a fresh one-bit outcome, one per structurally distinct comparison, so the diagram tracks only the control — loop counters, indices, results chosen among constants — over free outcomes; a proof there is a proof of the theorem, since each comparison's real outcome is one value of its outcome, and nothing is concluded from a failure. The binary search's exit check and its result's range (`search(a, key) <= 4`) decide this way in a few hundred nodes, `at the bit level over the control skeleton`; a claim that relates the result to the array's values does not. The solver written in Oak takes the skeleton too (`prove/solver/driver.oak` `skeleton_in_oak`): over the problem its lowering built, on the default path, where the row reads `lowered and decided in Oak` and the Go decider confirms it, in the shell of `--solver self`, and for a loop's exit check (`discharge_obligations`). Before the diagrams, the shell of `--solver self` runs the word-level rung written in Oak (`prove/solver/word.oak`, the twin of `asm/wordlevel.go`): a term's value modulo 2^w as a polynomial over atoms, with the atoms, monomials, and forms interned as records, so equal content is one record, and frame stacks for the walks. A claim its forms prove, with every trap shown impossible, is `decided` `by word-level normalization`, with no diagram and no certificate, as the Go ladder's word-level rows are; the rung never refutes. Where the Go rung substitutes the parameters an equality hypothesis fixes, the Oak rung binds a parameter to the constant that a fact it assumes equates an injective view of the parameter with, under a memo keyed by the bindings in force; it folds an operation over constant operands as the evaluator does (`lower.oak` `float_eval`), an IEEE comparison of two constants among them (`fold_float_cmp`, though never a form compared with itself, which a NaN would falsify), and binds no NaN leaf. A product, a quotient under a nonzero divisor, and a test vector written as a theorem (`!(a == K1 && b == K2) \|\| f(a, b) == R`) decide there without a diagram, where the diagrams blew their budget and the certificate rung ground on (`TestOakWordLevelRungDecidesWhatGoDecides`, `TestOakWordLevelRungSubstitutesAGuardsEqualities`). The saturating and trapping forms of the checked arithmetic family (`20-types.md` §11.1a) are the wrapped result beside a test that the exact result left the type's range: an unsigned sum below an operand, an unsigned subtrahend above the minuend, a sign that a signed sum's operands (or a difference's minuend) share and the result lost, a product that its wrapped value does not extend back to at twice the width. A saturating form takes the bound on the side the exact result left; a trapping form's overflow is a trap obligation. A 64-bit product's overflow needs its high half, which no term models, so those forms are refused. The saturating conversion between integers is the operand clamped to the target's range at the source's width (`asm/verify.go` `lowerArithmetic`, `saturatingConversion`; `prove/solver/lower.oak` `step_arithmetic`, `step_saturating_conv`; checked against exact integers on every 8-bit operand pair, `TestArithmeticBuiltinsMatchTheirContract`). The checked forms, which return `Result[T, Overflow]`, are that `Result`: `Err(.Overflow)` under the same overflow test and `Ok` of the wrapped result otherwise, and the checked conversion between integers (of one signedness, the target narrower) is `Err` exactly when the operand is outside the target's range (`asm/verify.go` `checkedValue`, `checkedConversion`; checked against the interpreter on every 8- and 16-bit operand, `TestCheckedFormsAgreeWithTheInterpreter`). A float converted to an integer (`20-types.md` §11.3.4: the trunc, saturating, and checked rows) is `fcvtzs` or `fcvtzu` at the target's width, which saturates there and sends NaN to zero; an 8- or 16-bit target converts at 32 bits, where its whole range is exact, and then the trunc and checked rows keep the low bits while the saturating row clamps them to the target's range. The trunc row's trap, NaN or a value outside the target's open interval, is an obligation, and the checked row is `Err` exactly there (`asm/floats_lowering.go` `floatToInteger`, `truncRangeTrap`, `asm/verify.go` `checkedFloatConversion`; `prove/solver/lower.oak` `step_float_conv`, `clamp_narrow`; checked with the interpreter against exact values at every target's bounds, and over every `f32` by laws relating the rows, `TestFloatToIntegerRowsInEveryLowering`). The assembler verifier still refuses the narrow targets, whose machine code it does not model (`94-assembler.md`). A local, a callee's result, or a match scrutinee of an instance of a generic sum type (`Option[u32]`, `Result[u32, E]`, a checked form's `Result`) is an aggregate like a declared sum type's, under the name the checker gives the instantiation (`Option_u32`; `compiler.ProofSpecializations`, the declarations the backends emit). Both are the Go lowering's: the parser written in Oak does not take the standard library's generic declarations, so such a theorem is lowered in Go and its terms are decided by the solver written in Oak or the Go one. An equality `==` or `!=` between records, arrays, or sum types is their structural equality in both lowerings: every leaf equal, a float leaf by IEEE `==`, and a sum's tags equal and, under the tag that names a variant, its payloads (`asm/verify.go` `aggregateEqual`, `prove/solver/lower.oak` `agg_eq`, `Oak.AggregateEquality`), with a bare variant typed by the other operand (`point_cmp(a, a) == .Equal`), and its bit is the constant true. A construct that traps on some inputs — a variable shift count reaching the width, a refinement's construction `Name(e)` whose predicate may fail — records its trap condition as an obligation the decider proves impossible first, so a theorem whose body traps is `refuted` at the trapping input rather than read as true; a parameter of a refinement type is its base under the predicate as a hypothesis (the claim is about the values the construction admits), and so is a refined field, element, or payload of a record, array, or sum-type parameter, a payload's predicate holding only under its variant's tag (`refinementHypothesis`; so an empty refinement on one variant's payload leaves the other variants' values in the domain), and a callee's refined parameter or return is its base; an `f32` or `f64` is its IEEE 754 bit pattern, with the total operations, comparisons, `min`, `max`, and `total_order` as bit operations (`Oak.FloatBits`) and arithmetic, sqrt, fma, `min_num`/`max_num` beside a NaN, the NaN a `min`/`max` yields, and the conversions as uninterpreted operations (`Oak.Uninterpreted`: decided up to the IEEE operations, no algebraic law assumed; an application whose operand bits are all fixed by the term's structure — a literal, a masked selector — folds to its IEEE value when built, by the known-bits analysis of `Oak.KnownBits`); a parameter of a record or sum type is an aggregate of scalar leaves — one symbolic parameter per field, a tag per union under the hypothesis that it names a variant — and calls pass such values by copy, a span of a local array as an alias (so a callee's write-back is seen), and return them merged leaf by leaf across match arms, so a protocol invariant's inductive step over a `u32` record decides here; an `assert` in a reached body is a trap obligation like a shift's, and every trap obligation carries the path condition under which the program reaches it (the right operand of a short-circuit or only when the left is false, a match arm only when its pattern is the first to match); the term semantics are those of `Oak.AssemblerSemantics`, proved against Arm's ASL and checked against the silicon. The blast orders the parameters' bits interleaved (bit j of every leaf adjacent, so an adder across parameters stays linear); beside it, when the parameters allow, run a second order with each root parameter's leaves in a block of their own (two aggregates related only through their normal forms are exponential interleaved and linear apart) and a third with the control parameters — those a conditional's guard or a shift count reads — before the data ones (several selectors compared to constants are exponential interleaved and linear once the selections are read first); the orders run together over the same terms and the first to decide within the node budget stops the others, the detail naming it (`parameters in blocks`, `control bits first`). A field or element may be read off a call's or a literal's value, and an array element at a data-dependent index reads as the elements merged under the index (a write, every element under it) with the bounds check as a trap obligation, and a read at a constant index past the end is a trap obligation of its own, so the theorem is `refuted` wherever the read is reached. A constant table — a top-level array of fixed-width integers with a literal initializer that no statement writes, the table the native backend keeps in read-only data — is read by value in a theorem and in its callees, so a lookup `T[i]` is the table's elements merged under the index with the bounds check as a trap obligation (`compiler.ProofConstantTables`, `asm/verify.go` `constantTable`; the Go lowering's alone, since the serializer written in Oak takes no table); a table some statement writes stays out, and a theorem reading it is open, and so does a table of more than 4096 elements, which a read by value would build element by element (`proofTableElements`); a table no function or theorem names is never built. **By certificate**: the same terms as Tseitin clauses — by the clause engine written in Oak (`prove/solver/cnf.oak`, the diagram engine's own term walk under a mode word, the unique table as its gate memo, the same folds) with `asm/cnf.go` as its Go twin (exact ordered formula identity reuses checked evidence; different formulas require independently checked matching verdicts) — the obligation clause "some trap fires or the claim is false", an external SAT solver's `UNSATISFIABLE` verdict counted only with an LRAT certificate that both the Go checker (`prove/lrat.go`) and the checker written in Oak (`prove/solver/lrat.oak`) accept, the detail reading `an LRAT certificate of N steps, checked in Go and in Oak`; a model counts as a counterexample only when the clause engine's own evaluation confirms it (`Oak.RupCheck` states that an accepted certificate refutes its formula; `Oak.Tseitin` states that each gate's clauses hold exactly when the gate variable equals the operation's value, that the engine's folds are identities, and that with every gate determined by the inputs the formula is satisfiable exactly when some input makes the obligation true — the laws the encoder is checked against by truth table, `asm/cnf_test.go`, and against the diagram engine over the corpus; `Oak.SolverLaws` states what the solver relies on for its record to be accepted — the resolvent step is a two-hint chain and is implied by its parents, the replayed reasons in trail order followed by the conflict form a chain from the learned clause's negation, the analysis's marks over a propagation trail give that condition, and the model reconstruction after variable elimination yields a model of the eliminated clauses whenever the resolvents hold). The detail names which, and the case count, BDD node count, or certificate length. |
| `refuted` | One of the deciders found a counterexample. The theorem is false; the assignment is reported, each parameter spelled as a value of its type in every solver mode alike: a signed one from its least value (`b=-2`), a float in Go's exact hexadecimal spelling (`x=0x1.8p+00`, the `'x'` format of `strconv.FormatFloat`) with a NaN's bits kept (`x=NaN(0x7ff8000000000001)`) and an infinity as `+Inf` or `-Inf`, any other scalar unsigned. A float field of a record or sum type prints its bits. A theorem refuted by a trap reads `the body traps at` its input, or `the body traps` when it has no parameters. |
| `proved` | Lean checked the theorem's statement over the extraction of the program (§5): `oak prove --lean out.lean --check` ran Lean on the projection and its statement drew no error. The compiler never awards this rung on its own; it reads Lean's diagnostics. A hand-written proof lives in a module of its own that imports the projection. |
| `open` | No decider applies (a domain too large, a parameter type that is not finite) and the statement awaits its Lean proof. The reason is reported. |

The Go LRAT acceptance kernel is `internal/lrat/lrat.go`; `prove/lrat.go`
keeps the public compatibility and word-encoding surface. The Oak kernel
`prove/solver/lrat.oak` checks caller-owned word views and scratch arrays.
Its header must describe the whole view, including the complete step suffix;
all literal words must name declared variables even after a tautology is
detected. Every supplied hint must also name a live clause. A tautological
target needs no propagation and can omit its hints. The extracted hint scan
satisfies this rule by `Oak.LRATRUP.settled_hints_live`. Input counts are checked with subtraction before endpoint addition,
and an output span shorter than three words returns `LRAT_CAPACITY` without
writing it. `TestLRATKernelRawWords` sends raw records directly through the
compiled Oak implementation, bypassing the Go encoder and allocating driver,
and compares mutation acceptance with the independent Go checker.
The formula-bound `lrat_check_record` wrapper and the raw stream driver share
`lrat_check_allocated`. Before allocation, they check complete framing and
require each scratch count to be below 1073741823, so reserving one sentinel
element and multiplying by four cannot wrap. The stream's body also leaves
space for its eight header words. Short output spans cause no writes or
allocations. Allocation failure returns `LRAT_CAPACITY`, frees successful
allocations, and never constructs an owner from a null pointer. The raw driver
decodes only complete reads and requires EOF after the declared body, refusing
trailing bytes as well as words. `TestOakLRATAllocatedEntry` and
`TestOakLRATRawStreamEntry` exercise these production entry points with count
boundaries, every truncated byte, and failure at every allocation site; their
allocator shim checks cleanup and rejects oversized requests deterministically.

`Oak.LRATBounds` proves the extracted production `lrat_fits` and
`lrat_alloc_fits` guards equivalent to mathematical bounds, with exact
non-wrapping allocation sizes, endpoints, and indices.
`TestLRATKernelBoundsExtract` checks the extraction for source drift.
`TestLRATKernelRUPExtract` pins the complete production `lrat_rup` extraction,
including its mutable assignment/trail loops. `Oak.LRATRUP` proves the extracted
rollback loop clears exactly the used trail prefix, preserves all other
assignments and the trail, and restores zero scratch when every nonzero
assignment is tracked. Its counter cannot wrap before the declared endpoint.
`Oak.LRATRUP.production_rup_entails` (in `Oak.LRATRUPSoundness`) proves that an accepted call to
the extracted production `lrat_rup` entails its decoded target clause in the
exact live word database, assuming zero scratch for declared variables,
sufficient assignment capacity, and valid declared variables in live clauses. Its proof follows
target negation, the duplicate-aware clause scan, and the hint loop; it does
not assume a supplied abstract propagation derivation. The scan's candidate
counter is proved non-wrapping using its progress invariant.
The whole-record theorem in `Oak.LRATRecordSoundness` establishes these
preconditions on every call. Composition with the independent formula-binding
gate remains a separate obligation. Allocation/FFI
semantics, extraction correctness, and compiled ARM64/RV64 executables remain
separate kernel obligations.

`TestLRATKernelCheckerExtract` pins the complete production `lrat_check`
extraction. `Oak.LRATCheckerState` proves its RUP function extensionally equal
to the separately extracted implementation covered by `production_rup_entails`.
It proves the actual assignment initializer clears exactly the declared
variables while preserving the unused scratch suffix, and the inclusive
live-table initializer starts with an empty database without counter wrap.
The extracted deletion loop only removes live entries, even on partial
failure, so it preserves every database model and the live-variable invariant.
`Oak.LRATRUPValidity` proves acceptance validates every target literal's
variable index, including the suffix after a tautology has settled the RUP
check. This establishes validity for the next stored clause from production
execution rather than assuming it for incoming targets.

`Oak.LRATStore` proves the production addition-copy loop writes exactly the
target interval and preserves every other store word. With the live clauses
contained in the already-used prefix, the copy and metadata writes implement
exactly one insertion of the decoded input clause. Composed with
`production_rup_entails`, this proves an accepted RUP addition preserves every
old database model. The same transition preserves the used-prefix and
live-variable invariants. The accepted initial-clause literal scan is proved
to perform the same copy while validating every literal, so its insertion
also establishes those invariants. The production initial-clause framing
guards imply the source/destination bounds and non-wrapping arithmetic used
by these proofs.

`Oak.LRATTrail` derives trail coverage from the actual target and hint loops.
Each fresh assignment appends a distinct declared variable, which establishes
trail capacity and rules out counter wrap. `production_rup_restores_zero`
then proves every completed RUP call restores zero declared-variable scratch,
including refused calls, while preserving assignment and trail sizes.
`production_addition_state` combines this result with the store and
live-variable invariants required by the next addition. Neither theorem
assumes trail coverage. The dedicated LRAT CI gate checks these proofs for
proof holes and runs the raw-record corpus with scratch-cleanup assertions,
including successive additions and refusal after a successful addition.

`Oak.LRATInitial` composes the complete production initial-clause traversal
with a separate decoder using natural-number cursors. Every model of the
decoded input survives the traversal. Framing checks establish non-wrapping
source and store bounds; literal validation establishes declared-variable
validity; metadata capacities and the used-store invariant are preserved.
The clause counter reaches exactly the declared count plus one, and a model
of the input rules out setting the empty-clause flag during initialization.
`production_initialization` connects this traversal to the actual live-table
and assignment resets, deriving the empty starting database and zero scratch
from completed executions rather than caller-supplied state invariants.
The CI contract pins this theorem's assumptions and checks its axioms;
compiled regressions start with dirty metadata, live bytes, store, assignment,
and trail buffers and check both successful and refused initialization.

`Oak.LRATRecord` derives non-wrapping addition and deletion cursors from
production framing predicates, including zero-length deletions. Accepted
addition combines those bounds with the actual RUP and store-copy executions
to preserve the model, live-store invariants, metadata and scratch capacities,
and zero scratch. Deletion preserves that same state even after partial
refusal. The outer loop cannot turn a refused entry status into acceptance.
The new framing/transition theorems are included in the proof-hole gate;
raw regressions cover maximal body/hint counts, deletion followed by addition,
and refused records followed by otherwise valid records.

`Oak.LRATSteps` proves model preservation through the complete outer step
parser, including deletion, insertion, refused branches, and scratch
restoration between additions. Under a model, neither traversal can set the
historical empty-clause flag, including when an empty clause is later deleted.

`Oak.LRATChecker.production_record_sound` (in `Oak.LRATRecordSoundness`) proves that
acceptance by the complete extracted production `lrat_check` refutes its
independently decoded initial formula. The theorem assumes only the actual
accepted call: it derives capacities and non-wrapping bounds from the header,
initialization from the executed reset loops, and store/scratch invariants
through both outer traversals. It assumes neither a propagation trace nor a
parser trace, and requires no external fuel or zero-scratch premise. The
header/continuation factorization is proved equal to the original extraction.
The LRAT CI gate pins this theorem's full contract and rejects dependencies
on axioms other than Lean's foundational `propext`, `Classical.choice`, and
`Quot.sound`.

`Oak.LRATChecker.production_bound_record_sound` (in `Oak.LRATBoundRecord`)
composes this result with the extracted production `lrat_matches_formula`
gate. Acceptance of both calls refutes the independently retained expected
formula, decoded with the same natural-cursor semantics. The binding loop
proves exact equality of every initial payload word and the clause count.
A separate induction on successful initial parsing proves decoder locality:
no clause length or literal can escape that shared payload. This matters
because identity alone may accept matching malformed clause lengths. The
composition assumes only the two accepted calls, with independent fuel
values; it adds no framing, decoder-equality, or scratch-state premises.
CI checks binding extraction drift, the complete theorem contract and
foundational-axiom whitelist, and matching malformed-payload regressions.

`Oak.LRATChecker.production_record_decodes` (in `Oak.LRATAdmission`) derives
successful bounded decoding directly from an accepted checker call. The proof
follows the actual initial-clause loop and final cursor check: each length and
literal body stays inside the declared region, the clause counter terminates
at the declared count, and no trailing payload remains. This establishes that
the total decoder used in the soundness proof denotes a completely framed CNF.
`production_bound_cnf_sound` combines the same traversal with the production
binding gate to produce a successfully decoded, unsatisfiable expected CNF.
Its only premises are the two accepted calls; expected-decoder success is now
a conclusion. CI pins both contracts and audits their transitive axioms.
Regressions cover clause-count disagreement, empty clauses with unused payload,
and initial clause bodies crossing into the proof section.

`Oak.LRATPreflight` proves the production allocation admission checks. The
allocating entry calls the shared `lrat_record_fits` helper, whose extraction
is checked for drift. Accepted preflight establishes all header indices are
in bounds, exact framing of the UInt32-sized record view, and positive,
non-wrapping element and byte counts for all six scratch requests. The actual
`lrat_header_fits` gate also establishes exact positive stream-buffer byte
allocation. These results compose the existing arithmetic lemmas with the
production guards; they do not assume those arithmetic preconditions from
the caller. The required LRAT gate pins the contracts and audits their axioms.
Compiled entry tests reject truncated or inconsistent raw framing before any
allocation, and check that zero declared capacities still reserve sentinels.
Allocator success, ownership conversion, cleanup and FFI execution remain
separate from these arithmetic and admission proofs.

`Oak.LRATLifecycleSoundness` proves the normally returning allocating entry's
resource protocol for every subset of the six allocation failures. Replay
rejects ownership of null, checker calls without all owners, freeing an owned
block, and duplicate frees. Successful replay leaves each successful allocation
freed and each failed allocation absent; output-capacity and preflight refusal
have empty schedules. The proof uses kernel reduction over all 64 outcomes.

This is a narrowly source-audited protocol, not general FFI extraction. A
required Go audit compares the entire `lrat_check_allocated` function's tokens
and parsed form with a complete schema; that same schema emits the committed
allocation/own/check/disown/free schedule. Mutation controls reject missing or
misdirected frees, disowns, guards and checker calls. The protocol assumes fresh,
distinct non-null malloc blocks, identity-preserving own/disown, a normally
returning borrowing checker, and `free(NULL)` as a no-op. It does not prove the
foreign implementations, general source translation, or abnormal termination.
Compiled regressions independently run all 64 failure masks against accepted
and refused records (128 executions), tracking pointer identities and exact
release order in addition to leak counts. Existing single-failure and raw-stream
cleanup cases use the strengthened shim too. CI requires the source audit,
complete Lean contract and axiom audit, and these compiled regressions.

The scalar `lrat_fits` and `lrat_alloc_fits` guards now have ARM64 and RV64
assembler units used by the solver package. The existing verifier must prove
each unit equal to its actual production Oak definition; wrong endpoint and
allocation-threshold mutations must yield counterexamples. RV64 explicitly
normalizes the low 32 bits before unsigned comparisons, including the
subtraction result. `Oak.LRATNativeGuards` proves these scalar expressions
agree with the extracted guards and composes them with endpoint and allocation
bounds, for arbitrary inputs (including arbitrary upper RV64 register bits).
Required CI checks kernel contracts and axioms, both units' verification and
encoding, target selection, and ARM64/RV64 ELF symbols. Other targets retain
the Oak fallback. The solver cache includes both units. This closes a scalar
realization step, not general instruction decoding, ABI/linker correctness,
the Go verifier's implementation, or whole-checker compiled soundness.

`Oak.LRATRV64Bytes` additionally decodes and executes the exact uncompressed
RV64 bodies for both guards. The result register is exactly zero or one for
arbitrary initial registers, and acceptance implies the existing mathematical
bounds. Return clears bit zero of `ra`; all nonzero registers outside the
body's argument/scratch writes are preserved. The proof uses Oak's internal
register, comparison and JALR semantics, with a fail-closed decoder for shifts,
LUI and ADDIW, and requires a final RET with no trailing words.

The required native Lean test binds both bodies to production encoder output
and ELF symbol bytes for explicit `generic_rv64+m` (without C compression).
It checks truncated/corrupt returns and semantic counterexamples for changed
threshold, comparison, and normalization instructions.

`Oak.LRATRV64Compressed` extends the same guarantees to default hosted RV64.
Its independent mixed-width decoder handles the emitted C.SLLI, C.SRLI,
C.ADDIW and C.JR ra encodings alongside 32-bit words. Execution advances the
PC by the actual two or four bytes and requires one final return without
trailing instructions. Both guard bodies have exact zero/one result, bounds,
return and register-preservation proofs for arbitrary register inputs. The
required byte contract now checks both the explicit non-C configuration and
the default hosted ELF symbols, including malformed/truncated returns,
trailing instructions, reserved compressed encodings, and semantic mutations.

`Oak.LRATARM64Bytes` covers both emitted ARM64 guard bodies in the no-fault
scalar projection. The independent decoder admits the exact 32-bit CMP/SUB,
CSET alias, AND, MOVN/MOVZ and terminal RET X30 forms. Existing W-register
semantics establish zero-extension of writes and unrestricted upper input
bits; existing subtraction flags supply the unsigned comparison semantics.
The proofs establish exact zero/one results, mathematical bounds, return to
X30, preservation of SP, and preservation of non-clobbered registers. Tests
bind both bodies to production encoder and ELF symbol bytes, check endpoint
and threshold mutations, and refuse truncated/trailing bytes, altered returns,
64-bit comparisons and shifted subtraction outside the proved subset.

`Oak.LRATNativeRefinement` provides caller-facing contracts for ARM64 and both
RV64 encodings. The returned register equals the extracted production guard's
Boolean result encoded as zero or one, for every fuel and arbitrary upper
input bits. Acceptance is equivalent in both directions, so rejection is
preserved too. Native acceptance transfers the existing exact endpoint,
interior-index, and positive, non-wrapping allocation arithmetic guarantees.
The required native test builds and audits all eighteen refinement theorems.
These contracts do not yet establish compiled call-site argument placement,
linkage, memory operations, allocation success, or whole-checker soundness.

`Oak.LRATRV64GuardCalls` composes decoded AUIPC/JALR calls with both RV64
guard encodings. Calls preserve the incoming argument registers, return the
extracted guard's Boolean result, and return to the call continuation (with
JALR's low-bit clearing). The native test links the production preflight
prefix and checks all five guard calls in its header/record functions for
each encoding: instruction shape, link register, target address, and exact
destination body bytes. Argument-producing loads, caller control flow and
memory/fetch/trap semantics remain separate obligations.

`Oak.LRATARM64GuardCalls` supplies the corresponding ordinary BL composition:
argument registers retain their low-word inputs, X30 receives PC+4, the guard
returns the extracted Boolean result to that continuation, and SP is
preserved. The required test binds all five ARM64 preflight guard calls to
linked instruction words, target addresses, and exact guard body bytes. B,
BR and BLR are refused by this direct-call decoder. Both ISA tests share the
same production-prefix extraction and ELF symbol reader. This is a no-fault
scalar call-transfer contract; argument-producing loads, whole-caller control
flow, and full architectural execution remain open. No additional native
axiom allowances are introduced.

`Oak.LRATARM64HeaderLoads` extends the three header allocation checks across
the adjacent `LDR W0,[X19,Wm,UXTW #2]` and BL instructions. It reuses the total
little-endian byte-memory model, admits only the emitted load form, and rejects
address-space wrapping. Given a header representation, the live base register,
an in-range index and a non-wrapping array extent, the composed execution
returns the extracted allocation predicate of that header element, preserves
SP, and returns eight bytes past the load. Linked ELF tests bind each load
and call, pin the observed index constants 1/5/6, and exercise byte order,
high-bit rejection, malformed load fields and wrapping addresses. These are
conditional load/call proofs: establishing the memory representation, base and
index through earlier instructions, branch decisions, permissions and faults
remains open. No axiom allowlist additions are required.

`Oak.LRATRV64HeaderLoads` covers the corresponding three RV64 allocation
argument loads for both guard encodings. It decodes the emitted zero-offset
LW into a0, performs its 32-to-64-bit sign extension, and decodes the following
ADDI s2,t0,0 through the existing ISA model. The composed guard computes the
extracted predicate of the supplied header element and returns sixteen bytes
past the load (with JALR low-bit clearing). `Oak.LRATHeaderMemory` now holds
the shared little-endian representation used by both architectures. Linked
ELF checks pin the adjacent LW, move, and call pair; tests cover sign extension,
byte order, wrong width/displacement/destination and wrapping addresses. The
source element's computed address, header representation and bounds are
explicit premises: earlier address formation and branches are still unproved.
No axiom allowlist additions are required.

`Oak.LRATARM64RecordLoads` covers the record caller's fits argument
sequence: LDR W1 from the represented record, MOV W0,#8, MOV W2,W20,
then BL and the pinned guard. Under explicit live-base, index=3, length,
in-range access and non-wrapping extent premises, it returns exactly the
extracted `lrat_fits(8,record[3],len(record))` Boolean, preserves SP, and
returns sixteen bytes past the load. Linked ELF tests pin all three argument
instructions and instantiate the refinement with the actual call word.
Boundary cases cover exact fit, excess count, short length and high-bit
counts; mutations of the load fields and both moves, plus address wrapping,
are rejected. Earlier index/length setup and branch decisions remain open,
as do the ARM64 header fits arguments and RV64 fits arguments. This uses
the same no-fault scalar projection and adds no axiom allowances.

The native guard axiom audit now parses complete multiline reports. Lean's
`bv_decide` in the pinned toolchain checks LRAT certificates through native
evaluation; its generated axioms are explicitly enumerated alongside the
three standard Lean axioms. This trusts Lean's native evaluation/compiler
path and is not kernel-only certificate reduction. Previously the audit
missed wrapped entries; regression tests now reject hidden `sorryAx`, unknown
native dependencies, and truncated reports. No wildcard native-axiom allowance
is used.

Both ARM64 and RV64 guard byte execution are now covered in their internal
models. Instruction fetch, alignment, translation, traps, the full Sail
execution bridge, and whole-checker machine soundness remain open. No runtime
selection changes.

This establishes expected-formula soundness for the extracted binding gate
and word checker. Extraction correctness, allocation/FFI semantics, and
compiled ARM64/RV64 executables remain separate obligations.

At the clause
boundary, `Oak.TseitinCNF` proves that the exact signed-literal lists for raw
AND, OR, XOR, and ITE gate records characterize those gates. It composes any
supplied list with a supplied non-settled final clause and proves the same
model characterization for its exact 1-based initial RUP database.
`Oak.CNFBuilderTrace` checks a supplied production-shaped shared-allocation
event list and proves that acceptance gives contiguous unique input/gate
allocation, exact edge/op decoding, backward-only operands, and
`WellFormedSequence`. `Oak.CNFFinalObligation` gives the four total outcomes
for decoded roots and proves exact trap order, claim-negation polarity, and the
pending clause's counterexample semantics. `Oak.CNFTermRoot` proves that a
supplied normalized one-bit Boolean term/root `Encodes` relation preserves
evaluation under those gate equations, and composes it through the pending
counterexample database. At runtime,
`validateCNFObligation` memo-replays the supplied trap terms in slice order and
the claim before every successful return and independently checks the
producer's outcome and filtered edge list. The pending `validateCNFTrace` pass
also requires an exact gate-record/unique-table-memo bijection while streaming
the builder's exact raw clauses and final edge-to-literal conversion before
DIMACS export; settled outcomes run the gate/memo check separately. Structural
violations or mismatches within the checked snapshots refuse. `lowerTheorem`
funnels its final one-bit and aggregate-tag-hypothesis wrapping through
`assembleTheoremRoots`; structural and semantic tests pin supplied
lowering-encounter order, path polarity, inline-call placement, and counted-loop
multiplicity. This is not yet a Go-to-Lean implementation refinement and does
not prove actual Go terms satisfy `CNFTermRoot.Encodes`, correct fold or
bit-blaster operation selection, term-memo semantics, trap/claim term-list
provenance or source ordering, or DIMACS correspondence.

Statuses never mix: a theorem is not "verified"; it is `decided` by the
exhaustive decider, or `proved` by Lean, or `open`. Properties run by
`oak test` (`110-testing.md`) remain `tested`, a fifth and weaker status,
and a theorem is not one — though a theorem may be called from one.

The order is exhaustive first when the domain fits (a concrete count is
the plainest evidence), then the bit-level decider, then Lean — except
that a body with a counted loop, in the theorem or in a function it names,
goes to the bit level first, where the unrolled loop is one term, and falls
back to enumeration when the bit level does not apply (a 64-step product
evaluated 65536 times is the interpreter's costly case; the bit level
settles it in milliseconds). With the Oak solver (§3 below) the exhaustive
rung runs in the solver too: the theorem is lowered to terms, the domain
sized from the parameters' types, and every assignment evaluated in the
interpreter's order (parameters in declaration order, values ascending,
the last parameter fastest), the row reading `all N cases; enumerated in
Oak` with the Go interpreter's enumeration as the cross-check. The finite
rung admits a refined value when its predicate evaluates to true. A predicate
evaluation error leaves membership undecided. A universal theorem over an
empty domain holds in zero cases. An empty parameter or record field makes
the whole product empty, including when an earlier factor exceeds the case
budget. The standalone source parser currently declines a type declaration
with a `where` predicate (reason 378). The checked frontend retains the
predicate for enumeration and bit-level lowering. The Oak solver bounds every aggregate
cardinality by its unsigned 32-bit case budget and decodes record fields in
mixed radix. `Oak.SolverDomain` proves the sum and product checks extracted
from the solver and the arithmetic used to split a record rank. Package state
is an additional input to a theorem that accesses it (95-extraction.md §3).
The finite interpreter enumerates explicit parameters and can read fixed
globals. Access to mutable package storage or a host measurement leaves
that evaluation open. A top-level span over a list literal is mutable
package storage, though no statement assigns the global: the literal is
static storage (`90-backend.md` §6a), and every function the span is
handed to may store through it. The Lean statement takes the incoming package state
as parameters and checks the Boolean result of a state update. A theorem
outside the lowering's subset keeps the interpreter. Direction
(§6): the extent facts (`50-borrowing.md`) decide a linear fragment inside
the checker and are the next `decided` rung.

## 4. `oak prove`

```text
oak prove [--lean out.lean [--check [--lean-binary lean]]] [--cases N] [--solver oak|go|sat|self|wasm] [--solver-module file] [--cnf dir] [--conflicts N] [--timeout D] [dir|file.oak]
```

type-checks the package (a directory through the module loader, with its
test files as §4.2 says, or one source file), runs the ladder over its
theorems in source order, and
prints one line per theorem — status, name, detail — and a summary. The
exit status is 0 when every theorem is `decided` or `proved`, 1 when any
is `refuted` or `open`, 2 on usage or compilation errors. With `--lean`,
the Lean projection of the theorems and of every function they call is
written to the named file (§5); a theorem the extractor cannot state (a
recursive callee, a construct outside its subset) stays open with the
extractor's reason and the projection carries the rest. With `--check`,
the named Lean executable (`lean` by default) reads the written projection
and an appended `#print axioms` query for each open theorem over standard
input. A row becomes `proved` only when Lean reports its declaration's
permitted axiom dependencies (§5). A missing report, an extra assumption,
or an error in the statement leaves that row open. An error outside the
statements and queries leaves every open row open.
`--cases` bounds the exhaustive decider.
`--timeout D` bounds the command's running time by the duration `D` (`30s`,
`5m`). The limit decides nothing: when it expires the command stops where
it stands, as on a signal (`115-tooling.md` §1, "Signals"), the solver and
every other program it started end with it, one line on standard error
says that there was no verdict within `D`, and the exit status is 124, the
status `timeout(1)` gives a command it had to stop. No row is printed for
a theorem the limit left undecided, and none becomes `open` because of
it. The same holds for SIGINT and SIGTERM, with the statuses 130 and 143.

The package is checked and its theorems are evaluated under the data model
of the host target (`90-backend.md` §2a): the one `oak build` uses when it
names no target, and the one the compiled witness is built for. An integer
with no type from its context is an `int` (`25-type-inference.md` §3a). In
the exhaustive rung its arithmetic wraps at that target's `int` width, and
a binding inferred from it holds an `int` of that width: after
`x := 2147483647`, `x + 1 > x` is `refuted`, as it is false in the built
program. A literal that the `int` of the target does not hold and that no
context types is refused where the package is checked (`OAK-T1501`,
`25-type-inference.md` §3a), so no theorem is asked about `x := 2147483648`
or `x := c ? 2147483648 | 1`; until 2026-12-03 the checker accepted both,
every lane that built them stored the binding wrapped, and the rung refuted
`x > 0` for it. The bit-level rungs take fixed-width scalars only, so a body
with such an integer stays with the exhaustive rung or is `open`.

`--solver wasm` runs Oak's bit-level workers in a WASI Preview 1 module.
It uses the Oak solver's theorem stream, variable orders and verdict
reconciliation. The host type-checks the package, runs compiled witnesses
when requested and replays decisions with `--cross go`. The release tests
run this mode with Node 24.22.3 and the `solver.wasm` beside the compiler.
`--solver-module file` selects another build.

`--solver sat` runs the Go ladder and then the **certificate rung** over
every bit-level obligation: the problem table goes to the **clause engine
written in Oak** (`prove/solver/cnf.oak`), whose clauses go, in the same
process, to the **SAT solver written in Oak** (`prove/solver/sat.oak`,
inside the compiled solver binary) — a
conflict-driven clause-learning solver in the strict profile over one
caller-owned word arena: at load, repeated literals dropped and
tautologies skipped, then bounded variable elimination (a variable with
at most ten occurrences on each side whose non-tautological resolvents
are no more than the clauses they replace and at most twenty-four
literals is resolved away; each resolvent is an LRAT addition with its
two parents as hints. Before deleting the parents, the solver reserves
space for every positive parent on the reconstruction stack. Reconstruction
starts the variable false and flips it if a saved parent requires it) —
the Tseitin gate variables are what this removes; two watched
literals per clause (the watch nodes
fixed at `2c` and `2c+1`, so a watch moves without allocation), first-UIP
learning with VSIDS activity and phase saving, the learned clause
minimized (a literal whose reason's other literals are in the clause,
removed by it, or at level zero is implied by the rest and dropped, its
reason joining the replay), Luby restarts, every learned clause written
as an LRAT line as it is learned with its reasons in trail order as the
hints — the level-zero antecedent chain, the replayed reasons, the
conflict clause last — the learned clauses reduced at a restart once they
outnumber a growing limit or the store is three quarters full (unlocked
clauses longer than two literals below the mean clause activity, one
deletion line, the store compacted in place and the watch lists rebuilt),
bounded by a conflict budget and the store's capacity — or, when `OAK_SAT_SOLVER` names one, to an external
solver invoked directly (`--lrat --no-binary`, an explicit argument list,
a temporary directory, a timeout); a named solver that is not found skips
the rung and the summary says so. Either way the solver is untrusted. A
row the ladder decided or refuted is cross-checked — `the certificate rung
agrees` — and a disagreement makes the row `open` naming both readings, as
the Oak-solver cross-check does. A row the ladder left open at its node
budget becomes `decided` when the certificate is accepted by both
checkers, or `refuted` when the clause engine confirms the solver's model.
A verdict without an accepted certificate, and a model the clause engine
does not confirm, change nothing and are reported as such: the solver is
untrusted, the checkers settle the row. An invariant candidate's summary
row is read through its generated base and step obligations, since the
predicate alone is not a theorem over every state. `--conflicts N` is the
conflicts the solver written in Oak may spend on one obligation, on the
Go-driven rung and inside `--solver self` alike; by default the budget
scales with the obligation — 200,000 or 100 per clause, whichever is
larger (`sat_conflicts`), so a 6,442-clause extents row that needs 562,050
conflicts closes in the corpus while the one needing 1.4 million gives up
cheaply — and `--conflicts N` sets a flat budget instead; a row past the
budget keeps the ladder's verdict and says the rung gave no verdict. The solver written in Oak hands its certificate over as the word record it
kept while learning, not as text: the checker written in Oak checks the
record in the solver's process and the Go checker reads the same words.
Both paths bind the record to the independently retained formula before
accepting it: `lrat_matches_formula` compares it with the original CNF
region in Oak, and `prove.CheckLRATWordsAgainst` compares it with the
emitted DIMACS formula in Go. Variable count, clause count, and every
ordered clause word must match; allocation hints are not formula identity.
The framing checks reject truncation, trailing words, and wrapping lengths.
A proof for a different embedded formula does not count, even when its
dimensions match. The word certificate is neither printed nor parsed on
the way; an external solver's certificate is text, checked as before.
`Oak.LRATFormulaBinding` models this identity gate. The concrete composition
in `Oak.LRATFormulaBinding.production_bound_record_sound` (module
`Oak.LRATBoundSoundness`) connects exact
formula identity to `production_record_sound`: an accepted production record
refutes the independently supplied, successfully decoded expected CNF. Its
natural-cursor decoder checks array bounds, each length-prefixed clause, and
exact consumption of the declared initial region. The theorem assumes neither
an abstract RUP derivation nor an arbitrary shared decoder. Successful expected
CNF decoding is an explicit hypothesis; deriving it from a source-to-CNF emitter
remains separate.
The 69-case raw-word corpus runs through the production Go predicate, the
compiled Oak predicate and acceptance wrapper, and kernel-replayed Lean
examples in formal CI. The dedicated LRAT job also pins the concrete composition
contract, tests malformed decoder boundaries, and rejects proof holes. The
stronger `Oak.LRATChecker.production_bound_record_sound` theorem described above
uses the extracted production identity loop directly and derives initial-decoder
locality from successful checking, without an expected-decoding hypothesis.
`Oak.LRATChecker.production_bound_cnf_sound` additionally concludes successful
bounded decoding of that expected CNF. The universal acceptance-refinement
theorem `Oak.LRATFormulaBinding.production_binding_refines_model` (module
`Oak.LRATBindingModel`) now connects the extracted identity gate to the complete
list predicate: successful execution implies both framing checks, the formula-only
input requirement, all identity fields, and exact ordered payload equality. It
requires both array lengths to fit UInt32 view lengths; it does not assume a
solver verdict or clause validity. The dedicated CI contract rejects proof holes
and pins fuel exhaustion, empty payloads, and mismatch refusal. The reverse
theorem `model_binding_accepted` proves completeness when fuel
is greater than the formula payload length (`formula.size - 8`). Its loop
lemma accounts for each payload word and the final guard without UInt32
wraparound. `production_binding_iff_model` combines both directions under
the same representable-array bounds; CI pins that contract and rejects
transitive proof holes. The stronger direct checker theorem does not depend
on this list model. Source-to-CNF correctness and native compilation of the checker remain
separate proof obligations.
`--cnf dir` writes every bit-level
obligation's clauses as DIMACS (`name.cnf`) for any solver or checker to
read. A directory that cannot be made, and a file of clauses that cannot
be written in it, end the command with one line on standard error and
exit status 2, before any row is printed, as a projection of `--lean`
that cannot be written does; the command used to print the error on
standard output and exit with the status of its theorems. `--solver self`
writes no clauses, and `--cnf` with it is a usage error (exit status 2,
`--cnf is not supported with --solver self`), as `--json` and `--require
certificate` are; it used to be taken and ignored. The clause
engine agrees with the diagram engine input for input over
the corpus (`prove/lrat_test.go`), the two checkers accept and refuse the
same certificates (`lrat_twin_test.go`), and the solver written in Oak
agrees with brute force over random 3-SAT and refutes the pigeonhole
formulas with certificates both checkers accept (`sat_oak_test.go`). No
Go is on the path from the problem table to the certificate: the clause
engine, the solver, the second checker, and the shell are Oak programs;
the Go clause engine and the Go checker are the twins, the row saying
`lowered to clauses in Oak, checked in Go and in Oak; the Go clause
engine agrees`. An external solver named by `OAK_SAT_SOLVER` takes the Go
engine's clauses.

The cross-engine agreement check in `--solver sat` (also used by
`--solver self --cross go`) compares the exact ordered formula after decoding,
including literal order and multiplicity. Equal dimensions do not establish
agreement. When the formulas differ, the Go formula is solved independently:
UNSAT needs a certificate accepted by both checkers with matching step counts;
SAT needs a model satisfying that formula. A solver error, unknown verdict,
invalid certificate/model, or checker disagreement gives no new rung verdict
and preserves the prior ladder result. Conflicting checked verdicts make the
row `open`. A recognized constant fold can supply the Go result without
invoking the solver. The standalone `--solver self --cross none` path does not
run this Go cross-check.

`Oak.ClauseAgreement` models the finite evidence-comparison policy and proves
that agreement on UNSAT, given sound evidence for the independent expected
database, entails that database's unsatisfiability. Formal CI kernel-replays
25 production decisions, including unknown and invalid kinds. Fault-injection
tests exercise the real driver with same-sized formula substitutions,
unjustified answers, checker failures, and valid conflicting evidence; a
separate integration runs the fallback through the real Oak solver/checker.
The policy theorem and these tests do not universally refine the driver,
either checker, constant folding, or source-to-CNF translation.

SAT model admission is also independent of the solver's mutable state.
`prove/solver/model.oak` checks the retained original formula in SAT mode,
CNF mode, and the self-hosted certificate rung. It requires exact proof-free
word framing, the declared number of clauses, complete consumption of the
formula, in-range literals, and exactly one valid value (`1` false or `2`
true) for every declared variable. Every clause must contain a true literal;
all remaining literals are still validated after one is found. Unassigned,
eliminated, and invalid assignment values are refused, including on unused
variables. Empty formulas are satisfiable; an empty clause is not. Allocation
hints are ignored by this read-only, allocation-free checker. A rejected SAT
answer is reported as unknown by the drivers and supplies no new shell
verdict; source-term confirmation remains required for a counterexample.

`Oak.SATModelExtracted` is the compiler's extraction of this complete checker,
with drift detection and formal-CI kernel replay against compiled Oak on 514
raw formula/model pairs. `Oak.SATModel` proves the extracted scalar predicates
and the clause-list model's composition into `Oak.RupCheck.Models`, including
incompatibility with an accepted refutation of the same database.
`Oak.SATModelSoundness.production_model_sound` follows the actual extracted
assignment, literal, and clause loops by induction on their execution fuel.
For representable UInt32 view lengths, successful execution derives valid
assignment values, proof-free framing, exact independent natural-offset
clause decoding, complete formula consumption, and a model of the decoded
database. No decoder/scan correspondence or solver correctness premise is
supplied. `production_model_not_rup` composes this result with RUP soundness:
the same decoded formula cannot also have an accepted refutation. The
formal CI contract checks these theorem signatures and rejects `sorryAx`.
The dedicated **SAT model soundness** CI job kernel-checks the full proof
and runs `TestOakSATModelSoundnessLean`, all 514 Oak/Lean comparisons, and
forged-solver rejection independently of the rest of the formal build.
This closes the framing/scan-loop soundness obligation for the extracted
UInt32/Array checker; the finite corpus is additional implementation evidence.
Extraction, native memory safety, compilation, and source lowering remain
separate obligations.
Tests also replace the untrusted solver with one that fabricates SAT and
confirm rejection in both drivers and the self-hosted shell without a Go
cross-check. These checks do not prove source-to-CNF lowering or either
machine-code backend.

`oak build` checks theorems like any declaration and does not run the
ladder; a theorem is never a build error for being open.

Before bit blasting, the Go term lowering skips a memory write when its
32-bit index is provably disjoint from the read. In addition to modular
linear congruences, it uses inclusive unsigned intervals derived from known
bits, non-wrapping addition/subtraction, and conditional joins. Width
adaptation retains an interval only when it fits; uncertain wraparound
falls back to known bits or the full word. The analysis is memoized per
read and does not infer bounds from a span length or a guard. Existing
local-array owners keep separate buffers distinct; derived views retain
their owner's root and offset, so overlapping slices still alias.
`Oak.IndexBounds` proves the interval arithmetic and guarded-write removal
laws. Exhaustive small-word evaluation, word-boundary cases, and ARM64/RV64
verifier fixtures check the Go implementation; the laws are not a formal
refinement of that implementation. This optimization does not change the
standalone Oak lowering or the certificate acceptance rules.

When the right operand of `&&` or `||` depends on a symbolic guard,
a called function can update its own locals, an element at any index
included (`out.x[n] = v` in a copy of a register file), and run counted
loops with concrete iteration bounds. A trap in the call is an obligation
only for inputs that reach it. The Go lowering declines a guarded store
into the callee's parameters, a package cell or span memory
(`asm/verify.go` `calleeLocalPlace`). The source solver declines a guarded
write through a borrowed span, including a span forwarded by another
function.
The Go verifier also requires each loop test to fold before taking
the next iteration under a symbolic guard.

The bit-level rung is decided by the solver written in Oak
(`prove/solver/bdd.oak`, §7) by default: a theorem the exhaustive decider
does not reach is lowered to the decider's terms and serialized under
every variable order that applies as a word table — and the law file's
source bytes go along, once per run. The lexer and parser written in Oak
(`prove/solver/tree.oak`) read them into the raw parse tree (identifiers,
operators, and type names as strings, nothing resolved; a float literal as
both patterns, each its exact value rounded once, ties to even, as the
checker reads it, `decimal_float_big`, declining only a decimal literal of
more than 250 significant digits or a hexadecimal one of more than 53
significant bits; the same grammar
as the Go front end over the law-file subset, run as a frame stack; a
top-level declaration outside that subset, a generic one for instance, is
skipped with its reason and the parse goes on at the next declaration, so
a theorem skipped itself is `open` with `outside the Oak parser's subset
(reason N)`, one that names a skipped declaration is declined by the
serializer, and the others are lowered as usual, `px_recover`; its
tables grow with the file: the default capacities, 65,536 tokens among
them, times one more for each further 128 KiB of source,
`par_layout_for`), the
serializer written in Oak (`prove/solver/syntax.oak`) resolves, types,
and lays out that tree into the syntax table of the lowering written in
Oak when the theorem is in that lowering's subset (integers, Bool, floats
as their
IEEE patterns, records of them, fixed arrays, and sum types as
parameters, locals, arguments, and results; the arithmetic, bitwise,
shift, comparison, and Boolean operators; the saturating and trapping
forms of the checked arithmetic family below 64-bit products; conversions,
the saturating row between integers among them; the scalar
instruction functions; the total float operations, comparisons,
classifiers, `total_order`, `min`, and `max`, and the operation terms —
`+ - * /`, `sqrt`, `fma`, `min_num`/`max_num`, `floor`, `ceil`, `trunc`,
`round`, `round_even`, `f32(x)`/`f64(x)`, the `_round_`, `_trunc_`, and
`_saturating_` rows — as uninterpreted values
the solver keys by operation and operand bits (kind 6 of the problem
table), folded to their IEEE value over known operand bits exactly as the
Go constructor folds them, and in a theorem with a fresh leaf for the
NaN of each application (section 3; the leaves are reserved in a second
pass of the lowering); conditionals; matches over
sum types and scalars with variant, literal, wildcard, and binding
patterns, in value and statement position; variant construction; counted
loops, including unsigned counters that step by one toward an unchanged
bound under a strict comparison (the only statement in the body must be
the counter update); field and element reads and stores, an element at a
data-dependent index included; record and array literals; calls to
program functions; views of local arrays (`view(&a)`, an alias of the
array's leaves, passed to `[]T` parameters and read by element, `len`
their constant length; a store through a view is outside), and the
`is_valid_utf8` builtin as the UTF-8 acceptance automaton over the
view's bytes; and named constants: a global declared with an integer type
of up to 64 bits or `Bool`, whose initializer is a literal (an integer, a
negated integer, `true` or `false`) and which no statement assigns,
index-assigns, or borrows, is read as its literal at the declared type,
the table `T(v)` writes (`syntax.oak` `sr_constant`, `asm/syntax.go`
`constant`; any other global stays outside the subset) — a parameter of a
sum type decided under the hypothesis that every tag names a variant);
the lowering
(`prove/solver/lower.oak`) builds the terms itself under each
of the three variable orders, runs the witness pass on them (the boundary
values of the parameters the terms mention, the first two crossed, then
256 inputs of a fixed xorshift sequence; an input that falsifies the
claim or fires a trap obligation settles the theorem before any diagram
is built, and is reported as the counterexample through the leaf names
the serializer sorted), and its verdict is preferred whenever it decides;
a theorem the parser, serializer, or lowering declines takes the Go
decider's witness pass instead. The Go serializer (`asm/syntax.go`) is
kept as the cross-check: `TestOakSyntaxAgrees` compares the table the Oak
parser and serializer build from source with the Go parser's and
serializer's, word for word, over the corpus (`OAK_SOLVER_TRACE=1`
prints every verdict line the solver processes, reasons included). The
solver and its driver are one fixed Oak program, built once through the
backend and kept, and the pending theorems of a run are streamed to it on
standard input, one process per order at the same time, each theorem
taking the first verdict within the budget (the race the Go decider runs
across goroutines, run across processes). Settled jobs publish a per-theorem
cancellation byte. Losing workers skip that job or stop at a polling
point while checking the problem, blasting terms or examining roots. A
worker that observes cancellation continues the batch without emitting a
verdict for that job. Output is flushed after each theorem.
Cancellation selects no new evidence and preserves the Oak-lowering
preference and all admission checks. Standalone multi-order races preserve
their BDD stacks across 4,096-transition quanta; a bounded per-term result
tape reconstructs the bit-vector scaffold without publishing partial bits
([design, limits, and measurements](../notes/selfhost-scheduling-2026-10.md)).
A refuted theorem's counterexample is the path the solver
walks to the failing root, read back through the parameter bits. With
`--cross go` (the default) the Go decider replays the winning order and
must reach the same verdict with the same number of nodes, which the row
records as `the Go decider agrees`; a difference makes the row `open`
naming both. For a theorem the Oak lowering decided the row says `lowered and
decided in Oak`, and the Go lowering and decider must reach the same
verdict (`the Go lowering and decider agree`; the node counts are each
lowering's own). `--solver go` keeps the bit-level rung with the Go decider
alone; `--cross none` skips proof-decision comparison, never source validation.
Every mode first passes the Go compiler frontend’s syntax, type, borrowing,
and discipline gates. Go frontend validation is a current dependency; a
complete checked-source validator in Oak remains follow-on work. Invalid
source returns exit status 2 before any solver runs, theorem row prints, or
Lean/witness output is produced. `--solver self` runs
the proof ladder written in Oak (`prove/solver/shell.oak`): after frontend
validation, the solver program reads a private unchanged snapshot of the
validated law file, parses it, and decides every theorem it declares
in source order by the same ladder — the exhaustive rung when the domains
fit the bound and the body has no loop, else the witness pass and the
three variable orders raced in one process, then the **certificate rung
in the same process** (`prove/solver/certify.oak`: the problem table the
Oak lowering built goes to the clause engine, the solver records its
steps as words beside the clauses instead of printing them, and the
checker written in Oak reads the record) — and prints the rows in the
command's format, a decided row carrying `an LRAT certificate of N steps,
lowered to clauses in Oak and checked in Oak`, a row the diagram left
over its budget decided or refuted by the certificate alone (two of
`extents_lean.oak`'s rows are), and a row
whose diagram and certificate disagree left `open` naming it. With
`--cross none`, no Go proof decision or fallback runs; the frontend validity
check does not decide theorems. With `--cross go` the Go ladder reuses the
successfully checked model of the same source snapshot, its own certificate
rung following the diagram as the shell's does, and every row's status must agree (`the Go ladder
agrees on N of N rows`; `TestOakShellAgrees` requires it over the corpus,
`TestOakShellCertificates` the certificate rows). Beside the corpus, the shell is held to the interpreter on the model differential's generated bodies (`94-assembler.md`, "The model differential"). `asm`'s `TestModelDifferentialDump` writes each body the checker admits as a law file with the interpreter's outcome on its input rows (`OAK_MODEL_DIFF_DUMP=<dir>`): every row is a true theorem and its false twin, a float read through its bits and a NaN through `is_nan`, and a row where the interpreter traps is a theorem of its own. `TestOakShellAgreesWithTheInterpreterOnModelBodies` runs `--solver self --cross none` over the directory and fails on a true row refuted, or a false twin or a trapping row decided; an open row is counted by reason. The shell parses, types and lowers each body itself, so it meets none of the fixes made to the Go model. Its first run over 13,499 bodies and 354,650 rows found 1,318 rows settled against the interpreter, in two classes: a literal-only float intrinsic read at `f32`, and an `f32` argument beside an `f64` not widened (both fixed by #1262). With `--lean out.lean`
the shell writes the Lean projection too (`prove/solver/lean.oak`: the
theorems, the functions they reach, the record and sum types those
mention, and the named constants they read (`def NAME : T := term`
after the types, as `codegen/lean` writes a constant with a literal
initializer; `emit_constants`), rendered to the text of §5 from the raw
parse tree, the expression types the Go extractor reads from the checker
taken from the serializer's run over each function), and with `--cross
go` the Go
extractor's projection must match it byte for byte (`the Lean projection
agrees with the Go extractor`; `TestOakShellAgrees` and
`TestOakLeanAgrees` require it over the corpus, the Lean files
included). Adding `--check` runs the selected Lean executable and applies
the per-statement evidence rules in §5 to the shell's open rows. With either
cross mode the checker verifies the saved bytes against the checked source's
extraction. With `--cross go` the decision comparison uses the original
Oak verdicts before any Lean promotion.

The protocol invariants and liveness of §2a and §2b run in the shell as well (`prove/solver/explore.oak`): the obligations of every
invariant candidate and a probe function per protocol are generated as
source text appended to the file and parsed again, the candidate's row is
folded from the obligations' verdicts, and the reachable states are
explored by lowering the probe to terms once and evaluating it on
concrete states and steps — no interpreter — with the fair-trap search of
§2b over the graph; `spec/oak/machines.oak` states the machines the Go
prover's tests use, every row's status the Go ladder's. The compiled
witness runs from the shell too (`prove/solver/witness.oak`): with
`--witness` the shell appends the generated obligations and a fresh driver
for the enumerable domains to the original file, has the compiler build
that file with `oak build --generated --entry` (the file spells the
generated names, so it is built as a file `oak` wrote, `83-modules.md`
§7), runs the binary through `posix_spawn`, and folds
the exit status into the rows (`witnessed in the compiled program`, the
failing theorem refuted, the skips named), so the compiler is the only
Go on that path. The guard-exclusivity theorems of `112-protocols.md` §1
are generated and folded into their advisory rows the same way. Every
row the Go command prints, the shell prints.
The Go checker records which declarations the generator emitted. The Oak
shell records the byte ranges of the generated obligations and guard pairs.
A source cannot declare a theorem under such a name: the sequence `__` is
reserved, in a file given alone as in a package (`83-modules.md` §7,
`OAK-M0108`). The provers do not rest on that. A row is an obligation's by
that record and never by its name, and a generated name that a declaration
has taken is a compilation error.
The compiled witness and certificate rungs check the base and step
obligations of a protocol invariant. Its predicate can legitimately fail on
an unreachable state.
`TestOakSolverAgrees` runs the default over the whole law corpus.

`--witness` evaluates every decided theorem in the compiled program as
well, whichever decider settled it. A generated process entry loops over
the parameter domains (u8, u16, i8, i16, `Bool`,
payload-free sum types and a protocol's state type, their product within
`--cases`) through the width-conversion rows, calls each theorem, and exits
with the one-based index of the first failing theorem or zero when all pass.
Source calls to the original `main` continue to run its body, including
calls made indirectly from a theorem. Each driver covers at most 255 theorems so every index fits a process exit
status. A successful prefix gains `witnessed in the compiled program`. The
first failing row becomes `refuted`, and a fresh driver checks the remaining
rows. A signal or an out-of-range exit code fails the witness run. This
records the differential witness of `85-discipline.md` per theorem. A theorem whose parameters the
driver cannot enumerate, or whose domain exceeds the bound, is left to the
decider's verdict and named in the summary.

### 4.1 What a theorem body may name (2026-09-17)

Two things a body could say left the bit-level decider with nothing to
work from, and a property had to be restated to get decided.

**A package-level constant.** `inset_fits: theorem (side: u32) {
inset_len(side, GAP) <= side }` came back open, "the body contains
identifier GAP (not a parameter)": the decider was given the program's
record and sum-type declarations but not its constants, so a name it
could have folded looked like a free variable of no finite type. It now
receives the same folded scalar constants the native backend reads as
immediate values (`compiler.ConstantGlobals`), and the theorem decides
with the node count of the literal spelling — the constant is gone by the
time the diagrams are built.

**A remainder.** The assembler verifier models general unsigned division as an
uninterpreted function of its operands (§8's thirty-first increment), which is what translation
validation wants: the same function stands on both sides, so `divmod` is
proven without a divider being blasted. A *theorem* over `%` had nothing
to reason from, and the solver said so — its counterexample "falsifies
only the abstraction of an uninterpreted operation; the claim holds at
it". The decider now assumes what the operands make true of the value:
with a non-zero divisor the remainder `a - q·b` is below `b`, and the
quotient is at most the dividend. Both hold of real division, so
assuming them cannot make a false claim decide, and they are what a range
claim needs — a cursor stepped modulo a catalog's length stays inside it.

The theorem decider computes unsigned byte division exactly, including a
variable divisor. Unsigned remainders by a constant power of two fold to
a mask at every width. Wider unsigned operations that use an opaque quotient
rely on these bounds and may exceed the node budget with two free operands.
Signed division by a constant power-of-two magnitude uses shifts with a
correction for rounding toward zero.

Pinned: `prove/theorem_constants_test.go` — a theorem naming a constant
and one over a remainder by a non-power-of-two both decide, and two false
claims about a remainder are still refuted with their counterexamples.

### 4.2 Theorems in test files

`oak prove <directory>` discharges the theorems the package's `*_test.oak`
files declare together with those of its other files. A directory that has
test files is the program `oak test` compiles (`110-testing.md`, "Entry
points and discovery"), read by the test runner's own loader: a module
package through the module loader with the root package's test files, a
bootstrap package as its files concatenated in name order. The two commands
therefore check one program, and a theorem in a test file names what a test
names: the package's private functions, the helpers the test files declare,
and `import(testing)`. A directory without test files loads through the
module loader as before. A single file is still checked alone: `oak prove
x_test.oak` does not see the package the file belongs to. It is the root
package of that one file, loaded as `oak build` and `oak vet` load it
(`115-tooling.md` §1), so it may import a package by path and declare
nested modules; it used to be compiled without the loader, and a file that
imported a package was refused in one line (`import: unsupported module
"host"`) where its directory was decided.

The rows, the summary and the exit status are §4's, so a refuted theorem in
a test file makes `oak prove <directory>` exit 1. A package whose test build
does not compile exits 2, as it does under `oak test`: the statements its
test files make cannot be checked, and leaving them out would report a
package as proved that is not.

The test host is not part of the proof. The reporting boundary of
`import(testing)` — `testing_fail_host`, `testing_discard` and the other
`c.extern` declarations of `stdlib/testing.oak` — has no definition outside
`oak test`. A theorem whose evaluation reaches it (a `test_check` that
fails, a `test_assume` that rejects, `testing_classify`) is `open` with the
reason, never `decided`: the exhaustive rung reports `evaluation failed at
x = 200: extern bindings require the native backend; the interpreter cannot
call foreign code`, and the bit-level rung `the body contains a call to
test_check whose body contains a call to testing_fail whose body contains a
call to testing_fail_host (a method, generic, foreign, or definition-less
function)`. A helper that never reaches the boundary, the choice tape
included (`test_byte` over the caller's bytes), evaluates like any function.

`--witness` compiles its driver from the package without its test files,
because the test build links only inside the test harness. The theorems the
other files declare are witnessed as before. A decided theorem that a test
file declares keeps the decider's verdict, and the `witness left to the
interpreter` line counts those rows (`decided rows of test-file theorems:
N`). A package that does not build without its test files has no driver,
and the line says so.

`oak test` does not discharge theorems. `oak test --list` shows them, and
every other run ends by naming how many the test files declare and that
`oak prove` checks them (`110-testing.md`, "Theorems in test files").

Pinned: `prove_test_files_test.go` — the false theorem of a test file is
refuted and fails the run under the default solver and the Go ladder, a
module package's test files are proved with its private functions and its
imports, the rows that need the test host are open under both solvers, and
every theorem `oak test --list` shows for `examples/testing` has a row.

### 4.3 The largest value the interpreter and the lowering build

Two parts of the prover build the zero value of a type whole. The
interpreter does, for a global or a local declared without a value
(`evaluator/zero.go`). The Go lowering of a theorem to the bit level does,
for such a local and for a variant of a sum, whose value carries the
payload of every variant beside its tag (`asm/verify.go`). Nothing else
the interpreter allocates is sized by a type: an array literal has the
elements the source wrote, and a copy has the elements of a value that
exists. The lowering builds two other values that a type sizes, and the
same bound holds them: a local it models as a span memory, when a copy, a
call or a result reads the whole of it (`materialized`, `localSpanValue`),
and an aggregate parameter of a theorem, whose leaves and union tag domains
are noted one by one (`bindAggregateParams`). Past the bound the lowering
declines the theorem before it allocates, a copy of a local of 2^25 bytes
with `reading a whole: a value of [33554432]u8 with more than 16777216
leaves` and such a parameter with `parameter a:` before the type and the
bound. A constant table (§3) has a bound of its own, 4096 elements
(`compiler.ProofConstantTables`): a longer array is not read by value, and
a theorem that reads it goes to the interpreter and to this bound.

A type is not bounded by the memory of the machine. `oak prove` on a
theorem that makes `Big.Not`, where `Big` has a variant with a payload of
2^64 bytes, held 22 GB after twelve seconds and did not finish; on a
program with a global of 2^60 bytes it held 15.9 GB after 49 seconds; and
the REPL did the same at the first expression typed after such a
declaration. Both parts therefore count before they build, and build no
zero value of more than

```text
16777216 leaves (2^24)
```

A leaf is a scalar the value holds: an integer, a float, a `Bool`, an
atomic cell, the tag of a sum. An array has its length times the leaves of
an element, where an element with no leaf counts for one, and a record the
leaves of its fields. The number is one
(`evaluator.ZeroValueLeaves`, `asm.zeroValueLeaves`, held equal by a test),
and each part counts what it builds, which differs in two places:

| | The interpreter | The lowering |
| --- | --- | --- |
| A sum | Its tag and the payload of its first variant: that is its zero value (`10-syntax.md` §2). | Its tag and the payload of every variant. |
| An array field of a record that the lowering models as a span memory (`declareSpanFields`) | Every element. | Nothing: the field is a memory, not leaves. |

Past the bound nothing is built. The interpreter's error says why: `the
zero value of [65536][65536][65536][65536]u8 has more than 16777216 scalar
elements, and the interpreter builds no value that large`.

- **A local in the interpreter** stops the evaluation with the error. A
  theorem whose evaluation reaches the declaration is `open`, with
  `evaluation failed at x = 0:` and that sentence; where the solver
  written in Oak enumerates the theorem and decides it, the row is still
  `open`, as `the Go interpreter disagrees with the Oak enumeration: Go
  open (…), Oak decided`.
- **A global in the interpreter** does not stop the program. The global is
  a name without a value: the error is what the name holds, and whatever
  reads the global fails with that sentence. A theorem that reads it is
  `open` and the other theorems of the package are decided, which is how
  the prover carries any package state it cannot quantify
  (`prove/environment.go`). The REPL evaluates the session's declarations
  again for each expression: it prints the error for an expression that
  uses the value and evaluates one that does not. A global whose
  initializer reads such a global is not carried: it stops `oak prove` for
  the package, with the sentence after `loading the program in the
  interpreter:` and exit status 2.
- **The lowering declines** the theorem, with the type and the bound as
  its reason (`a value of Big with more than 16777216 leaves`), as it
  declines any construct it does not lower. It does not decide: the other
  rungs are still tried, and the reason is in the row when none of them
  settles the theorem. The theorem above that makes `Big.Not` is
  `decided` by the exhaustive rung, since the interpreter's `Big.Not`
  carries no payload.

The number is sixteen times the largest value any program in this
repository makes (two buffers of 2^20 bytes, `benchmarks/http`). At the
bound one zero value costs the interpreter 0.4 GB and 0.13 seconds, and a
theorem that calls a function with such a local costs `oak prove` 5.7 GB
and 28 seconds; four times more is 23 GB (darwin/arm64, 2026-11-30). It
bounds the zero values the prover and the REPL build and is not a rule of
the language: a compiled program has values of any size its target lays
out (`90-backend.md` §6b).

Pinned: `evaluator/zero_bound_test.go`, `asm/zero_value_bound_test.go`, `asm/whole_read_bound_test.go`,
`prove_value_bound_cli_test.go` (the three programs above under the Go
ladder and the default solver, and the REPL), and the corpus cases
`post-review/d26-*`.

### 4.4 Storage declared without a value, in the interpreter

A declaration with a type and no initializer is zeroed storage
(`10-syntax.md` §2), and on a compiled lane every byte of it is zero. The
interpreter has no bytes. It makes the value that zeroed storage reads as,
from the type, in one routine (`evaluator.zeroValue`), and that routine is
the only place such storage gets a value: for a local and for a global, in
a session, in `oak test`'s model checker and in both provers.

| The type | Its zero value in the interpreter |
| --- | --- |
| An integer, a float of any format, `Bool`, `()` | 0, 0.0, `false`, the unit value. |
| A refinement | The zero of its base. The checker admits the declaration only where the predicate holds at zero (`20-types.md` §12.2). |
| An application of a generic refinement, `Under[41]` | The zero of the base of the instance the checker declared for it. A field `slot: Under[M]` of a generic record reaches the interpreter with its argument substituted, an application the program never wrote: the interpreter asks the checker which instance that is and what it refines (`object.Environment.RefinementInstanceBase`), and spells no instance name of its own. |
| A record, an instance of a generic record | The record of its fields' zero values. |
| A record type written in place, `x: { a: u8, b: u8 }`, and one declared as a composition, `Point3: type = Point2 & { z: i32 }` | The record of the fields, for a composition those of its operands in the order written: what a literal of the type makes. No compiled lane has a layout for either, and what one would lay out is not settled (`20-types.md` §3.2). |
| An owned array | Its length times the zero value of an element. |
| A sum type, an instance of a generic one | Its first variant, carrying the zero value of that variant's payload (`30-adts-patterns.md` §2): tag zero. |
| `Atomic[T]` | A new cell that holds zero. |
| A view `[]T`, a span `[*]T` | The empty window: no element, and `len` 0, which is what a compiled lane reads from the zeroed pair of a base and a length. |
| A vector of the `simd` library, the active extent, a scalable vector | Sixteen zero bytes under the type's kind: every lane zero, and an extent of no lane (`93-simd.md`). |
| A type of the `c` library | The zero of the Oak type it converts from (`92-ffi.md` §2.2); `c.Long` and `c.ULong` are the integer 0 and `c.Bool` is false; `c.Ptr` and `c.String` are the null pointer (`92-ffi.md` §4). |
| The type of a sealed import, `h.Key` under `h: { Key: type, ... } = import(...)` | The zero value of the record or the sum the import seals (`83-modules.md` §6.3). The fresh type has no declaration, and a compiled lane writes it as another name of the sealed type. The interpreter asks the checker which type that is (`object.Environment.SealedTypeUnderlying`) and makes the value from that type's declaration: what the package's own functions are handed, since the interpreter crosses the sealed boundary as an identity. |

**No zero value, no value.** An aggregate has a zero value only if every
part of it has one, and a sum only if the payload of its first variant has
one, however the payload is written. Where the routine has none, the
declaration is an error:

```text
storage of type string is declared without a value, and the interpreter has no zero value for string
```

It is an error in the two ways of §4.3. A local stops the evaluation, and
a theorem whose evaluation reaches the declaration is `open` with that
sentence. A global is a name that holds the error: what reads it fails
with the sentence, and the rest of the package is evaluated. No name is
bound to a value that stands in for the missing one. Every type the
checker accepts in such a declaration is in the table, so the error is
what is left for a tree no checker accepted: a string, a function.

Before 2026-12-05 the interpreter bound such a name to the unit value and
went on. A wildcard arm and a binding arm matched that value, `==`
compared it (equal to itself and to nothing else), and `!` and a
condition read it as false. For six kinds of type that the checker
accepts it had no zero value: the application of a generic refinement
that an instance hands its parameter to, a view or a span, a vector, a
type of the `c` library, a record type written in place and a
composition. So **both provers refuted a theorem that the built program
satisfies**:

```oak
Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Holder: type = struct { t: Table[41], n: u8 }
Either: type =
  | Left: Holder
  | Right

probe: (): u32 {
  x: Either
  x ? | .Left(h) => u32(0) | _ => u32(1)
}

is_zero: theorem () { probe() == u32(0) }
```

`oak vet` accepted the program, the built program gave 0, `oak prove`
and `oak prove --solver go` said `refuted is_zero`, and a session printed
1. Eight rows of the table were refuted so (a sum whose first variant
carries such a type, matched with a wildcard arm: declared as a local or
as a global, passed, returned, nested, an instance of a generic sum), and
in forty-two more both provers left the theorem `open` where the same
storage with its value written out is decided.

**The type of a sealed import** was not in the table until 2026-12-06.
The fresh type has no declaration the interpreter is told, so storage of
it declared without a value was the error of storage declared above its
type, below, with the fresh type's internal name in it:

```oak
module fnv {
  pub Key: type = struct { v: u64, n: u8 }
  pub hash: (k: Key): u64 = k.v + u64(k.n)
}

module user {
  h: { Key: type, hash: (Key) -> u64 } = import("main/fnv")
  pub probe: (): u32 {
    x: h.Key
    u32(u8_trunc_u64(h.hash(x)))
  }
}

probe: (): u32 = user.probe()

is_zero: theorem () { probe() == u32(0) }
```

Both provers left `is_zero` `open`, where the built program gives 0 and
the same program through an import without a signature (`h :=
import("main/fnv")`) was decided: for a local, a local of a loop, a
parameter, a result and an element of an array, where the sealed type is
a record and where it is a sum. So for a global, which no build took at
the time: the C backend wrote `= 0` for a struct. No verdict was wrong.

Two more programs have their zero value in the interpreter and wait on
something else, and the table marks both rows. A record of the importing
package with a field of the sealed type is refused by the layout
(`OAK-R0305`), and whether such a record may be declared is not settled
(`83-modules.md` §6.3 says only that the fresh type is opaque in the
importer). A sum of the importing package whose variant carries the
sealed type is accepted by `oak vet` and stopped by the C compiler, which
writes the sum above the name of the sealed type: a defect of the C
backend, recorded apart.

**The order of a package's declarations.** The checker resolves a
package's types before it checks an initializer, so a program may declare
storage above the type it is of:

```oak
x: Color

Color: type =
  | Red
  | Green

probe: (): u32 = x == .Red ? u32(0) | u32(1)
```

The interpreter learns a type where its declaration is evaluated, and
`x` was declared where it had no `Color` yet: both provers refuted
`probe() == u32(0)`, a concurrent test whose check reads such a global
failed under `oak test`, and a session given the two declarations in one
input printed 1. Two things close it.

- A program evaluated whole is told every type of its top level before
  its first statement (`evaluator.BindTypes`): a session, the model
  checker. The order is free because a type declaration reads no value of
  the program and no other type: it registers the shape as written, a
  composition keeps its operands as written, and a refinement binds its
  constructor, whose predicate runs when a value is constructed.
- A load that evaluates a package's statements itself, one at a time in
  the file's order, reaches the storage first: `oak prove` loads so
  (`prove/environment.go`, `prove/explore/domains.go`). There the name
  waits. The zero value does not depend on when it is made, so it is
  made at the first read of the name, by which time the package is
  loaded, and every read is given the same storage; a store to the name
  replaces the wait as it replaces any value. Every evaluated identifier
  is read in one function (`lookupCached`), so no operation is handed
  the wait. Theorems are decided on several goroutines over one
  environment (§4): the first read is under a lock and writes no binding
  of the environment. Only a global waits, and only where its declared
  type names a type the interpreter has not been told.

A name read while its type is still not declared is an error, each time:
an initializer that stands between the storage and the type reads it so,
in a load in the file's order.

```text
storage of type Color is declared above the declaration of Color, and the interpreter evaluates a package's statements in order
```

A local with such a type is that error at its declaration: a body runs
after the package is loaded.

Pinned: `internal/zerovalues` (the table as a test: 210 programs that
declare storage without a value, each beside its twin with the value
written out, the type declared first or, for the type of a sealed import,
the package imported without a signature, on the checks, on the session's
road and on the Go ladder), `evaluator/zero_value_storage_test.go`,
`evaluator/zero_value_sealed_test.go`,
`evaluator/zero_value_maker_source_test.go` (reads the evaluator's
source: one maker, one read of a name, and no binding to the unit value),
`object/refinement_instance_test.go`, `object/sealed_type_test.go`,
`zero_value_storage_cli_test.go` (both provers and a session), and the
corpus cases `post-review/d99-*` and `post-review/d113-*`.

## 5. The Lean projection

A theorem extracts like the function it is (`95-extraction.md`), followed
by its statement:

```lean
def add_commutes (x : UInt8) (y : UInt8) (fuel : Nat) : Option (Bool) := do
  pure ((x + y) == (y + x))
theorem add_commutes_holds (x : UInt8) (y : UInt8) (fuel : Nat) :
    add_commutes x y fuel = some true := by
  unfold add_commutes
  simp only [pure, bind, Option.bind_some, Option.bind_none, oak_bind_ite, Option.ite_none_right_eq_some, Option.some.injEq, decide_eq_true_eq] at *
  first | rfl | decide | omega | bv_decide | ((repeat' split) <;> (try simp_all) <;> first | rfl | decide | omega | bv_decide)
```

The claim is over every argument and every fuel: the extracted definition
returns `some true`. The script unfolds the theorem and every extracted
function it reaches, normalizes the monad (a refinement construction's
guard becomes a conjunct through the module's own `oak_bind_ite`), and
tries the kernel's deciders in turn — `decide` for closed and small
statements, `omega` for linear arithmetic, `bv_decide` for fixed-width
bit-vector claims (the module imports `Std.Tactic.BVDecide` when it states
a theorem) — and, when none applies whole, splits the statement on its
matches and conditionals (a sum-type method's cases, a validity guard) and
sends each case to the same deciders. A parameter of a refinement type
(`20-types.md` §12) carries its predicate as a hypothesis `h_x`, which the
deciders use.

`--lean` writes attempted obligations. A solver decision and successful
file emission leave the generated tactic scripts to be checked by Lean.
Some all-fuel statements are false. For example, an unconditionally
entered extracted `while` returns `none` at zero fuel even when the Oak
function terminates and returns true. A handwritten proof for such a
function imports a definitions-only extraction of its ordinary function
roots (via `Compilation.EmitLeanRoots`) and states a sufficient-fuel
hypothesis. `Oak.BoundedProduct.product_exact` uses that pattern for
the extracted lattice product. Its proof covers all operands and every
fuel of at least nine.

The axioms of a checked statement are the standard three at most
(`propext`, `Classical.choice`, `Quot.sound`), as for every theorem in
`spec/lean`. The `--check` driver feeds Lean the exact saved projection
and asks for each open statement's axiom dependencies in the same process.
Promotion requires Lean's report for that declaration. A direct or transitive
`sorryAx` or another assumption leaves that row open. A `decided` row
keeps its independent solver evidence when its generated script fails.
To require every emitted declaration to elaborate, run Lean on the
file itself.

What the projection does not say: the extractor's and the compiler's
fidelity to the binary, which the extraction lane's tests and the
differential witnesses cover, and are stated as the assumption they are.

## 6. Self-hosted laws

The laws the checker rests on are stated in Lean (`spec/lean/Oak`) over
the naturals, and in Oak — `spec/oak/*.oak` — over the fixed-width
integers the checker actually reasons about, each as a theorem `oak prove`
discharges. The Oak statement makes the wrap-free premise explicit where
the Lean one has none to make (`i + k >= i` before `i + k < len`), so it is
the law the facts rely on, not an idealization of it. `TestSelfHostedLaws`
proves every file: the decided ones on every run of the test suite, the
`*_lean.oak` files through Lean where the Formal Verification workflow has
the toolchain.

| Lean law (`Oak.Extents`) | Oak theorem (`spec/oak/extents.oak`) | Rung |
| --- | --- | --- |
| `static_extent`, `constant_under_min_length`, `bound_transfers`, `bound_through_upper` | same names, over `u32` | decided, bit level |
| `offset_under_bound`, `guard_without_wrap`, `inclusive_guard_without_wrap` | same names, the sums wrap-free | decided, bit level |
| `subslice_extent`, `subslice_check_iff` | same names | decided, bit level |
| `literal_bound_under_length`, `subtraction_under_bounds`, `subtraction_under_length` | same names | decided, bit level |
| `scaled_under_bound` | `scaled_under_bound_4`; `scaled_under_bound_512` (`extents_lean.oak`) | decided; proved (the page scale exceeds the BDD budget) |
| `Oak.Dispatch.select_none`, `select_mem`, `select_deterministic`, `select_static`, `dispatch_sound` | same names | decided, structural (processor-feature dispatch: the body when no feature is available, only the body or a listed realization, one selection per feature set, the static rule, and soundness given the realizations' claimed equality; `93-simd.md` §6.3) |
| `masked_under_length`, `masked_trunc_under_length`, `masked_saturating_under_length`, `bound_through_literal`, `scaled2_under_bound`, `loop_exit_lower_bound`, `increment_keeps_lower_bound`, `increment_without_wrap` | same names | decided, bit level |
| `decreasing_keeps_upper_bound`, `decreasing_keeps_literal_bound` | same names | decided, bit level |
| `vector_under_min_length`, `vector_under_offset_bound`, `vector_under_literal_bound` | same names | decided, bit level |
| `midpoint_under_bound`, `midpoint_under_length`, `div_bound_scaled`, `div_bound_under_length` | same names at scale 2 and 512 (`extents_lean.oak`) | proved by Lean (the decider has no division) |
| `facts_monotone`, `kill_is_conservative`, `bool_binding_*`, `loop_invariant` | — | about the fact stack, not arithmetic; Lean only |

| Lean law (`Oak.Intrinsics`) | Oak theorem (`spec/oak/intrinsics.oak`) | Rung |
| --- | --- | --- |
| `reverse_involutive` | `rev32/rev64/rbit32/rbit64_involutive` | decided, bit level |
| `clz_le_width`, `clz_zero`, `clz_leading_one`, `clz_lt_of_mem_true` | `clz32_le_width`, `clz32_zero`, `clz64_zero`, `clz32_leading_one`, `clz32_lt_of_set` | decided |
| `ctz_zero`, `ctz_lt_of_mem_true` | `ctz32_zero`, `ctz32_odd` (through `rbit`) | decided |
| `popcount_le_width`, `popcount_zero`, `popcount_ones`, `popcount_not`, `popcount_eq_zero_iff` | `popcount32/64_*` | decided, bit level |
| `rorv32_mod`, `rorv64_mod`, `rorv32_zero`, `rorv64_zero` | `rorv32_zero`, `rorv32/64_modulo_width`, `rorv32/64_inverse`, `rorv32/64_is_shift_pair` (`spec/oak/stdlib_bits`) | decided, bit level |
| the nine spelling rules of the native verifier (`asm.Rules`; `94-assembler.md` §8 "Spelling rules") | — | algebra in `Oak.BitwiseCanonical` and `Oak.Stdlib.Bits.by_parts_high_is_umulh`, or decided at the bit level in a test; the Go matchers are unproved, and a verdict that used one names it. `high_product` is the one rule whose instances no decider confirms |
| `umulh_toNat`, `umulh_mul`, `umulh_comm`, `umulh_zero`, `umulh_one` | `mul_wide_u64_is_umulh_at_boundaries`, `mul_wide_u64_is_umulh_on_bytes` (`spec/oak/stdlib_bits`) | Lean for every operand; the decider has no 64-bit multiplier and enumerates the boundary operands and the 65536 byte pairs |

| Witness (`spec/oak/witnesses.oak`) | Statement | Rung |
| --- | --- | --- |
| the SWAR population count | `swar_popcount32(x) == arm64.cnt32(x)`, and at 64 bits | decided, bit level |
| the byte shuffle, the swap network | `shuffle_rev32(x) == arm64.rev32(x)`, `network_rbit32(x) == arm64.rbit32(x)` | decided, bit level |
| leading zeros as thresholds | `threshold_clz32(x) == arm64.clz32(x)` | decided, bit level |
| Unicode Table 3-7, one and two bytes | `is_valid_utf8` over `[b0, b1]` equals the table's predicate | decided, all 65536 cases |
| Table 3-7, the special three- and four-byte rows | `E0`, `E1`, `ED`; `F0`, `F4` with a fixed last byte, over every continuation pair | decided, all 65536 cases each |

| Float law (`Oak.FloatBits`, `spec/oak/floats.oak`) | Statement | Rung |
| --- | --- | --- |
| `neg_involutive`, `abs_idempotent`, `abs_of_neg`, `copysign_composes`, `copysign_abs` | the total operations as bit operations on the IEEE pattern (`u32_bits_f32` states bit equality where IEEE equality would not do) | decided, bit level; `bv_decide` in Lean |
| `nan_is_unequal`, `classes_cover`, `classes_disjoint`, `normal_is_finite` | NaN is exactly the value unequal to itself; NaN, infinite, finite partition the patterns | decided; `bv_decide` |
| `less_irreflexive`, `less_asymmetric`, `trichotomy_non_nan`, `nan_below_nothing`, `neg_reverses_order` | the IEEE order over the patterns | decided; `bv_decide` |
| `total_order_*` | reflexive, total, antisymmetric, refines the IEEE order, orders the zeros | decided; `bv_decide` |
| `min_*`, `max_*` on non-NaN operands | commutative, one of the operands, below and above both, the zeros ordered | decided; `bv_decide` |
| `sqrt_of_abs_neg`, `add_of_neg_neg`, `sub_of_copysign_abs`, `mul_of_neg_neg_64`, `div_of_abs_neg`, `fma_of_abs_neg`, `round_of_abs_neg`, `widen_of_abs_neg`, `neg_of_call`, `call_is_its_body` | two applications of an operation to equal operand patterns are the same up to the NaN: both NaNs, or one pattern (`same`) | decided, bit level |
| `neg_of_bound_call`, `nan_of_numbers_is_quiet` | the sign-bit operations over one bound result keep every bit; an operation over numbers yields a quiet NaN | decided, bit level |

| Bound (`Oak.FloatBounds`) | Statement | Rung |
| --- | --- | --- |
| `round_error` | `2^p · \|round p x − x\| ≤ \|x\|`: one rounding moves a value by at most `u·\|x\|`, `u = 2^-p` | proved in Lean |
| `rounded_error`, `bound_closed` | any grouping of additions, depth `d`: `2^(p·d) · \|rounded − exact\| ≤ B p d · Σ\|xᵢ\|`, `B p d + 2^(p·d) = (2^p+1)^d` — the classical `((1+u)^d − 1) Σ\|xᵢ\|` | proved in Lean |
| `chain_error`, `tree_is_grouping`, `groupings_differ` | `reduce.chain` over `n` values is within `((1+u)^(n−1) − 1) Σ\|xᵢ\|`; `reduce.tree` is the rounded sum of a grouping of the leaves; two groupings differ by at most the sum of their bounds (`55-parallelism.md` §4, `order bounded`) | proved in Lean |
| `tree_depth_log`, `tree_error_log` | the tree's grouping has depth at most `bitlen n` (`⌊log₂ n⌋ + 1`), so `reduce.tree` over `n` values is within `((1+u)^(⌊log₂ n⌋+1) − 1) Σ\|xᵢ\|` (`55-parallelism.md` §4) | proved in Lean |

The decider models an `f32` or `f64` as its bit pattern (`asm/floats_lowering.go`): negation, abs, copysign, the classifiers, the comparisons, `min`, `max`, and `total_order` are the circuits `Oak.FloatBits` defines. Arithmetic, `sqrt`, `fma`, `min_num`/`max_num` beside a NaN, and the width and integer conversions are uninterpreted operation terms (`asm/floats_ops.go`, `Oak.Uninterpreted`): a fresh value shared by every application of one operation to equal operand bits, so a law holds when it holds for every function in the operation's place — equal operand patterns give equal numbers, and NaNs together (`sqrt(abs(-x))` is `sqrt(abs(x))` up to the NaN), nothing algebraic (`x + y == y + x` is refuted: two applications, `TestFloatBitLevel`). A NaN operand of `min`/`max` yields some NaN, the implementation's (`20-types.md` §11.3.3) — in a theorem a fresh NaN for the application (below), in the verifier the `fnan` operation with the exponent bits forced and a nonzero fraction — so `is_nan(min(x, y))` is decided and no law about its sign, quiet bit, or payload can be (that a NaN `min` is quiet is not decided, and is false of the compiled `min` of a signaling NaN and `-0.0`). An application whose operand bits are all fixed by the term — a literal, a mask no parameter reaches — folds to its IEEE value when the term is built (`Oak.KnownBits`), in the Go lowering and the lowering written in Oak alike; where that value is a NaN a theorem takes the application's fresh NaN instead. A call to a program function returning `f32` or `f64` is a float of that width in both lowerings — its body inlines, so `-diff(x, y)` flips the sign bit of `x - y` (`neg_of_call`, `call_is_its_body`) — and a prefix operand carries its contract: `f64_round_i64(-n)` converts a signed 64-bit source, the same application as `f64_round_i64(i64(0) - n)` (`from_signed_of_neg`). For division and remainder outside exact unsigned byte arithmetic and constant power-of-two magnitudes, the theorem decider uses the same abstraction: the quotient an uninterpreted `udiv`/`sdiv` of the operands, the remainder `a - (a / b) * b` (`Oak.IntegerDivision`), a zero divisor a trap obligation — so `rem_is_sub_div` and `signed_rem_is_sub_div` are decided by structure and `div_same_operands` by functional consistency (`spec/oak/intrinsics.oak`). Rounding (`floor`, `ceil`, `trunc`, `round`, `round_even`) stays open at this rung; those laws live in `Oak.Floats`.

**The NaN of an operation is some NaN, in every rung.** `20-types.md` §11.3.3 leaves the sign, quiet bit, and payload of an operation's NaN result to the implementation, evaluation by evaluation, within one bound: it is signaling only if an operand is. A theorem is a claim about every conforming lane, so it is `decided` only when it holds for every NaN the rule allows, and `refuted` only when it fails for every one; a claim that some NaN satisfies and some does not is `open` — one evaluation neither proves nor refutes it. Three mechanisms hold that (`asm/floats_nan.go`). *A fresh NaN per application.* The theorem lowering gives each application of `+ - * /`, `sqrt`, `fma`, `min`, `max`, `min_num`, `max_num`, and a conversion between the float widths a NaN of its own wherever its result is one: a fresh parameter, quantified with the theorem's, with the exponent forced and the fraction nonzero, and the quiet bit forced unless an operand is a signaling NaN. The operation term stays an uninterpreted function of its operand bits for the numbers; its NaN is replaced under the term's own NaN test, and an application that folds to a NaN over known operand bits is the fresh NaN outright (it folded to Arm's `FPProcessNaNs` pattern before, which decided `u32_bits_f32(f32_bits_u32(u32(0x7fa00000)) * f32_bits_u32(u32(0x3f800000))) == u32(0x7fe00000)`; the compiled program at `--opt 1` computes `0x7fa00000`). So two applications to equal operands are decided to agree on being a NaN and on every number, not on a NaN's bits: `u32_bits_f32(x + y) == u32_bits_f32(x + y)` is open, the same claim over one bound value is decided, and the structural laws of `spec/oak/floats.oak` over two applications are stated up to the NaN (`same`: both NaNs, or one pattern). A call is its body, lowered at each call: two calls are two evaluations, and a call bound to a name is one value. `min_num` and `max_num` beside a signaling NaN yield the number or some NaN under a fresh bit, the lane's choice (§11.3.5). The word-level rung works on these terms and keeps the model (`asm/wordlevel.go` `simplifyLowered`): its fold of an operation over operands its forms make constant, and its substitution of a parameter an equality hypothesis fixes or equates, rebuild the operation term inside the application's own NaN test, so the fold's Arm pattern is never the value read and two applications over equated operands keep two NaNs; the fresh NaNs are parameters to it, never bound by a hypothesis (they occur only under the forced exponent), and the rewritten theorem carries them to every confirmation of a counterexample (`withRoots`). The word-level rung written in Oak (`prove/solver/word.oak`) keeps the model the same way: it folds an application inside the application's NaN test, and binds no NaN leaf (`wl_bind_view`). Without the fresh NaN, that rung decides `p != u32(0x7fa00000) || u32_bits_f32(f32_bits_u32(p) * f32_bits_u32(u32(0x3f800000))) == u32(0x7fe00000)` by normalization. *A counterexample holds for every NaN.* An assignment refutes a theorem only when the claim is false there whichever NaN the operations yield, which is settled by evaluating the claim at the assignment with the fresh NaNs unknown, bit by bit: a NaN is known to be one (exponent, nonzero fraction, the quiet bit where no operand is signaling) and nothing else is known of it, so `x + y == x + y` is refuted at a NaN operand (false for every NaN) and a read of the sign or payload settles nothing. An assignment that does not settle is passed over by the witness pass and leaves the diagrams' verdict open. *The exhaustive rung settles each case the same way.* The rung lowers the theorem first. Where the lowered claim reads no operation's NaN, the interpreter's enumeration stands. Where it does, every case is settled on the lowered claim with the NaN unknown — true for every NaN, false for every NaN (a counterexample), or dependent on which, and one dependent case leaves the theorem open — and the interpreter must agree with every settled case. Where the body is outside the lowering's subset — a record or sum-type comparison, an array, a view — the interpreter is the only evaluation there is, and its NaN for an operation is one choice among those the rule allows. So the rung tracks what a case reads of that choice (`evaluator/nan_observation.go`). *What is tracked.* In such an evaluation the NaN result of an operation — arithmetic, `fma`, `sqrt`, the integer roundings, `min`/`max`, a conversion between formats — is held as *some NaN*: a float value known to be a NaN and nothing else, a representation of its own (`object.SomeNaN`) and not the interpreter's float. It moves as any value does: binding, assignment, passing and returning, a record field, an array element, a sum type's payload, a view of those, and the reads of each keep it some NaN. A known pattern is not tracked: a NaN a theorem builds from its parameters by a `bits` conversion is the pattern it is, signaling or quiet. *The allowlist.* A use of some NaN leaves the case uncounted only when it is on a fixed list of uses whose outcome is the same for every NaN. Carried, the result some NaN again: `+ - * /`, `fma`, `sqrt`, `floor`, `ceil`, `trunc`, `round`, `round_even`, `min`, `max` (a NaN operand yields NaN, `20-types.md` §11.3.5), `f64(x: f32)` and `f32_round_f64`, the constructor at the value's own width, and the sign-bit copies `-x` and `abs` (the operand's NaN with one bit set is still some NaN). Constant, one result for every NaN: the IEEE comparisons `== != < <= > >=`, `is_nan`, `is_finite`, `is_infinite`, `is_normal`, the `saturating` (0), `checked` (`Err(Overflow)`) and `trunc` (a trap) conversions to an integer, `==` and `!=` on a record or a sum type (field by field by the field's own equality, `40-records.md` §16, `30-adts-patterns.md` §14), `assert_eq`/`assert_ne`, and `volatile_zero`. *Everything else is an observation*, and a case with one leaves the theorem open: the `bits` conversions, `copysign` (it reads its second operand's sign), `total_order`, `min_num`/`max_num` (a NaN beside a number loses only when it is quiet, and beside a signaling NaN the result is the lane's), every conversion into or out of a storage format, and a SIMD lane, which holds a bit pattern — packing some NaN into one observes it, and a NaN a lane operation yields is counted where it is made. *An unclassified use counts as observed*, and soundness does not rest on the list of observing uses being complete: code that was not written for some NaN cannot read it as a float (it is not one, so the code takes its path for a value of the wrong type, an error that leaves the theorem open), comparing two by identity or hashing one stops the evaluation with a runtime error that names the representation, which the rung — and only for such an error — counts as an observation, and the pattern the interpreter chose is reachable only through the read that counts. What the list must get right is the allowlist, and that is checked by execution: each allowlisted use, over NaNs of both signs, quiet and signaling, and several payloads, gives one result up to the result's own NaN identity, and every operator, intrinsic, and interpreter function that reads a float has a classification (`TestNaNAllowlistIsNaNIndependent`, `TestNaNUsesAreClassified`, `TestFloatConsumersAreClassified`, `TestSomeNaNFailsClosed`). The record of a case's observations belongs to its evaluation, carried by the evaluation's scopes from caller to callee, so theorems decided in parallel do not see each other's NaNs (`TestTrackedEnumerationsRunTogether`). A package global whose initializer's operation yields a NaN holds some NaN too; a theorem of such a package is evaluated with tracking whether or not the lowering takes it, since a constant the compiler folds may be another NaN than the one the interpreter computed (§11.3.3). *A global derived from an operation's NaN.* An initializer can read which NaN it was and keep the answer in a value that is no NaN: `GI: u64 = u64_bits_f64(0.0 / 0.0)`, `GB: Bool = (GI >> 63) == 0`, a record or an array holding either. That value is the interpreter's choice with nothing in it to say so, so the rule is about the name. The package's initializers are evaluated in declaration order with tracking, and a global is *derived* when the evaluation of its initializer observed an operation's NaN or read a derived global — by evaluation, not by syntax, so a later initializer that names one (`G2: u64 = GI + 1`), one that calls a function that reads one, and one that calls a function that itself takes the bits of a NaN are all derived, and an initializer that only asks `is_nan` of its NaN is not. No rung reads a derived global as a value. In the exhaustive rung a tracked evaluation that reads one counts an observation, in the reader's own record, so the case is open; every theorem of a package with a derived global is evaluated with tracking. The bit-level and word-level rungs take the package's scalar constants from the same judgment (`compiler.ProofConstantGlobals`): a derived global is not among them, nor is any constant whose initializer names it, so both lowerings refuse a body that reaches one (`the body contains identifier GI (not a parameter)`) and the theorem falls to the exhaustive rung or stays open. What the compiler folds for the program it emits is unchanged: the pattern is that lane's NaN, which the rule allows it. An initializer whose evaluation is stopped by a use nobody classified is a failed initializer, not a failed command: the global carries the failure, a theorem that reads it is open, and the rest of the package is decided as before. So `(GI >> 63) == 0` is open over a `u8` and over a `u64`, where it was decided — over all 256 cases, and by word-level normalization — on a pattern a target whose `0.0 / 0.0` is the negative default NaN does not compute (`TestProveNaNDerivedGlobalProbes`, `TestLoadMarksGlobalsDerivedFromNaN`, `TestDerivedGlobalCountsInTheReadersRecord`). The row of a case that reads one names it as the source spells it: `at k = 0 the claim reads GI, computed at load from which NaN an operation yielded`. The Lean rung holds the same rule. The projection defines a global by its initializer — `GI` is `(Float.ofBits 0 / Float.ofBits 0).toBits` — and Lean computes that with its own floats, one implementation's NaN; so a statement Lean checks is not `proved` when the theorem, or a function it names, names a global that holds an operation's NaN or is derived from one, and the row says that Lean checked the projection and why that is not a proof (`TestProveNaNDerivedGlobalIsNotProvedByLean`). *An interim rule for the NaN a theorem's own code makes.* The same holds without a global: Lean computes `0.0 / 0.0` with its own floats, a pattern whose sign it can read, so `(u64_bits_f64(0.0 / 0.0) >> 63) == 0` checked and was `proved`. The remedy belongs in the projection — each application's NaN a free value, as the bit-level lowering gives it — and is pending. Until then a statement Lean checks is not `proved` when the code the theorem reaches — its body, the bodies of the functions it names, the initializers of the globals it names, transitively — holds both a use that can make a NaN (arithmetic, `fma`, `sqrt`, the roundings, `min`/`max`, `min_num`/`max_num`, a conversion between formats, a storage format, a SIMD lane) and a use whose outcome can depend on which NaN an operand is (the `bits` conversions out of a float, `copysign`, `total_order`, `min_num`/`max_num`, a storage format, a SIMD lane). The classification is the interpreter's one table, read by name (`evaluator.NaNRoleOf`; `TestNaNRolesCoverTheTable` holds the reading to the table); the copies `-x`, `abs`, and the constructor at a value's own width make nothing, and the allowlisted uses read nothing. The rule is a reading of the source and claims no precision: the two uses need not be related, a use the table does not classify is both, and so is a call the reading cannot resolve (a library member such as `c` or `simd`, a method, a callee that is no program function, intrinsic, conversion, or builtin). It errs toward holding a row back; the row keeps the verdict the ladder gave it and says `Lean checked the projection, but the claim can read which NaN … yields, through …`. A theorem over floats with only allowlisted uses, one that reads the bits of a parameter and makes no NaN, and one without floats are proved by Lean as before (`TestLeanDoesNotProveWhichNaN`, `TestLeanGuardReading`). *The protocol explorer tracks too.* The verdicts over a protocol's reachable states (§2a, §2b) rest on the interpreter: which states the projection reaches, and the value of an invariant or of a liveness predicate on each. Every call the explorer makes — the initial state and data, a step's guard, a step's effect, a predicate on a state — runs with tracking under the exploration's own record, one per exploration. A NaN an effect stores in the data is some NaN in the explored state and in every later call that reads the data; a state is kept as its value, never rebuilt from its key, and two states that differ only in which NaN an operation yielded are one state (a NaN pattern the program wrote is kept bit for bit and is another state). The allowlisted uses count nothing, so a protocol whose guards compare floats, ask `is_nan`, or compute with them has one reachable graph for every NaN and is decided or refuted as before, and a counterexample prints such a value as `NaN` and nothing more. One call that reads which NaN it is — its bits, a derived global — and the graph, or the predicate's value on it, is the interpreter's: the exploration gives no verdict, the invariant keeps its inductive summary, the liveness entries are open, and the row names the element that read it (`the guard of step Up reads which NaN an operation yields`, `the effect of step Compute …`, `the predicate held_sign …`). The explorer does not ask whether the claim depended on what was read: any observation ends the exploration (`TestExplorerTracksNaNs`, `TestStateIdentityOfSomeNaN`, `TestExplorationsRunTogether`). So `!(mk(0.0 / 0.0) == mk(0.0 / 0.0))` over a record is decided, as its scalar twin is, and `u64_bits_f64(mk(0.0 / 0.0).x) >> 63 == 0` is open (`TestProveNaNObservationProbes`: every observing use, reached directly and through a field, an element, a call, a payload, a view, a width conversion, and a global; `TestProveNaNObservationSoundness`: the family below guarded out of both lowerings). A claim that only asks whether a result is a NaN is decided; a claim about which NaN is decided only where an operand settles it (`quiet_in_quiet_out`: a quiet NaN times one is quiet). The lowering written in Oak builds the same terms (`prove/solver/lower.oak`, the NaN of an operation). Its leaves are the syntax table's, fixed before it runs, so a theorem is lowered first with none; when it meets an operation that needs a NaN it stops (`REASON_SOME_NAN`) and is lowered again with sixteen leaves reserved after the table's own, and a theorem that needs more is left to the Go lowering's problem table. The diagrams and the clauses quantify the NaN leaves with the parameters, so a proof in Oak holds for every NaN. An assignment is another matter. The exhaustive rung evaluates each case with the NaN leaves unknown (`lower.oak` `tri_case`, the twin of Go's `triEvaluator`, with an IEEE comparison over an operand certainly a NaN unordered, as Go's bits for the comparison make it): a case whose claim holds or fails, or whose trap fires, whichever NaN the operations yield is settled as the Go rung settles it, the first case false or trapping whichever NaN refutes the theorem, and a case that depends on which NaN leaves the theorem open unless a later case refutes it. The witness pass and the confirmation of a refuting path evaluate an assignment the same way (`driver.oak` `witness_pass_some_nan`, `confirm_some_nan`), the witness inputs over the parameters alone, as Go's are (`witnessRefutation`): an input that refutes whichever NaN is a counterexample, and one that depends on which refutes nothing. What the Oak side leaves, the Go decider then settles, and under `--solver self`, where there is none, the row is open with one of two reasons, which the cross-check reads differently. `a case depends on which NaN an operation yields`: the enumeration found a case it leaves to which NaN and none that refutes, or the terms were outside its evaluation; that is not a finding that the claim depends on the NaN, so any Go verdict agrees. `a failing assignment depends on which NaN an operation yields`: the diagrams or the clause model of the Oak lowering's own terms have an assignment under which the claim is false, which the evaluation with the NaN unknown does not confirm; a Go refutation or a Go open row agrees with it, and a Go `decided` is a disagreement — the claim holds for every assignment of the Go lowering's terms and not of the Oak lowering's, so the two lowerings differ on the theorem. A trap in such a theorem is settled the same way on both sides: an assignment refutes by a trap that fires whichever NaN the operations yield. The witnesses are `TestProveSomeNaNProbes` (the four statements once decided and false in the compiled program, each now open, beside what stays decided and refuted), `TestProveSomeNaNSoundness` (a family of claims over every operation and every observation of its result: whatever is decided is true compiled at `--opt 0` and `--opt 1` and in the interpreter), `TestOakSettlesACaseForEveryNaN` (the exhaustive rung over NaN leaves: `--solver self`, the default mode and `--solver go` decide, refute, and leave open the same claims, at the same counterexamples), and `TestOakRefutesForEveryNaN` (the witness pass and a confirmed path over float parameters: the same refutations at the same inputs, and the same rows open). The assembler verifier does not use the fresh NaN: it compares a unit with its body, both applying the same operation terms, up to the NaN (`floatCanonicalNaN`), and a machine's own NaN is one the language allows. Both lowerings refuse a conversion of a storage format (`f16`, `bf16`, `f8e4m3`, `f8e5m2`): their `bits` rows were read as integer moves, which made `f32(x)` over the pattern an integer conversion and refuted `u32_bits_f32(f32(f16_bits_u16(u16(15360)))) == u32(0x3f800000)`.

| Discharge law (`Oak.Discharge`, `spec/oak/discharge.oak`) | Statement | Rung |
| --- | --- | --- |
| `shift_multiple`, `mask_multiple`, `product_multiple` | a shift by log2 K, a mask with a multiple of K, a product with a multiple of K is a multiple of K, wrapping included | decided, bit level; `bv_decide` in Lean |
| `sum_of_multiples`, `difference_of_multiples`, `or_of_multiples`, `xor_of_multiples` | combinations of multiples are multiples | decided; `bv_decide` |
| `narrowing_keeps_multiple`, `widening_keeps_multiple` | a conversion keeps the low bits | decided; `bv_decide` |
| `offset_below_bound`, `lower_bound_from_guard` | the bound rules | decided |
| `product_multiple_needs_power_of_two` | `∃ x : BitVec 8, (x * 3) % 3 ≠ 0` — why the rule admits powers of two only | Lean only (a counterexample, not a law) |

| Protocol against intrinsic (`spec/oak/protocols.oak`) | Statement | Rung |
| --- | --- | --- |
| `machine_agrees_two_bytes` | the `Utf8` machine, stepped through `utf8_legal`/`utf8_next`, accepts `[b0, b1]` exactly when `is_valid_utf8` does | decided, all 65536 cases, and witnessed in the compiled program — where `utf8_next` is the shift DFA the backend lowers (`112-protocols.md` §2a) and `is_valid_utf8` the C helper |
| `machine_agrees_three_bytes_e0/ed/e1` | the same under the three-byte leads with special ranges | decided and witnessed, all 65536 cases each |
| `lowering_legal`, `lowering_next` (`Oak.Protocol`: the table computes the tree) | `utf8_legal_tree`/`utf8_next_tree`, the branch tree the projection keeps beside the lowering, agree with `utf8_legal`/`utf8_next` on every state and byte | decided (2048 cases) and witnessed in the compiled program, where `utf8_next` is the shift DFA |
| `run_is_iterated_next` (`Oak.Protocol.runSink_correct`) | `utf8_run` over a legal two-byte input is `utf8_next` iterated | decided and witnessed, all 65536 cases |

| Layout law (`Oak.RecordLayout`, `spec/oak/layout.oak`) | Statement | Rung |
| --- | --- | --- |
| `alignUp_ge`, `alignUp_aligned` | `align_up(v, 8)` and `align_up(v, 64)` are at least `v` and multiples of the alignment | decided, bit level |
| — | the rounding is minimal, idempotent, and fixes aligned values | decided, bit level |

| Library law (`Oak.Stdlib.*Laws`) | Oak theorem (`spec/oak/stdlib_*/`) | Rung |
| --- | --- | --- |
| `VarintLaws` | `roundtrip_u16` (encode then decode is the identity, in `varint_size` bytes), `size_u16`, `zigzag_small`, `zigzag_roundtrip_i64`, `zigzag_roundtrip_u64`, `zigzag_roundtrip_i32`, `zigzag_roundtrip_u32` | first three by enumeration, both directions at both widths at the bit level |
| `EncodingLaws`, `Base64Laws` | `hex_roundtrip` (both alphabets), `base64_roundtrip_two` (padded), `base64_url_roundtrip_one` | decided, exhaustively |
| `SortLaws`, `PdqsortLaws` | `pair_sorted_and_permuted`, `pair_search_finds` | decided, all 65536 pairs |
| — (`Oak.Rings` is a hand model of the claims and the publication order; it does not state the admission test) | the ring capacity bound of `65-machine-memory.md` §1: `occupied_slot_is_refused` (the two admission tests of `rings.oak`, transcribed, refuse a claimed or published slot one round on, at every position, for every capacity from two to 2^31) and `one_slot_is_admitted` (with one slot they admit it: why the bound is two); `mpsc_full_ring_refuses_push`, `mpmc_full_ring_refuses_push`, `mpsc_full_ring_refuses_publish`, `mpmc_full_ring_refuses_publish` (the library's two-slot rings refuse a third item and keep the two they hold, from 256 start positions on both sides of the counters' wrap); `spsc_one_slot_holds_one_item` (the SPSC ring, which has no sequence cells, at one slot) | the first two decided at the bit level; the other five decided, all 65536 cases each |

Every decided law of the corpus is also witnessed in the compiled
program (`TestSelfHostedLaws` passes `--witness`), so the interpreter that
decided it and the backend that runs it agree on every case. The library laws are stated over the library itself — the packages
import `varint`, `encoding`, `sort`, and `rings` — where the Lean laws are stated
over the extraction; the two meet in the faithfulness harness
(`95-extraction.md` §6). The ring laws have no extraction to meet: they
are stated over `stdlib/rings.oak` because the Lean model beside it is
written by hand, and they state the producer side of the handshake. The witnesses are the three-witness rule (`92-ffi.md` §3.1) as proof
rather than test: the portable lowering, transcribed as an Oak function,
is stated equal to the instruction function and the decider settles it
for every input; the validity intrinsic is stated against the table it
implements and decided exhaustively. The instruction functions decide because the bit-level decider lowers
`arm64.rev32`, `rbit`, `clz`, and `cnt` to the verifier's own instruction
terms — the semantics the assembler lane is checked against — with `cnt`
as a population-count term (an adder tree over the operand's bits). The
theorem decider computes unsigned byte division exactly and lowers constant
power-of-two magnitudes to shifts with a sign correction for signed division.
The general fallback uses the uninterpreted quotient `udiv`/`sdiv` with the
remainder `a - (a / b) * b` (`94-assembler.md` §8; `20-types.md` §11.1: a
zero divisor traps — a recorded obligation under the theorem decider, the
machine's own guard under the asm verifier).

The Oak solver represents an IEEE comparison as one term over the two
binary32 or binary64 patterns. Both decision engines test for NaN and
identify the two signed zeros before applying the sign-magnitude order.
The witness evaluator uses concrete IEEE comparisons at the operand
precision. `Oak.FloatBits` checks the order formulas for both widths.

Floating-point
arithmetic, sqrt, fma, and the conversions lower to *uninterpreted*
operation terms (`asm/floats_ops.go`, `94-assembler.md` §8): a theorem
whose two sides apply the same IEEE operations to the same operands in the
same order decides, and one that needs a law of the arithmetic — `x * 2 =
x + x`, commutativity — stays **open**, since the decider assumes no such
law (`Oak.Uninterpreted`). A path the diagrams or the clauses find under
that abstraction is a **counterexample only when the terms confirm it**:
every reported refutation — the Go decider's, the Oak solver's (its own
evaluator, `confirm_at`), the SAT solver's model, and the clause engines'
models — is re-evaluated on the lowered claim and traps at the
assignment, with the operation itself computed (IEEE arithmetic, integer
division), and an assignment at which the claim holds refutes nothing:
`!(a < b) || a + (b - a) / 3 < b` is true under division, whatever the
diagrams made of the uninterpreted quotient, and stays open for Lean
(2026-09-14; before, such a path was reported as a counterexample).
What is not yet restated:
`Oak.Floats`' rounding contract itself (the bit-level `Oak.FloatOps` is
the Lean side of it; the decider keeps the operations opaque), and the
laws over lists and layouts, which have no fixed-width statement.

### 6.1 The type lattice

The semantic lattice of `20-types.md` §3 and the procedure the checker
decides it with (`typechecker/lattice.go`: both sides to disjunctive normal
form over the nominal atoms, every left clause implied by some right
clause) are restated in `spec/oak/lattice.oak` over words rather than
lists — a clause is the mask of the atoms it requires, a normal form the
bitset of its clauses, a valuation the mask of the atoms holding at a point
— and the laws of `Oak.TypeLattice` and `Oak.TypeLatticeRefinement` are
decided at the bit level over every normal form and valuation of three
atoms and every lattice type of four nodes (the fewest that exercise every
law; the Lean modules prove them for any number of atoms). In the three-atom
Oak model, three mask-and-shift steps compute every clause covered by the
right DNF. Containment is then one mask test.
`dnf_covered_exact` checks each bit against the clause-by-clause search.
On rejection, `decide_complete` verifies the returned countermodel and
`dnf_countermodel_first` verifies that every earlier left clause was covered.
The Lean module `Oak.BoundedLattice` checks that the extracted countermodel
equals an ascending scan of the eight uncovered bits, including zero on the
empty mask. This equality uses kernel reduction and holds for any fuel.
The coverage, decision and witness proofs use Lean’s standard `bv_decide`
native LRAT replay. The reference clause-coverage loop needs nine fuel.

The module `Oak.BoundedScalarLaws` also proves all 30 scalar law bodies from
the checked source over their original inputs. Thirteen return true at any
fuel. Sixteen return true with nine or more fuel. The remaining law,
`decide_is_containment`, compares the decision with a valuation scan nested
inside a second loop and returns true with 17 or more fuel. The two thresholds
are reached on concrete source inputs. These proofs use only standard Lean
axioms, which formal CI checks for every law.

| Lean law | Oak theorem (`spec/oak/lattice.oak`) | Rung |
| --- | --- | --- |
| `TypeLatticeRefinement.decide_sound`, `decide_complete` | `decide_sound`; `decide_complete` (the countermodel computed by `dnf_countermodel`); `decide_is_containment` (both at once against the pointwise semantics) | decided, bit level |
| `clauseDenote_merge`, `dnfDenote_product`, `dnfOf_denotes` | `clause_merge_denotes`, `dnf_union_denotes`, `dnf_product_denotes`, `dnf_of_denotes` | decided, bit level |
| `isSubtype_sound`, `isSubtype_complete` | same names, over two four-node types | decided, bit level (parameters in blocks) |
| `TypeLattice.subtype_refl`, `subtype_trans`, `bottom_le`, `le_top`, `le_join_left/right`, `join_least`, `meet_le_left/right`, `meet_greatest` | same names, on the procedure | decided |
| `join_comm`, `meet_comm`, `join_assoc`, `meet_assoc`, `join_idem`, `join_bottom`, `meet_top`, `meet_bottom` | same names, as equations on the normal forms | decided |
| `meet_idem`, `join_top`, `join_absorption`, `meet_absorption` | same names, as mutual containment (the meet's normal form is larger) | decided |

Every law is also witnessed in the compiled program; the file proves in
about eight seconds.

`typechecker/lattice_semantics_test.go` additionally enumerates every pair of
binary join/meet formulas through five syntax nodes over three opaque atoms and
compares the Go `IsSubtype` result with an independent pointwise truth-table
containment oracle. This is bounded executable correspondence evidence for the
maintained Go transliteration; it is not code extraction from Lean.

The proof's atom parameter requires a genuine decidable equality. Production
therefore uses `latticeAtomIdentical`, a lattice-only recursive identity
decision over every current checker `Type`, for DNF membership, deduplication,
subtyping, and join/meet collapse. It does not reuse `Type.Equals`, because that
older API also recognizes compatibility between a narrowed ADT case and its
parent and between a concrete struct and a semantic record shape; those
relations are not transitive atom identity. Regression tests exercise
reflexivity, symmetry, and transitivity across the current type constructors,
pin both compatibility counterexamples, and keep alignment's separate fact
order outside the opaque-atom lattice. Core `Join`/`Meet` therefore retain
their proved upper/lower-bound laws for differently aligned spans, while the
inferred value-flow join of one span shape explicitly keeps the weakest fact.
Directional assignability weakens alignment and function alignment contracts
without changing representation. This closes the equality premise for the
maintained production universe by audited implementation plus tests; it is
still not extraction of the Go type representation into Lean.

The ordinary value-flow boundary consumes this decision only for
representation-neutral exact and bottom flow. The verified semantic fact
`never <= T` therefore applies to returns, arguments, assignments, and match
arms. The lattice theorem alone does not authorize an implicit runtime
representation for `any`, unions, or intersections; `20-types.md` §3.1 states
that boundary, and separate tests cover numeric/refinement, structural, and
alignment relations.

### 6.2 Effects and patterns

`spec/oak/effects.oak` restates `Oak.Effects` (the subsumption order
between broad and scoped effects that `forbids` reads) over a record
`{family, scoped, scope}`, and `Oak.EffectRows` (the rows on function
types, `60-effects-allocation.md` §2a) over a program of three functions
and two slots whose effect sets are bitsets: `bound_step` and
`perform_step` are one unfolding each of the Lean model's fuel-indexed
`bound` and `perform`, `rows_admit` the row check at a fuel, and the
soundness theorem is stated as the induction Lean runs — the step, for any
two sets standing for the fuel-n bound and performance — with the bound's
monotonicity and its fixed point beside it. `spec/oak/patterns.oak`
restates `Oak.Exhaustiveness` and `Oak.PatternAnalysis`
(`35-pattern-analysis.md` §11) over a closed universe of eight cases, sets
as bitsets, with the procedure's verdict tied to the witness it reports
(`exhaustive_or_counterexample`).

| Lean law | Oak theorem | Rung |
| --- | --- | --- |
| `Effects.broad_subsumes_scoped`, `broad_subsumes_broad`, `scoped_subsumes_same`, `scoped_does_not_subsume_broad`, `scoped_subsumes_scoped_iff`, `broad_subsumes_scoped_iff`, `overlaps_symm`, `broad_overlaps_scoped`, `distinct_scopes_do_not_overlap`, `broad_forbid_rejects_scoped_requirement` | same names (`effects.oak`) | decided |
| `EffectRows.perform_subset_bound`, `forbids_sound` | same names, as the induction step over any fuel-n sets under the row check at that fuel | decided, bit level |
| (the fuel induction's side conditions) | `bound_step_monotone`, `bound_fixed_point` | decided, bit level |
| `Exhaustiveness.wildcard_is_exhaustive`, `all_constructors_are_exhaustive`, `missing_constructor_is_not_exhaustive`, `adding_arms_preserves_exhaustiveness`, `constructor_membership_drives_coverage` | same names (`patterns.oak`) | decided |
| `PatternAnalysis.counterexample_refutes_exhaustive`, `missing_reachable_is_counterexample`, `redundant_not_useful`, `adding_redundant_preserves_exhaustive`, `refinement_excludes_other`, `unreachable_case_not_required`, `constructor_match_introduces_refinement`, `excluded_constructor_arm_is_unreachable` | same names | decided |
| (properties 1 and 2 of `35-pattern-analysis.md` §12) | `exhaustive_or_counterexample`, `wildcard_matches` | decided, bit level |
| `ADTSemantics.construct_then_dispatch`, `select_result_from_selected_handler`, `select_head_skip`, over the language's own sum types (`30-adts-patterns.md` §5) | `spec/oak/sums.oak`: `unwrap_just`, `unwrap_nothing`, `unwrap_or_is_operand`, `map_inc_keeps_shape`, `map_inc_value`, `or_else_left`, `or_else_right`, `wildcard_after_variant`, `area_box_line`, `area_dot` | decided, bit level (lowered in Oak, under the tag hypothesis) |

### 6.3 Shapes, dispatch, generalization, instantiation

Four more of the checker's and backend's models are restated
(`spec/oak/shapes.oak`, `adts.oak`, `generalization.oak`, `mono.oak`):
record shape satisfaction over field bitsets, with the order laws stated
through a list-to-set function so that they are about order; ADT dispatch
over up to four source-ordered arms, first match, with the value/dispatch
core the pattern laws assume; the generalization decision over its seven
blocking facts, decided exhaustively over every fact set; and generic-ADT
instantiation over a four-variant template, the injectivity law stated
with the premise it needs (agreement at the variant that references the
parameter), which the whole-instance equality implies.

The template of `Oak.Monomorphization` states no constructor result, so
its substitution gives each parameter the argument at its own place.
That is the order a variant without a result takes an instance's
arguments in, and not the only one: a result that names a parameter at
another place gives it the argument of that place
(`30-adts-patterns.md` §9.4). `mono.oak` states that order beside the
template, over a result of up to four indices: where a parameter takes
another place than its own the result names it there and at no earlier
place, and under a result that names each parameter at its own place the
substitution is `substPayload`. These laws have no Lean counterpart yet.

| Lean law | Oak theorem | Rung |
| --- | --- | --- |
| `RecordShape.reflexive`, `empty_required`, `candidate_extension`, `transitive`, `missing_required_rejected`, `required_reverse_iff`, `candidate_reverse_iff`, `representation_irrelevant`, `required_representation_irrelevant` | same names (`shapes.oak`) | decided |
| `ADTSemantics.constructors_disjoint`, `select_head_match`, `select_head_skip`, `select_result_from_selected_handler`, `construct_then_dispatch`, `select_none_of_no_arm` | same names (`adts.oak`); `select_some_of_arm` is the converse | decided, bit level (`select_head_match` control bits first) |
| `GeneralizationSafety.decision_preserves_inferred_type`, `safe_generalizes`, the seven `*_blocks` | same names (`generalization.oak`); `generalized_iff_safe` both directions | decided, exhaustively |
| `Monomorphization.instantiate_length`, `instantiate_tags`, `instantiate_payload_shape`, `substPayload_param`, `substPayload_ground`, `instantiate_injective_on_used` | same names (`mono.oak`) | decided, bit level |
| (the order a constructor result gives; no Lean law) | `place_names_the_parameter`, `place_is_the_first`, `place_in_order`, `subst_placed_in_order`, `subst_placed_exchanged` (`mono.oak`) | decided, bit level |

## 7. Direction

`126-verification-chain.md` maps what each hop from source to object is
worth per target — proved, refined, audited, differential, or trusted —
and where a source-level theorem stops reaching the machine today.

In order of payoff, each reusing a surface that exists:

- **The verifier in Oak.** The aim is a compiler whose semantics, solver,
  and proofs are Oak programs, the language's own laws stated and decided
  by the language. The order of work: the algebras of the language
  semantics first — the type lattice (§6.1), the effect algebra and rows,
  the pattern algebra of `35-pattern-analysis.md` (§6.2), record shapes,
  ADT dispatch, generalization, and instantiation (§6.3; all done) — each
  as an Oak procedure over words with its laws decided,
  the standard library's laws left in Lean; then the solver: the ROBDD and
  the bit blaster of `asm/blast.go` as an Oak program
  (`prove/solver/bdd.oak`: the node table in structure-of-arrays form, an
  open-addressing unique table, a direct-mapped apply cache, an iterative
  apply over an explicit frame stack, and the blaster operation for
  operation the Go one — done as the twin; `oak prove --solver oak` runs it
  beside the Go decider on every bit-level law and requires the same
  verdict with the same node count, which it reaches on the whole corpus;
  both engines carry **complement edges** — an edge is `2·node + c`, the
  complemented edge the negation of the node's function, one terminal for
  `false` — so negation is a bit flip, a function and its negation share
  every node, and `mk` keeps every high edge positive so equal functions
  stay one edge (`Oak.BddComplement` states the laws); the largest
  diagrams of the corpus shrank from 950,634 to 489,317 nodes
  (`effects.oak`) and 1,482,423 to 1,340,606 (`lattice.oak`), the
  cross-check still node for node),
  now the decider `oak prove` runs by default, the Go one replaying the
  winning order as the check on every verdict); then the term lowering
  in Oak (`prove/solver/lower.oak`: the theorem and its callees as a
  syntax table with its types, run by an explicit stack machine — Oak
  admits no unbounded recursion — that builds the terms the way the Go
  lowering does, records and arrays as blocks of leaf terms, floats as
  bit patterns with the arithmetic, `sqrt`, `fma`, and the conversions
  as operation terms (kind 6, folded over known operand bits by the same
  known-bits transfer as the Go constructor), sum
  types with first-match dispatch and the tag hypothesis, under the
  three variable orders, the built terms compacted to what the roots
  reach before solving, and the witness pass run in Oak on the built
  terms; every one of the corpus's 165 bit-level laws is lowered and
  decided in Oak today, node for node the Go decider's counts wherever
  the orders coincide, and every refutation names the counterexample the
  Go decider names; the syntax table itself is built in Oak from the
  law file's bytes — lexer, parser, and serializer — word for word the Go
  front end's over the corpus; and the exhaustive rung runs in Oak over
  the same terms — the domain sized from the types, the assignments in the
  interpreter's order — for every theorem in the subset, 43 of the
  corpus's 50, the Go interpreter confirming each; views of local arrays
  alias the array's leaves, `len` is their constant length, and the
  `is_valid_utf8` builtin is the UTF-8 acceptance automaton unrolled over
  the bytes, so the UTF-8 witness laws decide in Oak; and the protocol
  lowering runs in Oak — `prove/solver/protocol.oak` reads a data-less
  `Name: protocol = { ... }` declaration and synthesizes the state and
  step types and the projected functions the way `compiler/protocols.go`
  does, `assert` a trap obligation, aggregates compared structurally, a
  bare `.Variant` typed by its context — so every one of the corpus's 214
  decided laws decides in Oak: 165 at the bit level, 49 exhaustively, the
  Go decider or interpreter confirming each; and the shell itself is an
  Oak program — `--solver self` reads the file, decides, and prints the
  rows with no Go proof decision on the path, every status the Go ladder's over the
  corpus; and the Lean projection is an Oak program too —
  `prove/solver/lean.oak` renders the theorems, the functions they
  reach, and the types those mention to the extractor's text from the
  raw parse tree, the expression types read back from the serializer's
  run, byte for byte `codegen/lean`'s on every file of the corpus; and
  the protocol invariants and liveness run in Oak — `prove/solver/
  explore.oak` generates the obligations and a probe per protocol as
  source text, lowers the probe to terms and evaluates it on the
  reachable states, and searches the fair traps the way the Go prover
  does, every status the Go ladder's on `spec/oak/machines.oak`; and
  the compiled witness is driven from Oak — `prove/solver/witness.oak`
  writes the driver, spawns the compiler and the binary, and folds the
  exit status — and the guard-exclusivity theorems are generated and
  folded into their advisory rows in Oak as well, so the compiler itself
  is the only Go left on the prover's path; and the prover is the first
  whole program compiled through the verified native backend
  (`94-assembler.md` §9, sixteenth increment; `OAK_SOLVER_NATIVE=1`):
  964 of its functions lowered to machine code the seam checker
  admits and the Oak assembler encodes, 573 of them proven equal to
  their Oak bodies (193 evidence, 198 trusted, no disagreement, the
  plain bodies tallied with the optimizer's transforms skipped; 951
  identity forms at 1e47c540, 598 proven, 228 evidence, 125 trusted,
  the independent trap-domain obligations of 2026-09-17 decided end by
  end and a record's large array fields read and written as memories,
  `94-assembler.md` §9) — their results, the package cells they write, and,
  since the twenty-eighth increment, the span memories they store
  through, compared at a fresh index, a callee's stores reaching its
  caller through the call summary since the twenty-ninth (and a record
  it returns through the caller's frame), the stores of
  a data-dependent loop as loop memory inducted from equal entry
  memories — the C build the oracle with
  identical rows over the corpus — verification carried to the object,
  with the verifier's reach the measure that remains; and the first performance step is
  measured there too: the source-level inliner reaching the prover's
  accessor chains and by-reference records read in place brought the
  native binary from 2–5 times the C build's time to 1.1–1.35 times,
  `94-assembler.md` §9 seventeenth to twenty-fifth increments), so what remains is the self-hosted
  compiler, and the backend lowering and verifying the prover whole; then
  proof certificates — a small checking kernel (clausal steps and
  equational rewrites) proved once in Lean, with the fast solvers untrusted
  producers of certificates, so speed and trust are separated; then an
  inductive prover, which is what the unbounded laws (the list-level layout
  laws, the fact stack, the stream proofs) need. The data layout is the
  method throughout: an algebra stated over words is word-parallel, and the
  solver is the kind of program Oak's layout, SIMD, and proof tools were
  built for.

- **Protocol invariants, further.** §2a covers safety inductively on
  finite domains and over the reachable states otherwise, so a `u32`
  budget is decided; liveness with declared fairness is decided over the
  same reachable states (§2b) and projected to the TLA+ module
  (`112-protocols.md` §1: `fair step`, `eventually from -> target`) for
  TLC. The inductive obligations decide at the bit level over record and
  sum-type parameters, so a machine whose reachable graph is not finite
  still gets its invariant decided when the step is inductive. Next:
  strengthening non-inductive candidates from the reachable states. The Boolean
  transition-model export of the verification experiment already checks
  inductive invariants through certificates; §2a is that check on the
  language's own state.
- **Refinements, further.** `Name: type = u16 where pred` is in
  (`20-types.md` §12): the predicate is a `Bool` expression over `value`,
  checked at construction, carried as extent facts by every binding of the
  type, discharged statically under a literal bound, a postcondition as a
  return type, projected to Lean as a guarded value, and generic over
  integer constants (`IrqId[N: u32]: type = u16 where value < N`, §12.1,
  specialized per application). The discharge reads lower bounds,
  power-of-two divisibility, conjunctions, and constant arguments besides
  the literal upper bound. Next: discharge from a declared theorem, and
  applications over an enclosing template's const parameter.
- **Contracts.** Leading `assert`s of a body are its preconditions; a
  caller discharges them statically or keeps the check. No `requires`
  keyword.
- **Larger decided domains.** Views and spans as the assembler verifier
  already models them, division with its zero-divisor obligation like the
  shift's, and the extent facts for linear bounds, inside the compiler,
  each with its Lean law.
- **A certificate rung.** Landed as `--solver sat` (§3, §4): the clause
  engine, the two LRAT checkers, `Oak.RupCheck`, and the solver written in
  Oak (`prove/solver/sat.oak`) as the rung's default, with clause-database
  reduction, two-watched-literal propagation with a circular replacement
  search that visits every unwatched literal before declaring a unit or
  conflict, minimization, Luby
  restarts, bounded variable elimination at load, failed-literal
  probing before the search (a failed polarity learned as a unit, a
  literal implied by both polarities recorded through two implications
  and their unit, every step a hint chain the checkers accept), and
  subsumption with self-subsuming resolution at load (a clause holding
  another deleted, a clause holding another but for one negated literal
  strengthened through a two-hint addition);
  the encoder's laws
  in `Oak.Tseitin`, its code checked against them by truth table; and the
  clause engine as an Oak program beside `asm/cnf.go`, and the whole rung
  inside the prover written in Oak (`certify.oak`), so `--solver self` runs
  from the law file to a checked certificate with no Go anywhere on the
  path; and the solver's own laws in `Oak.SolverLaws`: a resolvent is a
  two-hint chain implied by its parents, the replayed reasons in trail
  order then the conflict are a chain from the learned clause's negation,
  the analysis's marks over a propagation trail give that condition, and
  reconstruction after elimination models the eliminated clauses. The two
  widest extents rows (`vector_under_offset_bound`,
  `vector_under_literal_bound`) stop at the rung's two-hundred-thousand-
  conflict budget and close at 562,050 and 1,406,520 conflicts; probing
  finds no unit in them (CaDiCaL needs 7 and 112 seconds); `--conflicts N`
  raises the budget for a run, and the solver's output is buffered (it was
  one `write` call per byte: the first of those rows went from 101 to 10
  seconds on the text path). The budget scales with the clause count by
  default, so `vector_under_literal_bound` closes by certificate in the
  corpus (`TestScaledBudgetClosesWideRow`). Subsumption and
  strengthening landed last (`TestOakSATSubsumption`), the last technique
  the notes list ahead of any GPU question. The BDD's failure mode
  is the node budget on multipliers and wide aggregates, which CDCL
  solvers treat routinely. The rung is the one Lean's `bv_decide` already
  runs:
  the bit-blaster emits clauses, an untrusted solver emits an LRAT
  certificate (never DRAT: checking a DRAT proof costs about what solving
  did, while native LRAT checks faster than it solves), and a small
  checker proved once in Lean validates it — solving and trust as separate
  artifacts, the `--cross` rule kept so a race never hides a disagreement.
  The trusted base then narrows to the complete clause encoder. Its raw
  gate lists, supplied-list concatenation with the non-settled final
  clause, and exact 1-based initial RUP database are connected by
  `Oak.TseitinCNF`; `Oak.CNFBuilderTrace` proves that an accepted supplied
  allocation-event projection decodes to a `WellFormedSequence`. The concrete
  `Oak.CNFFinalObligation` proves exact decoded-root outcome and pending-clause
  semantics; `Oak.CNFTermRoot` composes a supplied normalized Boolean
  term/root encoding through that database. The concrete exporter now
  memo-replays the supplied trap/claim terms and independently checks every
  outcome, the exact gate-record/unique-table-memo bijection, allocator
  coverage, gate/clause order and multiplicity, backward operands, and final
  edge-to-literal conversion. Actual Go term/root encoding, bit-blaster
  operation and fold selection, term-memo semantics, trap/claim term-list
  provenance and source ordering, DIMACS construction, and Go-to-Lean
  implementation refinement remain open. GPU solving is
  not this shape — ParaFROST's
  device-side inprocessing pays above megabytes of clauses, and an
  obligation here is kilobytes — but the many small independent
  evaluations (the witness pass, exhaustive enumeration, reachable-state
  exploration) are a kernel of `56-kernels.md`, to be measured before
  built (`docs/notes/provers-2026-09.md`).
- **Temporal properties.** Safety through the invariants above (§2a);
  liveness with declared fairness decided over the reachable states (§2b)
  and stated for TLC through the TLA+ module (`112-protocols.md` §4).
  Next: the every-line reading inside the compiler, and liveness over
  infinite data domains through Lean.
