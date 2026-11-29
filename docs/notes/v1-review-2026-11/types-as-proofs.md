# Types as proofs: the bridge between the language and the prover

Reviewer `types-as-proofs`. Snapshot `specification` @ `6152059b` (`$OAK`); every reproduction re-run with `$OAK_HEAD` (`40d236d3`) using a separate build cache. Probe programs are under `probes/types-as-proofs/` (called `$WORK` below).

## Summary

Oak has one statement form (`theorem`), one predicate-on-a-type form (integer refinements), and several declarations that carry claims (`laws`, `static_assert`, measured ranges, effect clauses, protocols). The decision procedure behind `theorem` is good at what it covers: I verified a ring buffer's capacity invariant, frame and FIFO order over a 320-bit state in under two seconds, and a fuel-bounded binary search over 4 to 16 elements with a checked certificate.

Three things stand between that and "the type system carries the proofs":

1. **Facts enter the compiler without a discharged obligation.** Bounds checks are removed on the word of an unverified Go analysis whose own arithmetic wraps (F1); laws are consumed unproven and mostly never stated to the prover (F4); `static_assert` is checked only by the C compiler and passes the verified native profile (F3); measured constants are proved at whatever value the prover's environment holds (F2).
2. **The prover cannot take the language's own verification constructs**: refined record fields, `Option`/`Result` locals, checked and saturating arithmetic, constant tables, data-dependent loops (F5).
3. **There is no modular specification**: no contracts, loop invariants, representation invariants, lemmas or ghost state, and no specification fact survives a module boundary or appears in the API snapshot (F6, section 5).

The rule Oak already states for refinements, "a check that stays is a runtime check, never a silent assumption" (`20-types.md:946`), is the right one. The recommendation is to make it uniform: every claim becomes an obligation with a recorded disposition (decided, runtime-checked, admitted in `oak.mod`, or rejected), and the bit-level decider that already exists becomes the only authority for removing a check. Appendix E gives the staged plan.

## 1. Scope covered

**Read in full:** `docs/spec/125-verification.md`, `85-discipline.md`; `20-types.md` §10, §11.1a, §12–§12.1; `60-effects-allocation.md` §1–§2b and §10–§13; `55-parallelism.md` §4–§10; `112-protocols.md` §1–§2c, §2b, §5–§7; `10-syntax.md` §3e and §14a; `40-records.md` §6b; `typechecker/refinements.go`, `prove/laws.go`; the clause grammar in `parser/parser.go:4796-5035`, the theorem and refinement grammar (`:5134-5162`, `:5367-5388`).
**Read in part:** `STABILITY.md` (the marks table, searched for every construct below), `token/token.go` (the keyword table), `typechecker/extents.go` (fact kinds, `factsFromConditionAs`, `midpointOf`, assert facts), `typechecker/discharge.go`, `codegen/codegen.go:1990-2074`, `codegen/globals.go:542-571`, `compiler/native_bodies.go:680-790`, `packageapi/semver.go`, `docs/notes/proof-guided-optimization-2026-09.md` §1–§3, `verification-completeness-2026-09.md` §1; headings only of `algebraic-semantics-2026-09.md` and `bounded-memory-regions-2026-10.md`; of `spec/oak`, only `stdlib_sort/main.oak` and the theorem counts per file.
**Ran:** well over 100 `oak prove`, `vet`, `build`, `run` and `mod` invocations in 14 scratch directories.
**Built on, not re-derived:** `type-system.md` F1 (signed index), F2 (refined types entered by literal and arithmetic), F3 (`int` is 64-bit in the prover, 32-bit compiled), F10 (effect-row bypass); `effects-discipline-memory.md` F1, F9, F10, F19; `stdlib-core.md` F6; `testing-infra.md` F3; `OAK80-DIGEST.md`.
**Not reached:** protocol liveness (`eventually`, fairness) and `--synthesize` were not run; generic refinements (`IrqId[N]`) not run; `35-pattern-analysis.md`, `45-representations.md` and `25-type-inference.md` not read (another reviewer reported the exhaustiveness holes); `spec_laws_test.go` and the Lean side were not executed; no Go test was run.

## 2. What is solid

Only what I ran.

- **The ladder's basic contract.** Five small theorems decide or refute in 0.29 s steady state (`$WORK/p01/thm.oak`); refutations carry a concrete assignment (`refuted false_one: counterexample a=4294967295`); a theorem whose callee's `assert` can fire is refuted at the trapping input (`$WORK/p12/pre.oak`, `uses_div_bad`).
- **Aggregates at the bit level.** Theorems over a record holding `[8]u32` plus two `u32` fields, through span-taking mutators and a 9-iteration counted loop, decide in 0.4–1.9 s (`$WORK/q4/ring.oak`, `ring3.oak`).
- **The certificate rung** closes instances the diagram engine gives up on, with the certificate checked by both kernels (binary search, 32 iterations, 16 elements: 19.6 s, `$WORK/q4/bs_n16.oak`).
- **Protocol invariant candidates.** Base and step obligations are generated and decided; a false candidate is refuted with the state (`$WORK/q4/ring_proto.oak`).
- **Typestate.** A wrong-state step is a type error (`OAK-T1101`), reuse of a consumed handle is `OAK-B0111`, a forged handle literal is `OAK-B0121` (`$WORK/p06`).
- **The shape-based discharge is conservative where I probed it.** Refinement predicates with `||`, `!`, `value + 1 < K` or `value * 2 < K` leave the index checked (`$WORK/p02/o_or.oak`). The midpoint rule requires the exact form with divisor at least 2: four mutated midpoints stayed checked (`$WORK/q4/bs_m.oak`).
- **Measured constants on the C lane** stop the program on an out-of-range value (`oak: measured constant GROUPS: 9 is outside 1..8`, exit 134).
- **`oak build --verified`** refuses the unsound elision of F1 (`trusted: a call to read whose body contains the index 6 past [4]`), so the independent check exists; it is not on by default.
- **Refinement facts across a module boundary** are re-derived from the dependency's source: a client indexes `[8]u32` with `lib.Slot` unchecked and its theorem decides (`$WORK/p10/app`).

## 3. Findings

Severity follows the brief. "Reproduces at head" means re-run with `$OAK_HEAD` and a separate `OAKCACHE`.

### F1. The bounds prover's own arithmetic wraps: a guard `n <= 9223372036854775807` removes the bounds check on any fixed array

**critical · CONFIRMED · reproduces at head** (new; distinct from `type-system.md` F1, which is about signed indexes)

```oak
package main

I64_MAX: u64 = 9223372036854775807

Pair: type = struct { table: [4]u32, secret: [4]u32 }

poke: (p: [*]Pair, n: u64, v: u32): () = {
  assert(n <= I64_MAX)
  p[0].table[n] = v
}

main: (): i32 = {
  box: [1]Pair = [1]Pair{ Pair { table: [4]u32{ 1, 2, 3, 4 }, secret: [4]u32{ 11, 22, 33, 44 } } }
  poke(span(&box), u64(6), u32(99))
  i32_bits_u32(box[0].secret[2])
}
```

```
$ oak vet ovf_write.oak            -> no recorded assumptions
$ oak build -o t ovf_write.oak; ./t; echo $?   -> 99      (133 would be the trap)
emitted C:  p.base[...].table.v[ n ] = v;
```

The read form `n <= u64(9223372036854775807) ? p[0].table[n] | u32(0)` leaks `secret[2]` (exit 33, `$WORK/p02/h2_guard.oak`), and so does the refinement `Big: type = u64 where value <= u64(9223372036854775807)` used as an index (`h_overflow.oak`).

Cause: an inclusive bound is stored as `K + 1` in `int64`. `typechecker/extents.go:938` (`bound: rightConst + 1`), `:950` (`leftConst + 1`), and `typechecker/discharge.go:76`, `:88` (`return k + 1`) wrap to the minimum `int64`. A negative bound is below every extent, so the access is recorded as proven: for a refinement by the test `bound > arr.Length` at `refinements.go:253`, for a guard or an `assert` by the literal-bound comparison in `indexUnder` (which I did not read line by line; the behavior above is the evidence).

Which lane catches it: none by default. The native verifier reports it and builds anyway: `oak build --link oak` prints `asm unit main: not verified (a call to read whose body contains the index 6 past [4]) — trusted` and the binary exits 33. `--verified` refuses (exit 1).

Why it matters: memory-unsafe write from safe code, through the guard a careful programmer writes before converting to a signed type. Together with `type-system.md` F1 and F2 and `effects-discipline-memory.md` F1 this is the fourth independent unsound elision found in `extents.go` and `refinements.go` during this review; see F12 for the structural cause.

### F2. A theorem about a measured constant is decided at one value, and that value comes from the prover's environment

**critical for the verification goal · CONFIRMED · reproduces at head**

```oak
package main
GROUPS: u32 (measured: 1, 8) = 4
is_four: theorem () { GROUPS == u32(4) }
below_five: theorem (x: u8) { GROUPS < u32(5) }
wide: theorem (x: u32) { x + GROUPS != x + u32(8) }
main: (): i32 = GROUPS == u32(4) ? 0 | 9
```

```
$ oak prove measured2.oak
decided   is_four: all 1 cases
decided   below_five: all 256 cases
decided   wide: at the bit level (931 BDD nodes; the Oak solver); the Go decider agrees
$ oak prove --witness measured2.oak   -> the same; the two enumerated rows gain "witnessed in the compiled program"
$ oak build -o m measured2.oak; OAK_MEASURED_GROUPS=8 ./m; echo $?   -> 9
$ OAK_MEASURED_GROUPS=8 oak prove measured2.oak
refuted   is_four ... refuted   below_five ... refuted   wide: counterexample x=0
```

All three theorems are false for a value the declared range admits, and the verdict flips with an environment variable of the `oak prove` process.

Spec: `60-effects-allocation.md:389-400`: the constant is "an opaque value of its type with the range as a hypothesis ... a theorem for every value the load may admit ... the proof never names the number", and `:364-368`: "not a compile-time constant".

Cause: `codegen.ConstantScalarGlobals` (`codegen/globals.go:542-571`) does not exclude `decl.Measured`; `compiler.ConstantGlobals` (`compiler/native_bodies.go:746-790`) folds the set through the interpreter, which reads `OAK_MEASURED_<NAME>` (`evaluator/evaluator.go:1496`); `prove/prove.go:1085` hands the result to the decider as constants.

The same set feeds the native lane, so **the Oak-linked executable freezes the build machine's value and never consults the load hook**: with `T[GROUPS - 1]` over an 8-entry table, the C-lane binary returns 80 under `OAK_MEASURED_GROUPS=8` and aborts under `=9`; the `--link oak` binary returns 40 in both cases, and one built with `OAK_MEASURED_GROUPS=8` in the build environment returns 80 when run without it (`$WORK/p07/measured.oak`). The native verdict reads `proven equal to its Oak body (linear normal form 1*T[3] + 0)`.

Why it matters: a `decided` row that is false for admitted inputs is the failure the status ladder exists to prevent, and the two backends disagree on a documented feature. `STABILITY.md:54` marks measured constants "direction", so the fix can still change the surface.

### F3. `static_assert` is checked only by the C compiler: `oak vet` and the verified native profile accept a false one

**high · CONFIRMED · reproduces at head**

```oak
package main
static_assert(u32(1) == u32(2))
main: (): i32 = 0
```

```
$ oak vet sa2.oak                       -> no recorded assumptions            (exit 0)
$ oak build --verified -o v sa2.oak     -> Built sa2.oak -> v (linked by the Oak assembler); ./v exits 0
```

On the C lane the claim is caught, by the C compiler's own message rather than an Oak diagnostic (`$WORK/p04/sa.oak`: `error: 'oak_static_assert_0' declared as an array with a negative size`).

`STABILITY.md:28` marks `static_assert` **frozen**; `40-records.md:345-349` says "It lowers to a C99 compile-time assertion, so a false claim fails the build." The implementation is exactly that lowering (`codegen/codegen.go:2047-2074`) and nothing else, so on a lane that emits no C the claim is never evaluated. Inside a function body the native lane leaves the function to C (`left to the C backend: a call to static_assert`), so `--verified` refuses the body instead.

Second consequence: a package that uses a layout builtin cannot be proved at all. `oak prove` on a file containing `static_assert(size_of[Ring]() == u32(16))` exits 2 with `prove: loading the program in the interpreter: size_of is compile-time layout introspection; unavailable in the interpreter` (`$WORK/p04/sa.oak`).

Why it matters: the only compile-time assertion in the language is delegated to the tool the direction wants to stop depending on, and layout claims (the ABI facts kernels and drivers pin) are invisible to the prover.

### F4. Laws are consumed unproven, and `oak prove` never states a law on a function over a scalar type

**high · CONFIRMED · reproduces at head**

```oak
package main
r := import("reduce")
minus: (a: u32, b: u32): u32 laws { associative, commutative, identity(u32(0)) } = a - b
exact: (xs: []u32): u32 = r.tree(xs, u32(0), minus)
regrouped: (xs: []u32): u32 = {
  out: u32 = 0
  order bounded {
    out = r.reduce(xs, u32(0), minus)
  }
  out
}
main: (): i32 = {
  xs: [4]u32 = [4]u32{ 100, 10, 5, 1 }
  exact(view(&xs)) == regrouped(view(&xs)) ? 0 | 9
}
```

```
$ oak build -o laws laws.oak; ./laws; echo $?     -> 9      (the regrouped result differs)
$ oak prove lawsdir     (the same file as a package)   -> oak prove: no theorems      (exit 0)
$ oak vet --profile strict laws_only.oak   -> "law: minus on u32 declares associative — declared, not checked ..."; "no recorded assumptions"; exit 0
```

- `10-syntax.md:1073-1077` says `oak prove` "states each law as a theorem ... for operators and plain functions alike". `prove/laws.go:55-72` and `:110` generate obligations only when the operand is a *declared record* of integer or `Bool` fields. The spec's own example, `plus: (a: f32, b: f32): f32 laws { ... }`, and every reduction over a scalar get none.
- The decider would refute the scalar law at once if it were stated: my hand-written `scalar_assoc: theorem (a: u32, b: u32, c: u32) = sub32(sub32(a, b), c) == sub32(a, sub32(b, c))` is `refuted ... a=0, b=1, c=1` in 0.2 s, and the true `add32` law is decided (44,395 nodes) (`$WORK/p03/laws_manual.oak`).
- For record operands the generated statement compares two records with `==`, which the bit-level rung refuses (`the body contains a comparison with no parameter operand`), so the law falls back to enumeration and is `open` above 16 bits of operands. A **false** law over a one-byte record, `bsub: (a: B, b: B): B laws { associative } = B { v: a.v - b.v }`, is reported `open`, not refuted; `--cases 20000000` refutes it in 0.16 s.
- Laws are listed by `oak vet` but are not recorded assumptions, so the strict profile and `admit` do not see them.

The spec is candid that a law is "the author's claim" (`10-syntax.md:1070`), and floating-point `+` declared associative is the documented idiom. For v1 that is a freeze decision, not a bug: section 4, R2.

### F5. The theorem decider refuses the constructs a verified Oak program is built from

**high · CONFIRMED · reproduces at head**

Each row is a theorem that is true (or should be refuted) and comes back `open`. All were run on the snapshot and at head.

| Construct in the body | Probe | Message |
| --- | --- | --- |
| Record parameter with a refinement-typed field (`head: Head`, `Head: type = u32 where value < u32(8)`) | `q4/ring_ref.oak` `fifo_two` | `bit-level: parameter r: Ring is not a fixed-width scalar, record, or sum type` |
| Local of type `Option[u32]` (and `Result`, per `stdlib-core.md` F6) | `q4/ring.oak` `pop_preserves` | `the body contains a local of type Option[u32]` |
| `u32_saturating_add`, `u32_trapping_add`, `i32_saturating_add` | `q4/satadd.oak`, `builtins.oak` | `the body contains a call` |
| `u8_saturating_u32` | `q4/builtins.oak` | `the body contains call to u8_saturating_u32` |
| `u32_checked_add(a, b) ? \| .Ok(s) => ... \| .Err(e) => ...` | `q4/builtins.oak` | `the body contains a match scrutinee outside the subset` |
| A callee that indexes a top-level constant array (`T[i]`) | `p12/trapfree.oak` | `a call to pick whose body contains an index into T (not a span parameter)` |
| A conditional, match or bounded quantifier as an operand of `&&` or `\|\|` | `q4/ring3.oak` `pop_capacity`; `p12/pre.oak` `first_is_min` | `a condition that is not a comparison (*ast.MatchExpression)` / `(*ast.QuantifierExpression)` |
| `==` between two records, or between an enum result and a variant (`point_cmp(a, a) == .Equal`) | `p03/laws_manual.oak`, `p08/derive.oak` | `the aggregate l in scalar position` / `a comparison with no parameter operand (its width is unknown)` |
| A data-dependent loop (`while lo < hi`) | `q4/bsearch_thm.oak` | `the body has a data-dependent loop` |
| A `u128` local (known) | `q4/satadd.oak` `spec64_exact` | `the body contains a local of type u128` |

The first row is the sharpest: `125-verification.md:246` gives a refined *parameter* its predicate as a hypothesis, but a refined *field* makes the whole record unusable, so the one mechanism Oak has for a representation invariant and the prover exclude each other. The third to fifth rows mean the arithmetic family `20-types.md` §11.1a recommends for overflow-safe code cannot appear in a theorem. Messages name Go AST node types.

Workarounds that did work: a non-generic sum instead of `Option`; binding a match to a `Bool` local through a helper predicate; field-wise comparison. Appendix C records the cost.

### F6. No specification fact crosses a package boundary or reaches the API snapshot

**high (freeze: the `api.json` format and the SemVer rule) · CONFIRMED · reproduces at head**

Two versions of one library (`$WORK/p10/lib`, `$WORK/p10b/lib`):

```oak
pub Slot: type = u16 where value < u16(8)          // version B: value < u16(16)
pub GROUPS: u32 (measured: 1, 8) = 1               // version B: (measured: 1, 16)
pub low: (x: u16): Slot = Slot(x & u16(7))
pub merge: (a: u32, b: u32): u32 laws { associative, commutative } = a | b     // B: no laws
pub step: (n: u32): u32 forbids { Memory.Allocate } = n + u32(1)               // B: no forbids
pub bounded: theorem (x: u16) { low(x) < u16(8) }                              // B: < u16(16)
```

```
$ oak mod api lib        (version A)
"Slot":    { "kind": "alias",    "type": "alias(u16)" }
"low":     { "kind": "function", "type": "fn(u16)->u16" }
"GROUPS":  { "kind": "value",    "type": "u32" }
"merge":   { "kind": "function", "type": "fn(u32,u32)->u32" }
"bounded": { "kind": "function", "type": "fn(u16)->Bool" }
$ diff of the two snapshots  -> identical
$ oak mod diff api_a.json api_b.json  -> required change: patch; required version: 1.0.1
```

The predicate, the refined return type (the postcondition), the measured range, the laws, the `forbids` clause and the theorem's statement are all erased; a theorem is exported as an ordinary function. `packageapi/semver.go:73-78` says the type string covers "effects"; it does not. `82-package-semver.md` does not mention theorems, refinements or contracts.

Consequences: a client that indexes an 8-entry table with `lib.Slot` loses its elided check, and its theorems may flip, on a release classified as a patch; a client's `forbids` can start failing on a patch; `oak prove app` re-decides the dependency's theorem on every run and prints it under its mangled name (`decided example_dcom_slib__bounded: all 65536 cases`); `oak mod pack` carries no record of what was proved.

### F7. A theorem's meaning changes with the shape of its parameter list

**high (freeze: semantics) · CONFIRMED · reproduces at head**

`125-verification.md:44-45`: "A theorem is the claim that its body is `true` for every assignment of its parameters over their types." `:89-93`: a theorem whose parameters are exactly `(s: NameState, d: NameData)` is instead read "as a claim about the reachable states".

```oak
Ring: protocol = { data { buf: [4]u8, head: u32, len: u32 } ... }
len_only: theorem (s: RingState, d: RingData) { d.len <= u32(4) }
```

```
decided   len_only: invariant: base all 1 cases, step at the bit level (13802 BDD nodes, parameters in blocks)
```

As a universal statement this is false (`d.len = 5`), and the function `len_only` the theorem compiles to returns `false` there. Nothing in the source says which reading applies; renaming a parameter's type switches it.

Today nothing consumes a theorem, so no wrong fact follows. `125-verification.md:1394` and `20-types.md:907-908` plan "discharge from a declared theorem". The day a theorem can be used as a fact, a reachable-states claim used as a universal one is unsound. The reading has to be explicit in the source before that lands, and changing it later breaks every existing invariant theorem (`STABILITY.md:44` marks "invariant theorems" stabilizing).

### F8. An `open` verdict often means "the default engine gave up", and nonlinear arithmetic is out of reach

**medium · CONFIRMED · reproduces at head** (overlaps the prover reviewers; recorded because it decides what a programmer can state)

- Binary search with a 32-iteration budget over `[4]u32`: default run `open ... the bit-level decision exceeded its node budget`, exit 1, 2.1 s. With `--solver sat`: `decided ... an LRAT certificate of 98899 steps`, 2.9 s. The default ladder does not fall through to the certificate rung.
- `u32(a) * (u32(b) + u32(c)) == u32(a) * u32(b) + u32(a) * u32(c)` over three `u8` (2^24 cases) and 16-bit multiplication commutativity: `open` after the diagram and the solver both give up; the run took 2 min 49 s (`$WORK/q4/mul.oak`). The compiled witness driver already exists; enumerating 2^24 cases of a three-operation body natively should take well under a second (my estimate, not measured).
- `oak prove` keeps no verdict cache: the same file took 2.9 s and 3.2 s on consecutive runs.

### F9. A refuted theorem blocks nothing, and theorems are compiled into the executable

**medium · CONFIRMED · reproduces at head**

`$WORK/p01/thm.oak` contains `false_one: theorem (a: u32) { a + u32(1) > a }` (refuted by `oak prove`). `oak build --profile strict` exits 0, `oak vet --profile strict` exits 0 and prints `theorems: 5 declared; oak prove discharges them`. `nm` on the built binary shows the theorem functions. `125-verification.md:808-809` specifies this ("a theorem is never a build error for being open"), but it draws no line between `open` and `refuted`. With `testing-infra.md` F3 (theorems in test files are seen by no tool), a project has no command whose success means "nothing here is known to be false".

### F10. Contracts as leading assertions are direction only

**medium · CONFIRMED · reproduces at head**

`125-verification.md:1396-1398`: "Leading `assert`s of a body are its preconditions; a caller discharges them statically or keeps the check." No code does this (`git grep -i precondition` finds nothing in the compiler). For `half: (a: u32): u32 = div_floor(a, u32(2))` where `div_floor` begins `assert(b != u32(0))`, the emitted C is `oak_assert( ( ((u32)( 2 )) != ((u32)( 0 )) ), "inline:div_floor:1", 5 )`: the discharge is left to the C optimizer. In a theorem the callee is inlined, so the only contract mechanism is whole-program inlining; the refutation message does not say which trap fired or where (`the body traps (a shift count at the width, a failed assert, or a construction outside its predicate) at a=0, b=0`). There is no way to state "this function never traps under P" except `P ==> f(x) == f(x)`.

### F11. The verification surface has no stability mark

**medium (freeze) · CONFIRMED**

`STABILITY.md` has no row for `theorem` declarations and `oak prove` (`125-verification.md`), refinement types (`20-types.md` §12), bounded quantifiers (`10-syntax.md` §3e) or `laws` clauses (`10-syntax.md` §14a). `STATUS.md:214-216` lists the first three as specified, implemented and tested; I found no `STATUS.md` row for the `laws` clause. The one related stability row is "invariant theorems" under protocols (stabilizing). The half of v1 that is "the point" is the half without a mark.

### F12. Derived facts are trusted on the C lane; the independent check is advisory

**medium (structural; the cause behind F1 and three findings by other reviewers) · CONFIRMED by reading and by F1**

- A proven access is recorded as an `IndexProof` whose `ID` is a SHA-256 over the source position and proposition and whose `Witness` is a string such as `"checked refinement predicate"` (`typechecker/extents.go:83-161`, `refinements.go:243-258`). It names a decision; it cannot be re-checked.
- The C backend removes the check on that record alone. The Lean laws cited for it are over natural numbers (`type-system.md` F1), and the Go analysis is not a refinement of them.
- The native verifier re-derives a trap-domain obligation and does detect F1 and the signed case (`the index 4294967294 past [4]`), then builds with the body marked "trusted". Only `--verified` turns the detection into a refusal.

So the facts "derived from types" are as sound as 2,345 lines of pattern matching in `extents.go`, and four independent holes were found in one review. `docs/notes/proof-guided-optimization-2026-09.md:124-128` already states the rule this violates: "analysis derives safe -> useful candidate fact; checked theorem says safe -> semantic license".

### F13. Facts are keyed on the spelling `assert`

**low today, SUSPECTED critical if the C name clash is ever removed · CONFIRMED for the part stated · reproduces at head**

`assertCondition` (`typechecker/extents.go:1057-1066`) matches the identifier `assert`. A program that declares `assert: (c: Bool): () = { }` passes `oak vet`; `assert(n < u32(4))` followed by `T[n]` is emitted as `T.v[ n ]` (unchecked); the C build then fails only because the user's function collides with the runtime helper (`conflicting types for 'oak_assert'`). The native lane treats the call as the builtin. Confirming exploitability needs a build in which the user's `assert` is the one called; I found none. `type-system.md` F13 reports the same class for conversion names.

### F14. Spec statements the implementation contradicts

**low · CONFIRMED**

- `20-types.md:906-908` says a construction can be "discharged by a theorem"; `:1011-1013` says that is not yet implemented.
- `10-syntax.md:1073-1077`: laws stated "for operators and plain functions alike" (F4).
- `packageapi/semver.go:73-78`: effects are part of the snapshot type (F6).
- `40-records.md:348`: a false `static_assert` "fails the build" (F3).
- `60-effects-allocation.md:389`: a measured constant is opaque in proofs (F2).

## 4. Freeze risks

| # | Surface | Why it is painful to keep | Decision and recommendation |
| --- | --- | --- | --- |
| R1 | Implicit invariant-candidate reading of `theorem (s: NameState, d: NameData)` (F7) | A statement's meaning depends on its parameter types; blocks using theorems as facts | Give invariants their own kind word in the slot `theorem` occupies, for example `capacity: invariant Ring (s, d) { ... }`, and read every `theorem` universally. Migrate the corpus now |
| R2 | `laws { associative }` as an unchecked permission, including on floating-point `+` (F4) | A v1 "proof" vocabulary in which the central algebra word may be false | Keep `laws` for claims the prover must decide; require an explicit `admit` line in `oak.mod` for a law that is consumed without a decision; give the floating-point regrouping permission its own word, since the statement is refutable |
| R3 | How a value enters a refined type (`type-system.md` F2) and which integer types may index (`type-system.md` F1) | Tightening after 1.0 rejects programs | Literals enter only when the predicate evaluates true at compile time; arithmetic drops the refinement; indexes are unsigned |
| R4 | `static_assert` semantics (frozen, F3) | "The C compiler is the authority" cannot hold once the native lane is primary | Oak evaluates the condition from its own layout model on every lane; the C typedef stays as a cross-check |
| R5 | Measured constants in proofs and in the native lane (F2) | A proved rule that names the number | Symbolic value under the range hypothesis in every decider; no lane folds it |
| R6 | Theorems are exported as functions (`"kind": "function"`) and are callable (F6) | Erasing proof-only code later removes exports and breaks callers | Record them as kind `theorem`; allow calls only from tests and other theorems across packages |
| R7 | `api.json` and the exact-bump rule carry no contracts (F6) | The format is part of the compatibility promise | Add predicate, refined parameter and result types, effect clauses, laws, measured ranges and theorem statements, with a format version, before 1.0 |
| R8 | `oak prove` flags and status words | `--solver oak\|go\|sat\|self`, `--cross`, `--cnf`, `--conflicts` name implementation twins; `proved` means "Lean accepted it" | Promise only `oak prove [dir\|file]`, `--json`, the exit codes and the status words; mark the rest experimental; redefine `proved` (question 7) |
| R9 | Builtin names that produce facts (`assert`, `len`, `value` in a predicate) are ordinary identifiers (F13) | A user declaration can change what a fact means | Reject declarations of these names |
| R10 | Clause positions | Contract clauses can be added later only if those positions stay errors | Pin with parser tests that an identifier after the signature's clauses, and between a `while` condition and its `{`, is an error with a "reserved" diagnostic (probes c1–c5, c7 and c15 in `$WORK/p09` are parse errors at the snapshot and at head) |
| R11 | The set of trapping operations | A trap-freedom proof is a statement about this set | Publish the closed list (bounds, zero divisor, shift at width, `assert`, refinement construction, trapping arithmetic, protocol legality) as frozen |
| R12 | No name for unbounded integers in specifications | `int` is a machine-sized type that does not compile (`type-system.md` F4) | Decide `int`'s fate with that finding and reserve a name for the mathematical integer |

The reserved-word set is 15 words (`token/token.go:77-93`); every specification word is contextual. That is why R10 is cheap: all the clause forms I tried fail to parse today, and `requires`, `ensures`, `invariant`, `decreases`, `ghost`, `lemma`, `old` and `assume` are all legal user identifiers (probe c10). Clause forms can be added compatibly. Function-like forms cannot be made builtins without the R9 rule: `invariant(i <= n)` inside a loop body is an ordinary call today (probe c6: `undefined variable: invariant`), so a program may already define that name.

## 5. Gaps vs. a 1.0 user's expectations (question 3)

"Compatible later" means the syntax is a parse or type error today, so adding it breaks no valid program.

| Capability | Today | Evidence | Compatible later? |
| --- | --- | --- | --- |
| Preconditions | Absent. Leading `assert` is a runtime check and, inside a theorem, a trap obligation | F10 | Yes as a clause (R10) |
| Postconditions | Partial: a refined integer return type only | `low: (x: u16): Slot` | Yes as a clause; the name of the result needs a binder, not a magic word |
| Loop invariants | Absent in source. The extent analysis infers a fixed family internally; protocols have base and step obligations | `extents.go` `upperBoundsSurviving`; `prove/protocols.go` | Yes (R10) |
| Termination measures | Absent. Canonical counter loops and rank certificates only; anything else is `OAK-D0103`, discharged in Lean through the REPL or admitted | `bsearch.oak`: "the bound hi is reassigned" | Yes |
| Ghost variables, erased proof code | Absent. Theorems are compiled into the binary | F9 | Mostly; a statement-prefix word is risky, a block or kind-slot form is safe |
| Lemma functions | Absent. A theorem called from a theorem is inlined | `p12/pre.oak` `uses_lemma` | Yes (`name: lemma (` is a parse error today), after R1 |
| Quantified specifications over arrays and views | Partial: `forall`/`exists` over 8- and 16-bit binders, executable; refused as an operand of `\|\|`; no view-typed theorem parameter | F5 | Yes (wider binders are type errors today) |
| Frame conditions | Implicit only: the decider compares whole states of fixed size. No statement that a span outside a range, or a global, is unchanged | `ring.oak` `push_frame` is hand-written | Needs an effect vocabulary for global reads and writes; reserve it with R7 |
| Refinement of record and ADT fields | Partial: integer fields only; no predicate over several fields; a refined field blocks the prover | `20-types.md:1011`; F5 | Yes (`struct { ... } where ...` is a parse error today) |
| Representation invariants for `pub(opaque)` types | Absent | `ring.oak`: every theorem repeats `!inv(r) \|\|`; `Ring { head: 99, ... }` is accepted | Yes |
| Specifications across modules | Absent from the API; facts are re-derived from source; dependency theorems re-decided | F6 | **No**: the snapshot format and the SemVer rule must change before the freeze |
| Trap-freedom as a stated goal | Absent | F10 | Yes |
| Generic theorems | Absent by rule (`OAK-V0001`) | probe c14 | Yes |
| Mathematical integers in statements | Absent; `u128` refused | F5 | Needs R12 |
| Induction (unbounded data, recursion) | Absent natively ("needs an inductive prover", `125-verification.md:1368`) | digest | Yes |

## 6. Debt and maintainability

- **Two provers with different standards.** `typechecker/extents.go` and `discharge.go` (2,744 lines) decide by syntactic shape and license code generation; `asm/` and `prove/` decide by bit-blasting with certificates and license nothing. The trusted one is the weaker one.
- **Obligations are source text.** Law obligations are built with `fmt.Fprintf` and re-parsed (`prove/laws.go:75-100`); `IsLawObligation` recognizes them by the name prefix `law_`, so a user theorem named `law_x_associative` is classified as generated, and a user declaration of the same name collides.
- **Decider diagnostics** name Go types (`*ast.MatchExpression`) and lump three trap kinds into one sentence.
- **First run of `oak prove`** prints four C compiler warnings from building the solver (`program.c:2184: returning 'const void *' ...`), 23.5 s.
- **No test pins** a law on a scalar function, a false `static_assert` on the native lane, a theorem over a measured constant with a non-pinned value, or the inclusive bound at the top of `int64`.
- **`oak vet`** reports counts ("2 construction(s) discharged statically"), not the list of elided checks, so a reviewer cannot audit what was removed.

## 7. Recommended work items

Sizes: S ≤ 2 days, M ≤ 2 weeks, L ≤ 2 months, XL more. Probe paths are relative to `$WORK`.

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| TP-01 | Bound arithmetic without wrap | F1 | `p11/ovf_write.oak`, `p02/h2_guard.oak`, `p02/h_overflow.oak` exit 133 on the C lane; a unit test covers `<=` and `>=` at the largest `int64` in both operand orders | S | P0 | – |
| TP-02 | A removed check needs a decided obligation | F12, F1; `type-system.md` F1, F2; `effects-discipline-memory.md` F1 | For every access the extent analysis proves, the compiler states `index < extent` at machine types under the facts it used (loop facts as base and step obligations) and the bit-level decider decides it at build time; undecided keeps the check. The four reviewers' probes trap on the C lane with `extents.go` unchanged; `oak vet --obligations --json` lists each elided check with its evidence; stdlib build time rises by less than 20% with a warm verdict cache | L | P0 | TP-17 |
| TP-03 | Measured constants are symbolic | F2 | `p07/measured2.oak`: all three theorems refuted with a `GROUPS` value in 1..8, independent of the environment; `--link oak` binary returns 80 under `OAK_MEASURED_GROUPS=8` and aborts under `=9` | M | P0 | – |
| TP-04 | `static_assert` evaluated by Oak | F3 | `p04/sa2.oak` fails `oak vet`, `oak build`, `oak build --verified` with one Oak-coded diagnostic; `oak prove p04/sa.oak` loads; a disagreement between Oak's layout model and C `sizeof` fails the C lane | M | P0 | – |
| TP-05 | Laws are obligations | F4 | `oak prove` on `p03/lawsdir` prints `refuted law_minus_associative` with operands; `law_bsub_associative` is refuted without `--cases`; a law consumed by `order bounded` without a decision is a recorded assumption that strict rejects unless `oak.mod` admits it | M | P0 | TP-06 (aggregate `==`) |
| TP-06 | The decider takes Oak's own safe constructs | F5 | `q4/satadd.oak` 10 of 10 decided; `q4/ring.oak` 6 of 6; `q4/ring_ref.oak` `fifo_two` decided with the field predicates as hypotheses; `p12/trapfree.oak`: `pick_total` decided, `pick_total_wrong` refuted; `p12/pre.oak` `first_is_min` decided; `p08/derive.oak` `cmp_*` decided; messages name source constructs | L | P0 | – |
| TP-07 | Explicit invariant declarations | F7, R1 | `len_only` written as a `theorem` is refuted at `d.len=5`; written in the invariant form it reports base and step; `spec/oak/machines.oak` and examples migrated | S | P0 | – |
| TP-08 | Specification facts in `api.json` and in the bump rule | F6, R6, R7 | The two snapshots of `p10` differ; `oak mod diff` reports major for a widened predicate, a removed law, an added reachable effect and a changed theorem statement; theorems have kind `theorem` | M | P0 | – |
| TP-09 | Stability marks and the `oak prove` contract | F11, R8 | `STABILITY.md` has rows for theorems, refinements, quantifiers, laws; `oak prove --json` emits one record per obligation; flags outside the promise print "experimental" in help | S | P0 | – |
| TP-10 | A known-false statement fails the gate | F9 | `oak vet` and `oak build --profile strict` exit non-zero on `p01/thm.oak` naming `false_one`; `open` stays advisory unless `oak.mod` says otherwise | M | P0 | `testing-infra` TI-03 |
| TP-11 | Reserve clause positions and fact-bearing names | R9, R10, R11 | Probes c1–c5, c7 and c15 produce one "reserved for contracts" diagnostic; declaring `assert`, `len` or `static_assert` is an error; `20-types.md` lists the trapping operations as frozen | S | P0 | – |
| TP-12 | Function contracts | section 5 | Appendix E, stage 2 criteria | L | P1 | TP-02, TP-06, TP-11 |
| TP-13 | Loop invariants and variants, with inference | section 5 | Appendix E, stage 3 criteria | L | P1 | TP-12 |
| TP-14 | Record refinements and representation invariants | section 5 | Appendix E, stage 4 criteria | L | P1 | TP-06, TP-12 |
| TP-15 | Quantified view specifications | section 5 | Appendix E, stage 5 criteria | XL | P1 | TP-13 |
| TP-16 | Ghost state, lemmas, specification integers | section 5 | Appendix E, stage 5 criteria | L | P1 | TP-07, R12 |
| TP-17 | Verdict cache and proof manifest | F8, F6 | A second `oak prove` on an unchanged package takes under 100 ms; `oak mod pack` writes statement hashes, statuses and certificate digests; a client checks certificates of a dependency instead of re-solving | M | P1 (P0 if TP-02 lands first) | – |
| TP-18 | Ladder falls through to the certificate rung; compiled enumeration to 2^32 | F8 | `q4/bs_n4.oak` decides without `--solver sat`; the three-`u8` distributivity theorem decides in under 5 s | M | P1 | prover reviewers |

## 8. Open questions for the maintainer

1. **Is a theorem an executable function forever?** Recommended: yes for the present fragment, plus a defined "specification context" (theorem bodies, contract clauses, ghost blocks) where non-executable forms may later be legal; a statement that uses them cannot be called from running code.
2. **What happens to an obligation the prover cannot decide?** Recommended: one rule everywhere. Default profile keeps a runtime check; strict and `--verified` reject; `admit` in `oak.mod` records the exception; nothing is assumed silently.
3. **Is a fixed-size instance acceptable evidence at 1.0?** Recommended: yes, labelled as such (`decided for N=16`), with the general law staying on Lean until stage 3; do not print the bare word `decided` for an instance.
4. **Does `laws { associative }` remain the spelling of the floating-point regrouping permission?** Recommended: no (R2).
5. **Unsigned-only index types?** Recommended: yes; it removes a quantifier from every index obligation.
6. **Which name does the mathematical integer get, and does `int` survive?** Recommended: decide together with `type-system.md` F4 before the freeze.
7. **What does `proved` mean once Lean is not on the path?** Recommended: `decided` for a complete decision procedure with a checked certificate; `proved` for an inductive argument (invariants, lemmas) whose steps were each decided; `checked` for a retained runtime check; `admitted`; `open`.
8. **Does the 1.x promise cover `--solver` and the other engine flags?** Recommended: no.
9. **May `api.json` change before 1.0?** Recommended: yes, now, with a format version.

## Appendix A. Inventory of specification constructs (question 1)

| Construct | Example I ran | Obligation generated | Checked when | If not discharged | Does the compiler use the fact? | Can an unproved fact be used? |
| --- | --- | --- | --- | --- | --- | --- |
| `theorem` | `p01/thm.oak` | The statement; one trap obligation per reachable `assert`, shift, zero divisor, bounds check and refinement construction, under its path condition | `oak prove` only | `open` or `refuted`, exit 1; builds unaffected (F9) | No consumer | No consumer, but the verdict can be wrong: F2; `type-system.md` F3 |
| Bounded `forall` / `exists` | `p12/pre.oak` | None; an executable `Bool` | Wherever evaluated | n/a | No | n/a |
| Protocol invariant candidate | `q4/ring_proto.oak` | `name__base`, `name__step`; reachable-state fallback | `oak prove` | `refuted` with state, or `open` | No | No; reading is implicit (F7) |
| Protocol `eventually`, guard exclusivity | not run | Fair-trap search; one theorem per guard pair (advisory) | `oak prove` | row only | No | – |
| `laws { ... }` | `p03/laws.oak` | `law_<fn>_<law>` only for record operands | `oak prove` | nothing | **Yes**: `order bounded` rewrites `reduce.reduce` to the chain | **Yes** (F4) |
| Refinement type, construction `Name(v)` | `p01/refine.oak` | A guard per construction unless the shape rules discharge it; zero-initialization check | Compile time (discharge), run time (guard) | The guard stays and traps | **Yes**: guard removed; index emitted unchecked | **Yes**: F1; `type-system.md` F1, F2 |
| Refined return type | `low` in `refine.oak` | The body must construct | Compile time | Type error | Yes, callers index through the call | As above |
| `static_assert` | `p04/sa2.oak` | A C typedef | C compile time only | A C error, or nothing | No | n/a; unchecked on the native lane (F3) |
| `assert`, `assert_eq` | `p12/pre.oak` | Runtime trap, always on; trap obligation inside a theorem | Run time; `oak prove` when reached | Trap | **Yes**: statements after it get extent facts | Sound while the check stays; keyed on spelling (F13) |
| Checked, saturating, trapping arithmetic | `q4/builtins.oak` | Runtime result or trap | Run time | Trap or `Err` | No | Not modelled by the prover (F5) |
| Loop bound (canonical counter) | `q4/bsearch.oak` | `OAK-D0103` recorded assumption otherwise | Compile time | Warning; strict rejects; `admit`; Lean through the REPL | The decider unrolls counted loops | `effects-discipline-memory.md` F10: strict certifies some non-terminating loops |
| Safe recursion | not run | Rank certificate; `OAK-D0101`, `OAK-D0102` | Compile time | Error or recorded assumption | Tail calls lowered to loops | `effects-discipline-memory.md` F12 |
| Typestate (static projection, `via`) | `p06/door*.oak` | Type equality on the phantom state; resource flow | Compile time | `OAK-T1101`, `OAK-B0111`, `OAK-B0121` | No optimization consumer | `via unsafe` result identities are trusted by design and recorded |
| Effect clauses and rows | read only | Reachability closure against `forbids`; row checks | Compile time | `OAK-E0101`–`E0105` | No | `effects { }` on an extern is a claim; `type-system.md` F10; `effects-discipline-memory.md` F9, F19 |
| Measured constant | `p07/measured.oak` | Range check at load | Load time, C lane only | Abort naming the range | Prover and native lane fold it | **Yes** (F2) |
| `derive.*` | `p08/derive.oak` | None; generated bodies pass every gate | – | – | – | No law is generated; hand-stated `derive.equal` laws decide, `hash` and `compare` laws stay `open` |

## Appendix B. Derived facts, their checkers and their artifacts (question 2)

| Fact | Derived by | Consumed by | Independent check | Known holes |
| --- | --- | --- | --- | --- |
| Index in extent | `typechecker/extents.go` (guards, loop conditions, asserts, declarations, midpoint, masks) | C backend: unchecked subscript. Native lane: `IndexProof` IDs | Native verifier re-derives; advisory unless `--verified` | F1; `type-system.md` F1; `effects-discipline-memory.md` F1 |
| Value in a refinement's range | `refinements.go`, `discharge.go` | Guard elision; unchecked index; hypothesis for a refined theorem parameter; Lean hypothesis | None on the C lane | `type-system.md` F2; F1 |
| Exhaustiveness | `typechecker/pattern_analysis.go` | Match lowering | Bounded Oak laws over an 8-case universe; Lean model | `adt-patterns-records.md` |
| Borrow exclusivity | `borrowchecker` | The C backend emits no `restrict` or no-alias annotation (I checked `codegen/`); the consumers are the prover's memory model and the Lean extraction | None | `borrowing-ownership.md`: a hole makes a proof wrong, not the C binary |
| Effect subsumption | `compiler/effects.go` | `forbids` verdicts | Bounded Oak laws; Lean model | `effects-discipline-memory.md` F2–F9 |
| Termination and stack bound | `discipline` | Strict gate; tail-call lowering; unrolling in the decider | Lean statement emitted by the REPL's `:lean` | `effects-discipline-memory.md` F10–F13 |
| Typestate | Resource resolution and flow | Type errors; no trap in the static projection | Lean calculus, not a refinement of the checker | None found by my three probes; the flow checker is `borrowing-ownership.md`'s area |
| Law | The author | Reduce lowering | None | F4 |
| Layout | The C compiler | `static_assert` | None on the native lane | F3 |

**Artifacts a third party can check today:** the Lean projection (`oak prove --lean`, `oak build --lean`); DIMACS formulas (`--cnf`); the session obligations the REPL writes as Lean propositions; `--synthesis-json`. LRAT certificates are checked in process by two kernels and not written out. `IndexProof` records, the native verdict cache and `oak vet`'s counts are internal. There is no per-package proof manifest.

## Appendix C. End-to-end attempts (question 4)

### C.1 Binary search over a `[]u32` view (`$WORK/q4`)

| Goal | Result | Where it stops |
| --- | --- | --- |
| Memory safety of `xs[mid]` in the natural `while lo < hi` loop | Derived with no annotation: emitted as `( xs ).base[ mid ]` | Nothing, but the license is F12's |
| Termination | Not expressible | `OAK-D0103: the bound hi is reassigned inside the loop body`; strict rejects. The only routes are a hand-written Lean ranking proof or `admit OAK-D0103` |
| Functional correctness, natural loop | `open` | `parameter a: [4]u32 is not a finite scalar ...; bit-level: the body has a data-dependent loop` |
| Functional correctness after rewriting to a counted loop with an iteration budget | **Decided**: a hit holds the key, a miss on sorted input means absence, result in range. `[4]u32`, budget 3: 0.5 s | Three costs below |

Costs of the rewrite:
1. The bounds check comes back (`oak_view_index_u32( xs, (u64)( mid ) )`): the invariant `hi <= len(xs)` cannot be stated, and the inferred one is lost when `lo < hi` moves from the loop condition into the body. The form the prover accepts and the form the bounds analysis accepts are different programs.
2. With the budget a general function needs (32), the default run is `open` (node budget). `--solver sat` decides 4, 8 and 16 elements in 2.9, 6.7 and 19.6 s.
3. Each theorem is an instance for one length, with sortedness written out element by element. There is no statement over all views.

### C.2 Saturating add (`$WORK/q4/satadd.oak`)

Decided in 0.75 s total: the exact specification against `u64` arithmetic for `u32`; monotonicity; commutativity; identity; associativity at 32 and 64 bits (556,687 nodes).
Stopped: agreement with `u32_saturating_add`, `u64_saturating_add`, `i32_saturating_add` (`the body contains a call`); the exact 64-bit specification (`a local of type u128`).

### C.3 Ring buffer push and pop with a capacity invariant (`$WORK/q4/ring*.oak`)

| Approach | Result | Where it stops |
| --- | --- | --- |
| Record plus hand-written `inv(r)` and hand-written preservation theorems | Decided: constructor establishes; push and pop preserve; push succeeds exactly when there is room; frame of the head element; push then pop on empty; FIFO order of two; pop returns the oldest; nine pushes fill and the ninth is refused. 0.4–1.9 s | `Option[u32]` result; a conditional under `\|\|`; the invariant is not attached to the type, so every theorem repeats `!inv(r) \|\|`, nothing obliges a new mutator to preserve it, and `Ring { head: 99, ... }` is accepted |
| Refined fields (`head: Head`, `len: Len`) | Builds; five of six constructions discharged statically; indexes unchecked | The record cannot be a theorem parameter (F5); a relation between two fields cannot be written; `Len(n - u32(1))` keeps its guard when `n` was bound as `u32` |
| `protocol` with `data` and an invariant candidate | Decided with generated base and step obligations; false candidate refuted, 1.1 s | Only for `protocol` declarations; payloads limited to scalars and small records; the implicit reading (F7) |
| Any | – | Capacity is fixed in the type (theorems are monomorphic); nothing covers the concurrent rings, where `stdlib-core.md` F1 found a capacity-one defect that an invariant over the real push and pop would have refuted |

The three attempts say the same thing: bounded, whole-state, inlined verification works and is fast; the missing parts are the ones that make a proof modular (contracts), unbounded (invariants, quantifiers) and attached to a type (representation invariants).

## Appendix D. Comparison with other verification languages (question 5)

From my knowledge of these systems, not from measurements in this review.

| System | Specification surface | Automation | Ergonomics | Check speed | What Oak should take |
| --- | --- | --- | --- | --- | --- |
| Dafny | `requires`, `ensures`, `invariant`, `decreases`, `modifies`/`reads`, ghost state, lemmas, unbounded quantifiers, subset types | SMT (Z3) over unbounded integers; modular per method | Rich, but proofs can break when unrelated code changes | Seconds per method; timeouts are common | Modular checking against a callee's contract; lemmas; `decreases` |
| F* | Dependent and refinement types, effect-indexed specifications, tactics | SMT plus tactics | Powerful, expert-oriented; recorded hints to replay proofs | Variable | Effects as the carrier of proof-only code; replayable evidence (TP-17) |
| Liquid Haskell | Refinement types, measures over data, reflection | Refinement inference from a set of qualifiers; SMT in a decidable fragment | Low annotation burden | Seconds to minutes per module | Inference of invariants from templates: Oak's extent facts are a fixed qualifier set, and `--synthesize` is the same algorithm for protocols |
| SPARK / Ada | `Pre`, `Post`, `Contract_Cases`, loop invariants and variants, type predicates and invariants, range subtypes, `Global` and `Depends`, ghost code | Several SMT solvers; per-check timeouts | Named assurance levels from flow analysis to full functional proof; contracts are executable | Minutes to hours at high levels | Assurance levels as profiles; absence of runtime errors as the first proof goal; executable contracts with a runtime-check fallback |
| Verus | `requires`, `ensures`, `invariant`, `decreases`; specification, proof and executable modes; linear ghost state | SMT with conservative quantifier instantiation; separate bit-vector and nonlinear procedures chosen per assertion | Rust ownership gives framing for free | Designed for fast checks | The three-mode discipline with erasure; ownership as the frame rule; per-assertion choice of procedure |
| Prusti | `requires`, `ensures`, type invariants, pure functions, pledges for reborrows | Permission logic through Viper | Proves absence of panics with no annotation | Slower | The zero-annotation default; pledges when borrowed returns land (#107) |
| Whiley | `requires`, `ensures`, loop `where`, type invariants `type nat is (int x) where x >= 0` | Its own generator; SMT | Value semantics keep specifications simple | Moderate | Type invariants in the `where` position Oak already uses |

What Oak's design makes easier than in those systems:

- **Fixed-width, total wrapping arithmetic** puts straight-line code in a decidable theory with checkable certificates and concrete counterexamples that replay in the compiled program (`--witness`). No other system above has both by default. The cost is multiplication and division.
- **No hidden allocation and explicit storage** remove most heap reasoning; a view (`[]T`) is a read-only frame and a span (`[*]T`) names exactly what may change.
- **Effects** already separate pure functions, so a function usable in a specification needs no second declaration kind.
- **The strict profile's bounded loops** make unrolling a complete procedure for small constant bounds, with no invariant.
- **Protocols** make the model and the code one declaration, with invariants and liveness decided natively.
- **A construction that is not discharged stays a runtime check.** This is SPARK's executable-contract idea already built in; it is the rule to generalize.
- **Monomorphization** keeps polymorphism out of every obligation.
- **The native translation-validation chain** can carry a source theorem to machine code, which none of the others attempt.

## Appendix E. Recommended specification surface and staged plan (question 6)

**One rule.** Every claim the compiler can read becomes an obligation with a statement at machine types, an origin, and exactly one disposition: `decided` (static; the check is removed or the fact usable), `checked` (the runtime check stays; the fact is usable after it), `admitted` (a line in `oak.mod`; a recorded assumption), or rejected. `oak vet --obligations` lists them; `oak prove` discharges all of them, not only theorems.

| Stage | Content | Decisions needed before the freeze | Acceptance | Size |
| --- | --- | --- | --- | --- |
| 0. Sound and uniform (no new syntax) | TP-01 to TP-11: the obligation ledger; removed checks need a decision; laws, `static_assert`, measured constants under the rule; decider coverage; explicit invariants; API facts; marks | R1–R11 | Every reproduction in section 3 gives the listed result; `oak vet --obligations --json` on `stdlib/` lists every elided check with status `decided` | about 3 months with items in parallel (my estimate: two L items, five M, four S) |
| 1. Trap freedom as a level | A profile in which every trap obligation of a package must be `decided` or admitted; the zero-annotation guarantee | R11; name of the level | `oak build --profile <level>` on a 500-line package reports each undecided trap with its location; `bytes` and `endian` pass | M, after stage 0 |
| 2. Function contracts | `requires { P }` and `ensures (r) { Q }` clauses after the effect clauses. `P` is an obligation at each call (decided, else runtime check, else error under strict); `Q` is an obligation on the body and a fact for callers; a theorem uses a callee's contract instead of inlining it. Frames come from parameter modes | Whether leading `assert`s remain preconditions (recommended: no, only the clause); the result binder; `old` restricted to scalars and fixed-size values | `div_floor` with `requires { b != u32(0) }`: the constant call emits no check; a client theorem over a 200-line callee decides in the time of its contract; `oak mod diff` classifies a strengthened precondition as major | L |
| 3. Loop invariants and variants | `while c invariant { I } decreases { m } { ... }` generates base, step and exit obligations with the protocol generator; a decided variant satisfies the strict profile; the extent analysis and `--synthesize` propose invariants from templates, each checked | Clause order; whether an undecided invariant is a runtime assertion per iteration (recommended: yes) | `q4/bsearch.oak` unchanged except for two clauses: strict passes, `xs[mid]` is unchecked, and `search(xs, key) <= len(xs)` is decided for every length in under 2 s | L |
| 4. Invariants on data | `struct { ... } where pred` and an invariant on a `pub(opaque)` type: an obligation at construction and at each `pub` function's exit, a hypothesis at entry and for theorem parameters | The binder for the record; where the invariant may be broken (recommended: inside the declaring package, between `pub` boundaries) | Ring buffer: `Ring { head: 99, ... }` is rejected or trapped; `fifo_two` decides with no `inv` hypothesis; adding a mutator that breaks the invariant fails `oak prove` | L |
| 5. Unbounded statements | Quantifiers over view indexes in specification contexts, decided by instantiation for the array-property fragment; `lemma` declarations used by name; ghost locals and blocks, erased; a mathematical integer in specification contexts; structural induction | R12; the specification-context rule (question 1) | Binary search completeness on sorted input decided for every length; `varint` round trip stated over the library without Lean | XL |

Stages 2 to 5 use syntax that is an error today, so they can follow the freeze if stage 0's reservations are in place. Stage 0 cannot: each of its items changes what an existing program means or what an existing artifact contains.

## Outside my scope

- **Derive.** The example at `83-modules.md:538-540` (`Point: type = struct { x: i32, y: i32 }` with `point_hash: (v: Point): u64 = derive.hash`) fails to type-check at the snapshot and at head: `__derive_hash_Point:0:6: cannot widen i32 to u64` (`$WORK/p08/derive_spec.oak`).
- **Diagnostics.** A parse error from `oak vet` on `helper: lemma (x: u8) { x == x }` ends with `unknown REPL command: u8 (valid: exit, quit, help, ...)` (`$WORK/p09/c9.oak`).
- **Prover output.** The first `oak prove` in a fresh cache prints C compiler warnings from the solver's own build.
