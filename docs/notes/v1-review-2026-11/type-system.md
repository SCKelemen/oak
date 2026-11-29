# Type system and inference: v1.0.0 readiness review

Reviewer `type-system`. Snapshot: `specification` @ `6152059b` (`$REPO`, CLI `$OAK`).
Head re-check: every reproduction below was re-run with `$OAK_HEAD` (`40d236d3`). All 323 probe verdicts are identical at head, so
**every finding reproduces at head unless it says otherwise**. Two things changed at head (commit `2c9142b8`, #831) and are marked.

Probe corpus and raw results (absolute paths):

- programs: `probes/type-system/probes/` (`s/` must-reject, `a/` must-accept, `q/` generics and unknown names, `t1/` audit sites), plus `.../agents/type-system/intmodel/`, `.../refine/`, `.../prove1/`, `.../perf/`, `.../mods/`
- results: `.../agents/type-system/results-snap.txt` and `.../agents/type-system/results-head.txt` (one line per probe: name, expectation, verdict, first diagnostic)
- harness: `.../agents/type-system/bin/probe.sh` (`oak vet`, then `oak build -o`, then runs the binary; `USE_HEAD=1` selects `$OAK_HEAD`)

## 1. Scope covered

**Read in full:** `docs/spec/20-types.md`, `docs/spec/25-type-inference.md`, `docs/type-system-v1-audit.md`, `docs/spec/STABILITY.md`;
`typechecker/unification.go`, `hm.go`, `lattice.go`, `lattice_identity.go`.
**Read in part:** `docs/spec/10-syntax.md` (§1–§14), `60-effects-allocation.md` §1–§2a, `STATUS.md` (type rows), `15-diagnostics.md`;
`typechecker/typechecker.go` (type definitions and every `Equals`, `CheckProgram`, `predeclareFunctionSignature`, prefix/infix checking,
call argument checking, declarations, `isAssignable`, record definitions, both `parseTypeExpression` copies), `extents.go` (fact
derivation and `indexUnder`), `mono.go` (`FixedWidthName`, `recordArithmetic`), `compiler/compilation.go` (options),
`target/target.go` (`DataModel`), `spec/lean/Oak/ExtentsRefinement.lean` (`indexUnder_sound` statement), the #831 diff.

**Ran:** 323 probe programs (271 must-reject, 47 must-accept, 5 unlabelled integer-model checks) through `oak vet`, `oak build`
and the built binary, on both compilers; `oak prove` on four theorem files; a timing series over eight generated input shapes;
a two-package module probe.

**Did not get to:** GADT index equality solving beyond one acceptance probe; `regions.go`, `resource_*.go`, `ffi.go`, `gadt.go`
internals; pattern usefulness beyond exhaustiveness; the interpreter and the native lanes were not compared for these findings;
`type_universe.md` was only skimmed (it is superseded by `20-types.md` per `LEGACY_RECONCILIATION.md`); no Go test was run.

## 2. What is solid (each line is backed by probes that behaved correctly)

- **Fixed-width integer discipline.** Literal range is enforced for every width in every context (declaration, argument, field,
  array element, return, operator peer, constructor, pattern; 32 of 36 probes, the other four are F3 and F16). No implicit narrowing between fixed widths in 20 flow
  positions. No mixed signedness in arithmetic, ordering, equality or arm joins (11 of 12 probes; the twelfth uses `uint`, F4). Bitwise is unsigned-only and same-width.
- **No int/float/Bool mixing** (24 of 25 probes rejected; the 25th, `f32 + f64`, is implicit float widening that §11.3.4 allows).
- **Nominal identity.** Same-shape structs, reordered structs, phantom instantiations (`Idx[Thread]` vs `Idx[Timer]`), same-constructor
  ADTs, and same-named types in two packages (module-qualified: `example.com/ident/a.Token` vs `.../b.Token`) are all distinct.
- **Value flow.** Nothing flows into `any`; arm joins of different types are rejected ("semantic join … has no implicit
  representation"); views, spans and owned arrays never coerce; element types never reinterpret; const-generic lengths must agree.
- **Function values.** Arity, parameter and result types must be identical; no implicit variance; a variadic function is not a fixed
  `[]T` function (audit T1 site fixed).
- **Shape-constrained generics** check the body against the constraint and the argument against it (`OAK-T0104`).
- **Refinements, variable flows.** A base *variable* cannot enter a refined type by declaration, assignment, field assignment,
  span store or payload; zero-initialization outside the predicate is `OAK-T0602`. (Literals and arithmetic are the holes: F2.)
- **Effect rows** at argument and declaration positions; unrowed values fail closed.
- **Checker cost** is flat (0.10 s) for nested generic calls (depth 20), nested conditionals (24), nested type applications (16)
  and an 800-member intersection.

## 3. Findings

Severity: critical = unsoundness / memory-unsafety from safe code / miscompile; high = blocks a 1.0 user or a freeze.

### F1. A signed index under an upper-bound-only guard is emitted unchecked: out-of-bounds read and write from safe code

**critical · CONFIRMED · reproduces at head**

```oak
P: type = struct { a: [4]u8, b: [4]u8 }
minus: (k: i32): i32 = k - 2
main: (): i32 = {
  p: P
  i: i32 = minus(1)
  i < 4 ? { p.b[i] = 99 } | {}
  i32(p.a[3])
}
```

`$OAK build -o oobw oob_write.oak && ./oobw; echo $?` prints `99`: the store to `p.b[-1]` overwrote `p.a[3]`.
`oak vet` prints `no recorded assumptions`. Emitted C: `if ( i < 4 ) { p.b.v[ i ] = 99; }` with `i32 i`.
Read variant (`intmodel/oob_read.oak`) exits 77, the value of a neighbouring `secret` field; loop variant
(`while i < 4 { total = total + p.open[i]; i = i + 1 }` started at -4) exits 100, the sum of four secret bytes.

Cause, two parts:
- `typechecker/typechecker.go:4521` admits any integer type as an index ("Index should ideally be unsigned, but we allow any
  numeric for now"). Spec: `25-type-inference.md` §3a says an index "is `u32`".
- `typechecker/extents.go:933` records `i < K` as an index bound for any local binding, and `extents.go:1486` discharges the access
  from that bound alone. Nothing requires `0 <= i`.

Without a guard the access stays checked and traps (`oak_index(xs.v, 3, (u64)( j ))`, `intmodel/int_index_neg_dyn.oak` exits 133),
so the hole is the elision, not the check.

The cited proof does not cover this. `Oak.ExtentsRefinement.indexUnder_sound` (`spec/lean/Oak/ExtentsRefinement.lean:279`) is stated
over an environment of naturals (`env.len name : Nat`, `Shape.value env : Nat`), so the law is true in the model and false for a
signed machine integer. `STATUS.md` row "Extent facts / bounds-check elision" is marked proved.

Why it matters: this is the memory-safety guarantee of the safe subset, broken by an ordinary guard clause.

### F2. Refined types can be entered without the checked construction; the resulting index is emitted unchecked

**critical · CONFIRMED · reproduces at head**

```oak
Slot: type = u16 where value < u16(8)
P: type = struct { table: [8]u8, secret: [8]u8 }
main: (): i32 = {
  p: P = P { table: [0, 0, 0, 0, 0, 0, 0, 0], secret: [61, 62, 63, 64, 65, 66, 67, 68] }
  s: Slot = Slot(7)
  t: Slot = s + s
  i32(p.table[t])
}
```

Exit code `67` (= `secret[6]`): `s + s` is 14, typed `Slot`, and `p.table[t]` is emitted as `p.table.v[ t ]`.
Other entries, all in `.../agents/type-system/refine/`:

| Program | What is accepted | Exit |
| --- | --- | --- |
| `rf_literal.oak` | `s: Slot = 14` | 67 |
| `rf_arith_direct.oak` | `p.table[s + s]` | 67 |
| `rf_param_literal.oak` | `at(p, 13)` for a `Slot` parameter | 66 |
| `rf_write.oak` | `s: Slot = 15; p.table[s] = 99; i32(p.secret[7])` | 99 (out-of-bounds write) |
| `s/f08`, `s/f17`, `s/f20` | `R { p: 0 }`, `xs[0] = 0`, `[0, 0]` for `Pos: type = u8 where value > u8(0)` | accepted |
| `s/f18`, `rf_identity.oak` | `identity[Slot](x)` with `x: u16` | accepted; traps at run time |

Spec: `20-types.md` §12: "A base value becomes refined only through the checked construction `Name(v)` … Nothing else produces a
refined value", and "arithmetic on it all drop the refinement".
Cause: `typechecker/typechecker.go:1791` returns the expected type, refinement included, for any literal that fits the base width;
`typechecker.go:2196` (`promoteNumericTypes`) returns the left operand's type, refinement included, when both names match.
No test pins the literal form (`compiler/e2e_refinement_test.go` always constructs).

### F3. `oak prove` decides theorems with a 64-bit `int`; the compiled program uses a 32-bit `int`

**critical for the verification goal · CONFIRMED · reproduces at head**

```oak
no_wrap: theorem () {
  x := 2147483647
  x + 1 > x
}
main: (): i32 = {
  x := 2147483647
  x + 1 > x ? 0 | 7
}
```

```
$ oak prove intw2.oak            → decided   no_wrap: all 1 cases        (exit 0)
$ oak build -o t intw2.oak; ./t  → exit 7   (the same expression is false)
$ oak prove --witness intw2.oak  → refuted   no_wrap: the compiled program disagrees with the interpreter
```

`x := 5` has type `int`, the default for a literal without context, so this is the default path, not an exotic one.
Cause: `compiler/compilation.go:249` defaults `IntSize: 64`; only `WithTarget` (`compilation.go:299`) sets the target's width, and
`target/target.go:61` returns 32 for `int` on every target. `oak build`, `oak run` and `oak test` call `WithTarget`;
`oak prove` (`prove_cmd.go:124`, `:391`), `oak vet` (`internal/pkgargs/pkgargs.go:162`), `oak doc`, `oak mod api` and the REPL do not.
Second symptom: `main: (): i32 = { x: int = 2147483648; 0 }` passes `oak vet` and fails `oak build` with `OAK-T1501`.

### F4. The machine-sized types `int`, `uint`, `ptr`, `uptr` are specified and type-checked but cannot be compiled

**high (freeze) · CONFIRMED · reproduces at head**

- `main: (): i32 = { x: int = 5; 0 }` → `error: use of undeclared identifier 'oak_int'` from the C compiler. Same for `uint`,
  `ptr`, `uptr`, and for parameter and return positions (`intmodel/int_local.oak`, `uint_local.oak`, `ptr_local.oak`, `int_param.oak`).
- 0 of 183 `.oak` files under `stdlib lib examples spec prove` name one of these types in an annotation.
- `x := 5` gets type `int` and is emitted as `i32`, but is not assignable to `i32`: `twice(x)` → `expected i32, got int`; the same
  for `y: i32 = x` and for returning `x` from an `i32` function (`a/k26`, `intmodel/int_to_i32.oak`, `int_assign_i32.oak`, `int_return.oak`).
- Mixed arithmetic narrows silently: `x := 300; b: i8 = 1; w: i8 = x + b; i32(w)` is accepted and exits `45`
  (`intmodel/int_narrow_i8.oak`). `getBitWidth` returns 0 for `int`, so `promoteNumericTypes` picks the fixed-width operand.
- Any constant shift on `uint` is rejected: `x: uint = 1; y: uint = x << 3` → `shift count 3 out of range for uint (width 0)` (`a/k24`).
- There is no conversion vocabulary to or from these types (`checkNarrowingFunction` admits `u8..u128`, `i8..i64` only).

### F5. Unknown type names are accepted as ADTs: C failures, silently different types, and broken forward references

**high · CONFIRMED · reproduces at head** (the known decision (b); these are its measured consequences)

The fallback is `typechecker/typechecker.go:6301` and its copy at `:6491` (`// Assume it's an ADT type`).

| Consequence | Program (in `probes/` or `probes/q/`) | Result |
| --- | --- | --- |
| C compiler error | `x: Strng` (zero-init), `f: (s: Strng): u32 = 5` (never called), `Option[Strng]`, `P: type = struct { a: u23 }`, `x: i128` | `oak vet` passes; C fails (`unknown type name 'oak_Strng'`, `undeclared identifier 'oak_i128'`, `OAK_UNSUPPORTED_RECORD_LAYOUT(oak_P)`) |
| Rejected, wrong reason | `x: Strng = "hi"`, `flag: bool = true` | `expected type Strng, got string`; `expected type bool, got Bool` |
| Silently a new type | `t: Idx[Thred]` with `Thred` undeclared (`u13`) | builds and runs |
| Resolves to a backend-internal C type | `x: arr_u8_4` when the program also has a `[4]u8` (`u18`) | builds and runs |
| Never reported | unknown name inside an uninstantiated generic (`u12`) | builds and runs |
| Type parameter typo | `first[T]: (a: T, b: U): T` (`u11`) | `expected U, got Bool` at the call |
| **Forward reference breaks** | `Outer: type = struct { inner: Inner }` declared before `Inner` (`fwd01`) | `record literal: field inner expects Inner, got Inner` |
| Same, ADT payload | `Msg: type = \| Data: Body` before `Body` (`fwd02`) | `variant Data payload: expected Body, got Body` |
| Masks internal resolution failures | `quad[T]` returning `Pair[Pair[T, T], Pair[T, T]]` (`q12`); `Box[Option[u8]]` literal (`q11`) | `expected Pair_u8_u8, got Pair_u8_u8`; `ADT type Option_u8 not found` |

The forward-reference rows contradict `STATUS.md` "Order-independent package scope" and are the single-file form of issue #91.
Arity is not checked either: `x: Option[u32, u32]` and bare `x: Option` are only caught through their initializer (`s/g07`, `s/g08`).
Fix design and estimate: §3.1 below.

### F6. Polymorphic recursion makes the checker run without bound

**high · CONFIRMED · reproduces at head**

```oak
Wrap[T]: type = struct { inner: T }
grow[T]: (x: T, n: u32): u32 {
  w: Wrap[T] = Wrap { inner: x }
  n == 0 ? 0 | grow(w, n - 1)
}
main: (): i32 = { _ = grow(u8(1), 3); 0 }
```

`oak vet q03_poly_recursion.oak` at the snapshot was at 8.7 GB resident after 3 min 06 s when I killed it; at head it is still
running at a 20 s kill-timeout. `typechecker/genericfn.go` has no instantiation depth or count limit. An editor running the
checker on this file takes the machine down.

### F7. Infinite-size types are accepted; one form crashes the compiler

**high · CONFIRMED · reproduces at head**

- `Option[T]: type = | Some: T | None` and `Chain: type = struct { next: Option[Chain], n: u8 }` with `c: Chain` →
  `fatal error: stack overflow` (Go runtime, not a diagnostic) in `compiler/closures.go:118–260`
  (`captureTypes.spelling` ↔ `captureTypes.plain`), reached from `specializeCapturingLiterals` (`s/i06`).
- `List: type = struct { head: u32, tail: List }`, mutually recursive structs, `S: type = struct { kids: [2]S }`,
  `Tree: type = | Leaf | Node: Tree`, and the alias cycle `A: type = B; B: type = A` all pass `oak vet` and fail in the C compiler
  (`s/i01`–`i05`).

### F8. Record shapes in value positions and record composition type-check and then fail in C

**high · CONFIRMED · reproduces at head**

`20-types.md` §5.1, verbatim (`a/k23`):

```oak
u8_ab: type = { a, b: u8 }
AB: type = struct { a: u8, b: u8 }
BA: type = struct { b: u8, a: u8 }
sum: (v: u8_ab): u8 = v.a + v.b
main: (): i32 = { x: AB = AB { a: 1, b: 2 }; y: BA = BA { b: 4, a: 3 }; (sum(x) == 3 && sum(y) == 7) ? 0 | 1 }
```

→ `error: passing 'oak_AB' to parameter of incompatible type 'oak_u8_ab'`. The checker rule is
`representationPreservingAssignable` (`typechecker.go:4862`); no lowering exists for it.
- Two named semantic records are interchangeable in the checker and then fail the same way: `Meters`/`Feet` (`s/r04`).
  §5 says "Named record types remain nominal in ordinary value positions"; the second §5.1 says a semantic record "named or not"
  is structural. The spec contradicts itself here.
- `Point3: type = Point2 & { z: i32 }` then `Point3 { x: 1, y: 2, z: 3 }` → `field designator 'x' does not refer to any field in
  type 'oak_Point3'` (`a/k12`; §7).

### F9. `any`, `never`, intersections and zero-field structs are admitted as value types

**high · CONFIRMED · reproduces at head**

- `x: any`, `x: never`, `v: A & B` (two structs), `Box: type = struct { v: any }`, `[4]any`, `Option[any]`, a `never` parameter:
  all pass `oak vet`, all fail in C (`s/y03`, `y04`, `y09`, `y11`–`y13`, `y16`).
- `n: never; x: u32 = n` type-checks (`s/y06`): the checker lets a zero-initialized binding inhabit the bottom type.
- `Marker: type = struct { }` is canonicalized to unit (`typechecker.go:5536`), so two "distinct" empty structs are the same type
  (`f(o)` with `o: Other` for a `Marker` parameter passes `oak vet`, `t1/e01`), the declaration alone fails the C build
  (`OAK_UNSUPPORTED_RECORD_LAYOUT`, `codegen/records.go:230`), and it cannot be a phantom argument:
  `Segment[Fresh]` → `cannot instantiate Segment with these arguments` (`a/k25`). `112-protocols.md:335` works around this with a
  dummy field (`DoorClosed: type = struct { closed_: u8 }`). §2 says representation equality "does not create nominal type equality".

### F10. An effect row can be bypassed by assignment after declaration

**high (soundness of `forbids`) · CONFIRMED · reproduces at head**

```oak
grow: (n: u32): u32 effects { Memory.Allocate } = n + 1
pure: (n: u32): u32 = n
launch: (step: (u32) -> u32 effects { }, x: u32): u32 forbids { Memory.Allocate } = step(x)
main: (): i32 = {
  s: (u32) -> u32 effects { } = pure
  s = grow
  _ = launch(s, 1)
  0
}
```

Accepted and runs (`s/x03`); the record-field form `st.run = grow` is accepted too (`s/x07`).
`60-effects-allocation.md` §2a documents that assignment and return flows "are not checked", and in the same section cites
`Oak.EffectRows.forbids_sound`. The theorem's premise (every value in a rowed slot passed the row check) does not hold in the
implementation. Rows are also not part of type identity, so the type system cannot carry the obligation.

### F11. Generic call inference does not let a literal take the binder solved by another argument

**medium · CONFIRMED · reproduces at head · spec says otherwise**

`max[T]: (a: T, b: T): T` with `w: u64`: `max(w, 2)` → `type parameter T bound to both u64 and int` (`q/lit_infer`, both orders).
`unwrap_or(a, 9)` with `a: Option[u8]` → `expected Option[int], got Option[u8]` (`q/q08`).
`25-type-inference.md` §2.1: "Each newly solved equation is applied before the next sibling or parameter is checked"; §3a lists
call arguments as the first literal context. Can be fixed compatibly after 1.0.

### F12. Half-implemented generic surfaces

**medium · CONFIRMED · reproduces at head**

- Interface methods cannot be called through a constrained parameter: `use[T: I]: (s: T): i32 = s.m(1)` →
  `function expects 1 arguments, got 2`, in the template and in the specialization `use_Thing` (`q/q06`). The existing tests only
  use bodies that never call the method (`compiler/declaration_contract_test.go:46`).
- Explicit type arguments on a constrained generic: `length2[Point](p)` → `method calls only supported for ADT types, got
  fn(T) -> f32` (`q/q02`; `10-syntax.md` §9 documents the rejection, not the message).
- A generic ADT instance as the argument of a generic record cannot be built: `b: Box[Option[u8]] = Box { item: .Some(3) }` →
  `ADT type Option_u8 not found` (`q/q11`).
- A generic function used as a value: `f := identity` passes `oak vet`; build fails with `codegen: inferred callable f has no
  supported C signature` (`q/q04`, `q05`).
- An unconstrained generic body is never checked unless instantiated (`s/g12`; by design, §11.2).

### F13. Monomorphization names share the user's namespace

**medium · CONFIRMED · reproduces at head**

- A user struct `Idx_Thread` and the instance `Idx[Thread]` are one type to the checker: `take(fake)` passes `oak vet`, C fails
  with `no member named 'raw' in 'struct oak_Idx_Thread'` (`q/u16`).
- A user function `max_u32` makes `max[u32](2, 40)` fail with `cannot instantiate max: type arguments must be mangleable concrete
  types` (`q/u17`).
- A user refinement `IrqId_4` merges with the instance `IrqId[4]` (`q/u19`).
- A user function named `u8_trunc_u32` silently replaces the builtin conversion (exit 7 instead of 44); a user function named
  `u8` is silently ignored in favour of the constructor (`last/builtin_shadow.oak`, `builtin_shadow2.oak`).

### F14. Declaration hygiene gaps

**medium · CONFIRMED · reproduces at head**

- Two declarations of one type name are accepted silently (`s/h08`); two functions of one name pass `oak vet` and fail in C with
  `redefinition of 'oak_f'` (`s/h07`).
- A match binder may shadow a local (`s/h06`, exits with the binder's value); a function-literal parameter may shadow an enclosing
  local (`s/h12`); a local may be named `u32` (`s/h11`). `15-diagnostics.md` `OAK-T1003`: "Oak has no shadowing".
  `83-modules.md:670` cites `20-types.md` for the no-shadowing rule; `20-types.md` does not contain it.

### F15. 63 % of type-error emission sites still use the generic code

**medium · CONFIRMED (measured at the snapshot)**

- Emission sites in `typechecker/*.go`, non-test: `tc.addError(` 302 (generic `OAK-T0000`), `tc.addCodedError(` 80,
  `tc.addTypeDiagnostic(` 98. So 302 of 480 (63 %) are generic. `typechecker.go` alone has 191; `ffi.go` 33; `floats.go` 16.
- Observed: of 210 rejected probes whose first diagnostic carries a code, 57 (27 %) carry `OAK-T0000`; 72 carry `OAK-T1101`.
- 32 `OAK-T` codes are defined in `diagnostic/` and `typechecker/`; 17 have a row in `15-diagnostics.md`. Undocumented:
  `T0101`–`T0104`, `T0201`–`T0203`, `T0401`, `T0501`, `T0502`, `T0601`, `T0602`, `T0701`, `T0801`.
- Common errors still generic: mixed signedness, `iN(uN)` constructor errors, narrowing on assignment, "type parameter T bound to
  both", wrong type-argument count, write through a view, `!`/unary minus operand type, every float rule, unknown record field
  in a literal.
- Messages that cannot be acted on: `expected fn(u32, []u32) -> u32, got fn(u32, []u32) -> u32` (variadic vs fixed, `t1/v01`),
  `expects Inner, got Inner`, `expected Pair_u8_u8, got Pair_u8_u8`.

### F16. Constant arithmetic that overflows its type wraps silently

**medium (freeze) · CONFIRMED · unspecified**

`x: u8 = 200 + 100` is accepted and `x` is 44 (`s/l_folded_literal`). Each literal fits; the sum is typed `u8 + u8` and wraps
(§11.1). `25-type-inference.md` §3a says inference "never widens a literal to escape a range error" but does not address a
literal-only expression whose value is out of range.

### F17. Smaller confirmed items

- **low** A constant index past a static extent (`xs[3]` on `[3]i32`) is a run-time trap, not a compile error (`s/z10`).
- **low** `i64` minimum has no literal spelling (`a/k02`; acknowledged in `25-type-inference.md` §3a).
- **low** `oak vet` is quadratic in a long literal-only chain: `1 + 1 + … + x` with 2 000 / 8 000 / 32 000 terms takes
  0.13 s / 0.45 s / 4.97 s (`perf/lchain_*.oak`); `IsLiteralOnlyExpression` (`typechecker.go:2169`) re-walks the left operand at
  every level.
- **low** `20-types.md` has two sections numbered 5.1 and two numbered 12.

### 3.1 Audit items T1–T3 (question 1)

| Site named in the audit | Present at snapshot | Reachable from source |
| --- | --- | --- |
| `FunctionType.Equals` ignores `Variadic` | **No**, fixed (`typechecker.go:498`) | n/a. `t1/v01`, `v02` rejected |
| `unifyFunction` ignores `Variadic` | **No**, fixed (`unification.go:113`) | n/a |
| `RecordType.Equals` handles empty records before the nominal check | **No**, order fixed (`typechecker.go:305`) | The nominal-empty branch is **not reachable**: declarations canonicalize `struct { }` to unit first (`typechecker.go:5536`). The consequence the audit feared is reachable by that other route (F9). |
| `Unify` uses `Equals` as an early success | **Partly**: now the leaf fallback after record, variable, function, array and generic decomposition (`unification.go:86`) | **Not reachable as an acceptance**: both source call sites re-check the substituted types through `isAssignable` (`typechecker.go:3041–3058`, `4740–4757`). Residual: unions and intersections are compared with `Equals` on their members and never unified. |
| `findFreeTypeVars` by name | **Mostly fixed**: delegates to `freeTypeVarBinders` (`hm.go:363`), by pointer for inferred schemes; a label path remains for schemes without `QuantifiedBinders` (`hm.go:375`, the `else if len(scheme.TypeVars) != 0` branch) | **Not reached** in my attempts: such schemes come only from function signatures (`typechecker.go:1492`, `1637`, `5252`), where one name is one binder |
| `extractBoundTypeVars` | **Gone** (no such function) | n/a |
| `quantifiedSubstitution` by name | **Present** (`hm.go:432`), used when a scheme has no `QuantifiedBinders` (`hm.go:461`) | **Not reached**, same reason. Unconstrained generics never get a scheme; they are AST templates. |

Other identity hazards seen while reading: `ADTType.Equals` accepts a narrowed variant with any type arguments while the reverse
direction requires none (`typechecker.go:196–206` vs `221–233`); `Type.Equals` is still called at 38 non-test sites.
T3 (source-level matrix): the 323 probes are a starting corpus; they are not in the repository (work item TS-17).

### 3.2 Unknown type names: fix design (question 2)

1. **Collect before resolving.** New first pass in `CheckProgram` (`typechecker.go:902`) records every top-level type name with its
   kind and arity: ADTs, records, aliases, refinements, interfaces, record and ADT templates, imported exports. Today ADT and record
   declarations are checked in source order in one loop, which is why a later declaration is "unknown" when an earlier one names it.
2. **One resolver with a binder scope stack.** Replace the two copies (`typechecker.go:6207`, `:6427`) and
   `parseTypeExpressionInEnv` with one function. Identifier lookup order: type parameters in scope → primitives → declared types
   (a forward-declared name returns the declared type, not a guess) → otherwise `OAK-T1002 unknown type name`, with a suggestion
   (edit distance over declared names and builtins; fixed hints for `bool`, `String`, `usize`).
3. **Push binders wherever the grammar introduces them:** generic function signatures and bodies (constrained ones already use
   `bindConstrainedTypeVars`; unconstrained templates need a names-only pass over signature and body annotations at declaration),
   record templates (`Ring[T, N: u32]`), ADT templates, generic refinements, interface binders, package parameters.
4. **Check kind and arity at the annotation:** `Option` without arguments, `Option[u32, u32]`, a const argument in a type position.
5. **Keep mangled instance names out of the user namespace** (F13), so `Idx_Thread` typed by a user is unknown unless declared.

Size: **M** (about 8–10 working days). The resolver and scope stack are 2–3 days; the rest is fallout: 72 call sites of
the three parse functions in `typechecker/`, 21 `&ADTType{Name: …}` constructions (two are the fallback), protocol marker generation,
`resource_resolution.go:241–249` (which also invents types by name), and every stdlib or test program that today depends on
declaration order or on the fallback. `codegen/codegen.go:3994` has its own parser with 39 call sites; it can stay.

### 3.3 Soundness probes: totals (question 3)

| Expectation | Rejected by checker | Accepted and ran | Checker accepted, later stage failed |
| --- | --- | --- | --- |
| must reject (271) | 199 | 38 | 34 |
| must accept (47) | 19 | 25 | 3 |

Reading the flagged rows (full lists in `results-snap.txt`, marked `<<<`):

- **Accept-invalid, real (30):** memory-unsafe: `oob_write`, `oob_read`, `oob_loop`, `signed_guard_index`, `rf_literal`, `rf_arith`,
  `rf_arith_direct`, `rf_param_literal`, `rf_write`; refinement entry: `f01`, `f06`, `f08`, `f17`, `f18`, `f20`, `rf_identity`;
  integer model: `int_narrow_i8`; signed or wide index admitted: `i32_index`, `int_index`, `int_index_neg`, `int_index_neg_dyn`,
  `i64_index`; names: `u12`, `u13`, `u18`, `u19`; declarations: `h06`, `h08`; effects: `x03`, `x07`.
- **Accept-invalid, debatable or unspecified (8):** `g12` (uninstantiated generic body, by design), `l_folded_literal` (F16),
  `z10`, `h11`, `h12`, `h15`, `int_cmp_i8` (`int` vs `i8` comparison; compiled result is correct), `m05` (`f32 + f64`, allowed by §11.3.4).
- **Leaks (37 with a header + 4 unlabelled):** unknown names 8; machine-sized types 5; `vet`/`build` disagreement on `int` width 3;
  infinite types 5; `any`/`never`/intersection 8; empty struct 4; shapes and composition 4; generic value 2 (an `oak` codegen
  error, not a C error); collisions 2.
- **Reject-valid, real (17):** `int_to_i32`, `int_assign_i32`, `int_return`, `k26` (F4); `k24` (uint shift); `k25` (empty marker);
  `k18`, `q11`, `q12` (nested generics); `fwd01`, `fwd02` (forward reference); `lit_infer`, `lit_infer_rev`, `q08` (F11);
  `q02`, `q06` (F12); `k02` (i64 minimum, specified).
  Two rows are my probe errors and not findings: `k19` (recursion is a discipline rule, `OAK-D0101`) and `k28` (wrong interface syntax).

### 3.4 Surfaces that need a decision (question 4)

`STABILITY.md` marks fixed-width integers, records and structs, sum types / generic ADTs / monomorphized generic functions, and
views and spans as **frozen**. None of the following has a mark.

| Surface | Spec | Implementation | Recommendation |
| --- | --- | --- | --- |
| Union types | Internal joins only (§3.1) | No annotation syntax (`x: u32 \| Bool` is a parse error); arm joins rejected | Keep internal. State "no union types in v1" in §3. |
| `A & B` | Three meanings: composition (§7), constraint conjunction (§8), lattice meet (§3) | Conjunction works; composition literal fails in C; value-position `v: A & B` leaks | Finish composition; reject value-position intersections. |
| `any` | Restricted top, no representation (§2) | Accepted in every annotation; nothing flows in; storage leaks to C | Gate: reject in value positions; keep the word reserved. |
| `never` | Bottom (§2) | Return type enforced; zero-init binding and parameter accepted | Reject as a binding, parameter, field or element type. |
| Interfaces | §8, non-generic, untyped `self` | Conformance checked; methods not callable through `T: I` | Finish the call path or mark direction; unusable as is. |
| Refinements | §12, detailed | Works for variables; literal and arithmetic holes (F2); unused by stdlib | Fix F2, then stabilizing. Otherwise gate. |
| Generic refinements | §12.1 | Works (`s/f04`, `f14`) | Stabilizing, after F13. |
| GADT indices | `30-adts-patterns.md` | One acceptance probe only (`a/k20`) | Not assessed. |
| Variadics | `10-syntax.md` §3 | Works; interface variadics rejected explicitly; spread unspecified | Stabilizing. |
| Shape constraints | §5.1, `10-syntax.md` §9 | Inferred calls work; explicit type arguments rejected | Stabilizing. |
| Shapes as value types | second §5.1 | Checker only (F8) | Decide: constraint-only for v1, or lower by implicit specialization. |
| Const parameters | §11.0 | Works (`a/k11`, `s/z05`, `z06`, `z12`) | Stabilizing. |
| Phantom parameters | §9 | Works with non-empty markers only | Needs zero-field structs (F9). |
| Machine-sized integers | §11, `25` §3a | F4 | Remove or finish before the freeze. |
| Open records `{ r \| … }` | `40-records.md` | `RecordType.Open`, `rowfn.go`; not probed | Not assessed. |
| Effect rows on function types | `60` §2a; issue #113 | Not part of type identity; F10 | Direction until F10 is closed. |

### 3.5 Integer model (question 5)

- `int`/`uint` are 32-bit on every target for builds and 64-bit for `prove`/`vet`/REPL (F3); none of the four machine-sized names
  compiles (F4).
- Conversion naming `{target}_{op}_{source}` is consistent and already frozen. Risks: the names are not reserved (F13), and there
  is no row for machine-sized types.
- **Issue #48** is stale. `i32(x)` with `x: u32` is still rejected by design, and the message names the fix
  (`a same-width change of signedness is explicit: i32_bits_u32(x) reinterprets the bits`); `i32_bits_u32` works (`a/k17`);
  `i64(x: u32)` and `i32(x: u8)` work (`a/k04`); `golden/ring_buffer_0_source.oak` no longer contains `i32(events.count)`.
- **Issue #110** is stale. `u8_checked_add`, `u8_saturating_add` exist and behave as §11.1a says (`a/k17`). `STABILITY.md:27`
  still says they "join as stabilizing when merged".
- Literal defaulting: a literal without context is `int`, which nothing accepts (F4). Constant overflow wraps (F16).

### 3.6 Generics (question 6)

- **What a generic can do with `T`.** Unconstrained: anything, checked per instantiation (`==`, `<`, `+` in `q/q01`; aggregate `==`
  on a struct in `q/q10`). Constrained: only the fields the shape grants; interface methods are not callable (F12). There are no
  equality, ordering or hash constraints; a function such as `derive.equal` is passed as a value (`q/q09` works).
- **Limits.** No instantiation depth or count limit (F6). Ordinary recursion at one instantiation terminates.
- **Inference.** Binders solve from typed arguments, including through function types (`q/q07`) and generic ADTs; literals do not
  take a solved binder (F11); nested instances fail (F12).
- **Explicit arguments.** `f[u32](…)` works for unconstrained and const parameters; wrong counts are rejected; rejected on
  constrained generics.

### 3.7 Checker performance (question 7)

- Super-linear input found: polymorphic recursion, unbounded (F6); literal chains, quadratic (F17).
- The DNF expansion named in audit item T5: at the snapshot `isAssignable` called `IsSubtype` on every mismatch
  (`typechecker.go:4809`). **Fixed at head by `2c9142b8`**, which removed `latticeSubtypeWithoutRepresentation`. I could not reach
  the exponential case from source at the snapshot either, because a union cannot be written in an annotation.
- At head `IsSubtype` has no non-test caller in `typechecker/`. The procedure that `STATUS.md` marks proved and refined
  ("Type lattice") decides nothing in the compiler.

### 3.8 Stable codes (question 8)

See F15: 302 of 480 emission sites generic; 57 of 210 observed first diagnostics generic; 15 of 32 defined codes have no row in `15-diagnostics.md` (14 specific codes and the fallback itself).

## 4. Freeze risks

| Surface as it is today | Why it cannot wait | Recommendation |
| --- | --- | --- |
| Any integer type may index | Tightening later rejects working programs; it is also the root of F1 | Unsigned index types only; reject signed with a coded error |
| Literal in a refined context is typed refined (`s: Slot = 5`) | Tightening later breaks programs | Evaluate the predicate at compile time: accept when true, reject when false |
| `x := 5` is `int`; `int`/`uint`/`ptr`/`uptr` exist in the checker only | The default literal type is part of every program | Default literal type `i32`; remove `int`/`uint` and reserve the four names |
| Unknown type names accepted | Programs that compile today (`u12`, `u13`, `u18`) become errors | Fix before the freeze (TS-05) |
| Constant overflow wraps | Rejecting later is breaking | Reject a literal-only expression whose value does not fit |
| Named semantic records structural in value positions | §5 and §5.1 disagree; the lowering does not exist | Shapes are constraint-only in v1 |
| Unchecked generic templates | A library's generic is validated only by its callers | Keep for 1.0; resolve names at declaration; add an instantiation budget; say so in `82-package-semver.md` |
| Instance names `Idx_Thread`, `max_u32`, `IrqId_4` | Visible in diagnostics, generated headers and API snapshots; collide with user names | Reserve an internal separator; print `Idx[Thread]` in diagnostics |
| Builtin conversion names can be redefined | Every builtin added later can change a program's meaning | Reject user declarations that match a builtin name |
| Effect rows outside type identity | `forbids` soundness depends on unchecked flows | Reject assignment of a function value into a rowed slot unless checked |
| Match binders and literal parameters may shadow | "No shadowing" is the stated rule | Decide and state it in `20-types.md`, where `83-modules.md` already points |
| Duplicate type declarations accepted | Which one wins becomes behaviour | Reject (`OAK-T1003`) |
| `OAK-T0000` on 63 % of sites | Codes are part of the promised diagnostics | Assign codes before the freeze |
| `struct { }` is unit | Changing identity later is observable | Make zero-field structs nominal before the freeze |

## 5. Gaps against a 1.0 user's expectations

| Gap | Addable compatibly after 1.0? |
| --- | --- |
| Literal arguments in generic calls (F11) | Yes |
| Calling interface methods through a constraint (F12) | Yes |
| Nested generic instances such as `Box[Option[u8]]` (F12) | Yes (bug fix) |
| Explicit type arguments on constrained generics | Yes |
| Generic functions as values | Yes |
| Zero-field nominal structs for markers (F9) | Only if the unit canonicalization is removed first |
| Recursive data by value has no indirection form in safe Oak; the checker should say so instead of C (F7) | Yes |
| Equality / ordering / hash constraints on `T` | Yes |
| Union types and a dynamic `any` | Yes, if both stay rejected in v1 |
| "Did you mean" for type names | Yes |
| An `i64` minimum literal | Yes |

## 6. Debt and maintainability

- **Six type relations.** `Type.Equals` (broad compatibility, 38 call sites), `latticeAtomIdentical`, `isAssignable`,
  `representationPreservingAssignable`, `sameTypeModuloAlignment`, `areCompatibleTypes`, plus `Unify`. Audit item T1 asks for them
  to be separated; they are documented but not yet reduced.
- **Three type-expression parsers** in the checker (`typechecker.go:6207`, `:6427`, `generic_constraints.go:101`), two of them
  ~190-line copies, plus a fourth in `codegen/codegen.go:3994`.
- **Name-prefix tests for signedness**: `isNumericType` is `Name[0] == 'i' || Name[0] == 'u'` (`typechecker.go:2159`); `int` is
  signed because it starts with `i`. `getBitWidth` returns 0 for machine-sized names; three findings (F4) come from that zero.
- **Hand-maintained transliterations.** `indexUnder`, the lattice procedure and `literalFits` are each described as a
  line-for-line copy of a Lean definition. F1 is a case where the copy is faithful and the model's domain is wrong.
- **Dead or unreachable code:** `IsSubtype` (no production caller at head), the nominal-empty branch of `RecordType.Equals`,
  the name-keyed scheme path in `hm.go`.
- **Tests that never ran.** At the snapshot nine files named `typechecker/typechecker_test_*.go` (47 `Test…` functions) were not
  `_test.go` files: they were compiled into the package and skipped by `go test`. **Fixed at head by `2c9142b8`**, which renamed
  them and had to rewrite their expectations (700 insertions, 759 deletions across parser and typechecker tests).
- **C as the error reporter.** `OAK_UNSUPPORTED_RECORD_LAYOUT` (`codegen/records.go:230`, `codegen/mono.go:255`) is a deliberate
  C syntax error; 34 of my must-reject probes are caught only there.

### What a native replacement for the Lean-backed claims needs (maintainer's direction)

- **Obligations from the checker's own typed terms.** The index proof should be the proposition `0 <= i && i < extent` at the
  index's machine type, generated per access and decided by `oak prove`'s bit-level decider, not a meta-theorem about a
  transliteration over naturals. F1 would have been a refuted obligation.
- **One integer model.** The prover must evaluate under the build target's data model (F3), or `int` must stop being
  target-dependent.
- **A closed set of introduction rules for refined types,** stated in Oak and checked against the checker: "every expression of
  type `Name` satisfies `pred`" is the invariant the extent facts consume; F2 shows two introduction paths the spec does not list.
- **Unbounded quantification.** `spec/oak/lattice.oak` decides the lattice laws for three atoms and four-node types; Lean proves
  them for any number. Replacing Lean needs induction over lists and trees, not only exhaustive enumeration.
- **Row-check coverage as a checked fact.** `forbids_sound` needs "every store into a rowed slot was checked" to be enforced by
  the type system (F10).

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| TS-01 | Unsigned-only indexes; extent facts ignore signed bindings | F1 | `oob_write.oak`, `oob_read.oak`, `oob_loop.oak`, `signed_guard_index.oak`, `i32_index.oak` rejected by `oak vet` with a new code; `typechecker/extents_refinement_test.go` gains a signed-binding case that is not proven | S | P0 | – |
| TS-02 | Close refinement introduction | F2 | `refine/rf_*.oak` and `s/f01,f06,f08,f17,f18,f20` rejected, except a literal that satisfies the predicate; `Slot(7) + Slot(7)` has type `u16` | S | P0 | – |
| TS-03 | One data model for every command | F3 | `oak vet` and `oak build` give the same verdict on `x: int = 2147483648`; `oak prove intw2.oak` does not report `decided` | S | P0 | TS-04 decision |
| TS-04 | Decide machine-sized integers and the default literal type | F4 | Either `x: int = 5` builds and runs on darwin/arm64, linux/arm64 and wasm32, or the four names are rejected by the checker with a code; `x := 5; twice(x)` for an `i32` parameter is accepted | M | P0 | maintainer |
| TS-05 | Unknown type names are errors; forward references resolve | F5 | `probes/u02–u10`, `q/u11–u15,u18` rejected with `OAK-T1002`; `q/fwd01`, `fwd02` accepted and exit 0; `s/g07`, `g08` rejected at the annotation; stdlib builds | M | P0 | – |
| TS-06 | Well-formed value types | F7, F9 | `s/i01–i06` and `s/y03,y04,y06,y09,y11,y12,y13,y16` rejected by `oak vet`; no Go stack overflow on `i06` | S | P0 | TS-05 |
| TS-07 | Instantiation budget | F6 | `q/q03_poly_recursion.oak` fails in under 1 s with a diagnostic naming `grow` and the depth | S | P0 | – |
| TS-08 | Shapes and composition: lower or reject | F8 | `a/k23` and `a/k12` exit 0, or are rejected by the checker and §5/§5.1/§7 say so; `s/r04` no longer reaches C | M | P0 | maintainer |
| TS-09 | Check or forbid assignment into rowed slots | F10 | `s/x03`, `s/x07` rejected with `OAK-E0105` | S | P0 | – |
| TS-10 | Duplicate declarations and reserved builtin names | F13, F14 | `s/h07`, `s/h08`, `last/builtin_shadow.oak`, `builtin_shadow2.oak` rejected by `oak vet` | S | P0 | – |
| TS-11 | Hygienic instance names | F13 | `q/u16`, `u19` rejected or kept distinct; `q/u17` accepted and exits 0; diagnostics print `Idx[Thread]` | S | P1 | TS-05 |
| TS-12 | Constant overflow and shadowing rules | F16, F14 | Decision recorded in `25-type-inference.md` §3a and `20-types.md`; `s/l_folded_literal`, `s/h06` follow it | S | P0 (decision) | maintainer |
| TS-13 | Zero-field nominal structs | F9 | `t1/e01–e04` rejected for the right reason; `a/k25` exits 0; protocol markers drop the dummy field | M | P1 | TS-06 |
| TS-14 | Generic inference and nested instances | F11, F12 | `q/lit_infer`, `lit_infer_rev`, `q08`, `q11`, `q12`, `q06` exit 0 | M | P1 | TS-05 |
| TS-15 | Assign stable codes | F15 | `grep -c 'tc\.addError(' typechecker/*.go` is 0; a test fails if any diagnostic in the negative corpus prints `OAK-T0000`; the 14 undocumented codes gain rows in `15-diagnostics.md` | M | P1 | – |
| TS-16 | Commit the probe corpus as a gate | T3 | `typechecker/testdata/soundness/{reject,accept}/*.oak` and `TestSoundnessCorpus`: checker verdict, no later-stage failure for accepted programs, expected exit code | S | P0 | TS-01…TS-10 land their rows |
| TS-17 | Collapse the type relations and parsers | §6 | `Type.Equals` has no call site outside its own implementations; one type-expression resolver | M | P1 | TS-05 |
| TS-18 | Small fixes | F17 | Constant out-of-range index is a compile error; `lchain_32000.oak` checks in under 0.5 s; variadic function types print their marker | S | P2 | – |
| TS-19 | Native index and refinement obligations | §6 | `oak prove` discharges one generated obligation per elided bounds check at machine types; a signed-index case is refuted | L | P1 | TS-01, TS-02 |

## 8. Open questions for the maintainer

1. **Machine-sized integers.** Keep `int`/`uint`/`ptr`/`uptr`? *Recommended:* no for 1.0. Default literal type `i32` (what is
   emitted today), reserve the four names, add them later with conversions if a user appears. No Oak file uses them.
2. **Index type.** `u32` only, any unsigned, or any integer? *Recommended:* any unsigned fixed width; reject signed.
3. **Literal in a refined context.** *Recommended:* compile-time predicate check; `s: Slot = 5` stays legal, `s: Slot = 14` is an error.
4. **Semantic records.** Nominal when named (§5) or structural (§5.1)? May a shape be a parameter type? *Recommended:* structural,
   and constraint-only for v1; delete the value-position example or implement it by implicit specialization.
5. **`any` and `never` in annotations.** *Recommended:* reject both as storage types in v1.
6. **Generics model.** Templates checked per instantiation are the frozen design. Confirm, and accept that a generic library
   function is validated only by its instantiations. *Recommended:* confirm, with name resolution at declaration and a budget.
7. **Constant overflow.** Wrap or reject `x: u8 = 200 + 100`? *Recommended:* reject.
8. **Shadowing.** Do match binders and function-literal parameters count? *Recommended:* yes for match binders, no for literal
   parameters (a literal is a separate function).
9. **Effect rows.** Check every flow, or forbid reassignment of rowed bindings and fields? *Recommended:* forbid for 1.0.
10. **Issues #48 and #110.** *Recommended:* close both; update `STABILITY.md:27`.

## Outside my scope

- `compiler/closures.go:118–260`: unbounded mutual recursion on a recursive type, fatal Go stack overflow (repro in F7). Runs before
  type checking.
- `examples/record_composition.oak` uses pre-v1 syntax (`*Self`, `null`, `->` match arms).
- The default discipline profile rejects plain recursion (`fact(n - 1)` → `OAK-D0101`); surprising for a first program.
