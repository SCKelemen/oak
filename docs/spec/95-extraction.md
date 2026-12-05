# Lean extraction

**Status: implemented subset.** `codegen/lean`, `oak build --lean out.lean`,
`Compilation.EmitLean`. The extraction is the roadmap's step 3 for the
verification experiment (`experiments/verification-poc`): a mechanical
translation of type-checked Oak into Lean 4 definitions, so that "this Lean
model is the Oak program" is a property of a small translator rather than of
a person reading two sources side by side.

## 1. What it is for

The experiment proves things about Lean models and relates them to compiled
Oak by running both on corpora. Before extraction, the model of the Oak
decoder was written by hand (`proof/OakText.lean`), and its fidelity to the
Oak source was an assumption checked only by corpus agreement. The extractor
produces `proof/OakTextExtracted.lean` from the same three Oak files the
compiler compiles. The remaining assumption between compiled Oak and the
extracted model is now "the compiler and this translator are correct", two
programs whose behavior is fixed and testable, and the hand-written model
becomes a proof intermediate whose relation to the extraction is itself
checkable.

`oak build --lean out.lean` chooses `Oak.<package directory>` as its
namespace (capitalized and sanitized as an identifier).
`--lean-namespace Name` supplies the full Lean namespace instead, used in
both the opening `namespace` and closing `end`. For example, two modes of
one package can be generated and imported into one Lean library directly:

```sh
oak build -o canon.c --lean Canon.lean --lean-namespace Ml.Canon ./canon
oak build -o canon.c --lean CanonBits.lean --lean-namespace Ml.CanonBits --lean-floats bits ./canon
```

The namespace option applies to `--lean`; it does not change Oak package
identities or generated C. An omitted or empty option keeps the default.

## 2. The translation

The output is the shallow embedding the hand-written models use, so the
proofs written against them transfer. Extraction reads the program after
its source-level lowerings — protocol projections, derives, the
propagation form `try` (`10-syntax.md` §2d), library sugar — so a sugar
form never needs a translation of its own: `EncodingExtracted.lean` shows
the match `try` lowers to, under the generated `oak_try_err_N` binder.

| Oak | Lean |
| --- | --- |
| `u8` `u16` `u32` `u64`, `i8`..`i64` | `UInt8` .. `UInt64`, `Int8` .. `Int64` — wrapping arithmetic, the same widths |
| `u128` | outside the subset: Lean has no 128-bit machine integer, and a `BitVec 128` rendering is not yet stated, so a function over `u128` is refused rather than narrowed (`compiler/e2e_u128_test.go`) |
| `Bool`, `()` | `Bool`, `Unit` |
| `[N]T`, `[]T`, `[*]T` | `Array T` — a value; a view is the array it views, a span is returned |
| `Name: type = struct { ... }` | `structure Name where ...` deriving `Repr, Inhabited, BEq` |
| `f: (p: T, s: [*]U): R` | `def f (p : T) (s : Array U) (fuel : Nat) : Option (R × Array U)` |
| local `x: T = e`, `x = e` | `let x : T := e`, `let x := e` (rebinding) |
| `arr[i] = v` | `let arr := arr.setIfInBounds i.toNat v` |
| `r.field = v` | `let r := { r with field := v }` |
| `simd.U8x16` | `Vector UInt8 16` |
| `simd.load_u8x16`, `splat_u8x16`, `eq_u8x16`, `and_u8x16`, `or_u8x16`, `any_u8x16` | Sixteen lanes in memory order. A load reads each byte at the natural-number offset plus the lane index, using the scalar read default of zero outside the view. Equality produces 255 or 0 in each lane. AND and OR operate on corresponding bits. `any` tests for a nonzero lane. [Executable definitions](../../spec/lean/Oak/Simd.lean) |
| `simd.movemask_u8x16`, `simd.ctz_u32`, `simd.popcount_u32` | The high bit of lane `i` occupies bit `i` of a 16-bit mask returned in a `u32`. Trailing-zero count returns the first set bit index or 32 for zero. Population count sums the set bits across all 32 positions. |
| `simd.xor_u8x16`, `subs_u8x16`, `tbl_u8x16` | Lane-wise XOR, unsigned saturating subtraction, and 16-byte table lookup. Indices 16 through 255 return zero. |
| `simd.shr_u8x16`, `prev_u8x16` | Logical right shift within each byte and shift across consecutive blocks. The extraction returns `none` for a lane shift of 8 or more or a cross-block shift above 16. A failing shift affects only the branch that evaluates it. |
| `arr[i]` | `arr.getD i.toNat zero` |
| `arr[lo:hi]` | `arr.extract lo hi` |
| `len(v)` | `v.size.toUInt32` |
| `u32(x)`, `i64(x)` | `x.toUInt32`, `x.toInt64` (or a typed literal) |
| `u32_trunc_u64(x)`, `u32_bits_i32(x)` | `x.toUInt32` — Lean's `toUIntN`/`toIntN` wrap and reinterpret exactly as the rows do |
| `u8_saturating_u32(x)`, `i8_saturating_i32(x)` | `if x > 255 then 255 else x.toUInt8`; the signed form clamps both ends |
| `a < b`, `a == b` | `decide (a < b)`, `a == b` — Bool throughout |
| `c ? { A } \| { B }` (statement) | `let (vars) ← if c then do A; pure (vars) else do B; pure (vars)` over the variables either arm assigns |
| `c ? a \| b` (value) | `if c then a else b` |
| `op ? \| 0 => a \| 1 => b \| _ => c` (integer constants) | `if op == 0 then a else if op == 1 then b else c`, in value and statement position; the last arm is the else |
| `while c { body }` | `def f.loopN (reads...) : Nat → Option (writes...)` with `0 => none`, recursing on the fuel |
| a function that calls itself | `def f (params) : Nat → Option R` with `\| 0 => none \| fuel + 1 => do ...`, the recursive call passing the fuel that remains; mutual recursion stays outside the subset |
| `g(args)` | `let (r, spans...) ← g args fuel`, hoisted before the statement; the span owners are rebound — and such a rebinding inside a loop body or a conditional arm is a write of that loop or arm, so the owner is in the tuple the helper returns (oak #186). A **record parameter holding a span field** (`MutTensor2`, written through `t.data[i] = v`) is threaded the same way: the callee returns the record with its array updated and the caller rebinds the record variable, so a store inside `tensor_set` reaches `tensor_matmul`'s caller |
| `s: [*]T = items[a:b]`, `s: [*]T = subslice(items, a, n)`, `s: [*]T = span(&buf)`, `s: [*]T = other` (a writable window; the annotation may be inferred) | `let s := items.extract a b` plus `let s_lo : Nat := a`; after every statement that rebinds `s` (a store, a call), the window is written back — `let items := (items.extract 0 s_lo) ++ s ++ (items.extract (s_lo + s.size) items.size)`, or `let buf := s` for a whole span or a span variable — innermost window first through nested windows, and the owner joins the enclosing write sets, because in Oak the window aliases the owner's storage. Section 3a lists every aliasing shape and whether it is modeled or refused |
| `assert(c)` | `let () ← if c then pure () else none` |
| `name: theorem (params) { e }` | the `def` of the function it is, then `theorem name_holds (params) (fuel : Nat) : name params fuel = some true` with the attempted proof of `125-verification.md` §5. A loop reached at zero fuel yields `none`. For a handwritten sufficient-fuel theorem, import a definitions-only extraction of its ordinary function roots. The generated theorem module imports `Std.Tactic.BVDecide` |
| `E: type = A \| B: T` | `inductive E where \| A \| B (payload : T)` deriving `Repr, Inhabited, BEq, DecidableEq` |
| `R: type = struct { h: [8]u32, n: u32 }` | `structure R where ...` deriving `Repr, BEq, DecidableEq` with an explicit `instance : Inhabited R := ⟨{ h := Array.replicate 8 0, n := 0 }⟩`: the zero record an uninitialized `r: R` denotes, a fixed array field being its N zeroes rather than the empty array `deriving Inhabited` would choose (section 3) |
| `Result[u32, E]`, `Option[Item]` | one inductive per instantiation the checker recorded, under its mangled name: `Result_u32_E`, `Option_Item` — the concrete tagged union the C backend emits (codegen/mono.go); templates are never emitted |
| `.B(x)`, `.Err(.Overlong)` | `(E.B x)`, `(Result_u32_E.Err E.Overlong)` — the type from the checked expression type, else the recorded variant resolution |
| `x ? \| .Ok(v) => a \| .Err(e) => b` (value) | `(match x with \| (.Ok v) => a \| (.Err e) => b)`; nested patterns, wildcards, and a whole-value binding as in the source |
| the same in statement position | `let (vars) ← (match x with \| (.Ok v) => (do ...; pure (vars)) \| ...)` over the variables the arms assign |
| a value-position arm with statements or calls | `let (r, vars) ← (if c then (do ...; pure (v, vars)) else (do ...))`, so nothing in an untaken arm is evaluated; arms that are plain terms stay a pure `if`/`match` |
| `a & b`, `a \| b`, `a ^ b`, `a << n`, `a >> n` | `a &&& b`, `a \|\|\| b`, `a ^^^ b`, `a <<< n`, `a >>> n` (see section 3 for the count) |
| `u8_checked_u32(x)` | `if x > 255 then Result_u8_Overflow.Err Overflow.Overflow else Result_u8_Overflow.Ok x.toUInt8` — the range test per signedness pair, then the wrapping conversion |
| `f[T]: (items: [*]T): ()` called as `f[u32](s)` | the checker's specialization `f_u32` (typechecker/genericfn.go), extracted like any function; the template itself is never emitted |
| `reduce.lanes(xs, zero, plus, count, run)` with a named function argument | a separate definition for the checked callee and each ordered set of function bindings; function parameters become direct calls and leave the value parameter list. Forwarded function parameters retain their bindings, and the callbacks' span and package-state writes join the caller's write sets |
| `NAME: u32 = 16` at top level | `def NAME : UInt32 := (16 : UInt32)`, emitted when a function reads it; an initializer that calls a function fails closed |
| `TABLE: [256]u8 = [256]u8{ ... }` at top level, `[16]u32{ m[2], ... }` anywhere | `def TABLE : Array UInt8 := (#[...] : Array UInt8)`; an array literal is the Lean array literal, split into `++`-joined chunks of 128 beyond that length so a 2048-entry table elaborates |
| `view(&TABLE)` of a top-level constant | the constant's array value (a view is the array it views); `span(&TABLE)` would mutate the global and fails closed |
| `r.field[i] = v` | `let r := { r with field := r.field.setIfInBounds i.toNat v }` |
| `arr[i].field = v` | `let arr := arr.setIfInBounds i.toNat { (arr.getD i.toNat zero) with field := v }` — the element record read, one field replaced, stored back at the same index (the text cursors of `strings`) |
| `views[id].shape[d] = v`, nested field/element stores | rebuild the target path from its leaf to the named owner: update `shape` with `setIfInBounds`, replace the record's field, then store the record back into `views`. Other fields and elements are preserved; loops, branches, span windows and package state thread the owner as for a direct store |
| `is_valid_utf8(v)` | `Oak.Utf8Exec.valid v` — the same Table 3-7 decision procedure over the carrier (section 3), imported only when used |
| `^x` | `~~~x`, the complement over the operand's width |
| `subslice(v, start, n)` | `v.extract start.toNat (start.toNat + n.toNat)` gives the window as an array, with the clamp described in section 3. Binding a writable window gives it the slice writeback from the row above. A call statement `clear(subslice(dst, start, n))` also writes back to its named writable span under the single-argument rule in section 3a |
| `f32`, `f64` | `Float32`, `Float` — the host's binary32 and binary64 (section 3) |
| `1.5`, `0x1p-126` (a float literal) | `Float.ofBits (0x3FF8000000000000 : UInt64)`: the checker's own rounding of the text to its width (`typechecker.FloatLiteralValue`, correct from the exact value), spelled by bit pattern so Lean parses no decimal |
| `a + b`, `a * b`, `a / b`, `-x`, `a < b`, `a == b` on floats | the same operators on `Float`/`Float32`: one IEEE rounding each, `-x` the sign flip (`0 - x` would lose the sign of zero), comparisons and equality as IEEE (`NaN == NaN` is false) |
| `f64(x: f32)` | `x.toFloat`, exact |
| `f32_round_f64`, `fN_round_iM` | `x.toFloat32`, `x.toFloat`/`x.toFloat32` from the integer |
| `f64_bits_u64`, `u64_bits_f64`, `f32_bits_u32`, `u32_bits_f32` | `Float.ofBits`, `x.toBits`, and the `Float32` pair |
| `uM_saturating_fN`, `iM_saturating_fN`; `uM_trunc_fN`, `iM_trunc_fN` | `x.toUIntM`/`x.toIntM`: toward zero, clamped to the range, NaN to zero — the `saturating` row exactly; `trunc` traps out of range where this saturates (section 3) |
| `sqrt`, `abs`, `floor`, `ceil`, `round`, `is_nan`, `is_finite`, `is_infinite` | `Float.sqrt`, `.abs`, `.floor`, `.ceil`, `.round` (ties away from zero, as section 11.3.5), `.isNaN`, `.isFinite`, `.isInf`, and the `Float32` forms |
| `fma(a, b, c)`, `copysign(x, y)`, `round_even(x)` | `Oak.FloatOps.fma64`/`fma32`, `copysign64`/`32`, `roundEven64`/`32` (`spec/lean/Oak/FloatOps.lean`): bit-exact definitions over the bit pattern — one rounding of the exact product-sum formed over `Int`, the sign-bit copy, and ties-to-even from Lean's ties-away `round`; a module that uses them imports `Oak.FloatOps` |

Functions are emitted callee-first. Every function takes `fuel : Nat` and
threads it to every loop and call; the corpus harness supplies a fuel above
any loop's iteration count, so `none` is a disagreement, never a pass.

## 3. The modeling choices, stated

Oak traps on an out-of-range read or write, on division by zero, on a
shift whose count reaches the operand width (`10-syntax.md` section 3b), and
on a `subslice` window that leaves its array. The extraction reads the
element type's zero, drops the write, divides to zero, shifts by Lean's
masked count, and clamps the window (`Array.extract` stops at the array's
end); a `trunc` conversion from a float that would trap out of range
saturates instead. This is sound for the direction the experiment proves — an Oak run
that produced a verdict took no trapping path, and on such runs the model
computes the same values — and it is what the hand-written models already
assume. A model of trapping as `none` would make every expression monadic;
the choice here keeps expressions pure and the proofs tractable.

When `oak prove --check` promotes an open Oak theorem using Lean, it also
checks source totality for these operations in the theorem and its callees.
If the bit-level checker cannot discharge the reachable trap obligations,
the Oak row stays open even when Lean checks the projected proposition.

The extraction evaluates an effectful right operand of `&&` or `||` inside
the branch selected by its left operand. A skipped branch contributes no
writes and cannot exhaust fuel or fail an assertion. A taken branch returns
its Boolean result together with any bindings it updates.

**Windows and records are values, made to agree.** A writable span is
an `Array` value, so a window of an owner (`items[a:b]`,
`subslice(items, a, n)`, `span(&buf)`, a span variable) would be a copy
where Oak has an alias; the extraction restores the agreement by writing
every rebound window back into its owner after the statement — or the
loop condition, result expression, or arm result — that rebound it
(section 2), which is exactly the owner's state the compiled program has,
because the borrow checker forbids touching the owner while the window is
live. A writable borrow whose owner the extraction cannot name is refused,
never copied (section 3a). A record's default is its zero record with
every fixed array field at its declared length; with Lean's derived
`Inhabited` the fields would be empty arrays and every element store into
an uninitialized record would be dropped as out of range — SHA-256 hashed
an empty block until this was made explicit. Both were found by the
faithfulness check of section 5, not by the drift test. The same explicit
record default initializes global records and arrays of records, so a
zero-initialized arena retains the declared lengths of every array field.

### 3a. Writable aliases: what is modeled, what is refused

A model in which a store is dropped is worse than no model: a theorem that
a destination is unchanged would hold of the extraction and be false of the
program. So the rule for storage a function writes without it being
syntactically its own parameter is closed: every writable borrow the
function binds either has a **tracked owner**, and its writes reach that
owner in the model exactly as they do in the program, or the function is
**outside the subset** and extraction stops with an error naming the
function and the binding. No shape is extracted as an untracked copy.
`compiler/lean_alias_differential_test.go` holds the rows of both tables
to this, comparing the extraction's result and the final contents of the
written buffer with the compiled program and the interpreter; the rows it
cannot run (an inferred span binding, which the C lane does not yet
compile, and a span payload pattern) are held by
`codegen/lean/alias_test.go`.

Modeled (the write reaches the owner):

| Shape | Model |
| --- | --- |
| `s: [*]T = owner[a:b]`, open ends included | a window at `a`, written back by splice |
| `s: [*]T = subslice(owner, a, n)` | a window at `a`, written back by splice; `a` is read once, at the declaration |
| `s: [*]T = span(&owner)`, `owner` a local array or package state | the whole owner, written back by assignment |
| `s: [*]T = other`, `other` a span variable | the whole of `other`, written back by assignment |
| the same four with the type inferred (`s := subslice(owner, a, n)`) | as annotated; the checked type decides that the binding is a span |
| a package function call `clear(subslice(dst, a, n))` as a statement in a block, with a single span parameter | `dst` must name a writable span in scope. Both bounds must extract as pure terms, and the callee must be independent of mutable package state. The emitter binds the start once, takes the window of length `n`, and splices the callee's returned array into `dst` at that start. An enclosing loop or arm carries the updated owner. Named ancestor windows receive the write in the same order as for a named local |
| a window of a window, to any depth, in any mix of the forms above | each write-back is followed by its owner's, innermost first |
| sibling windows of one span, live together | each is spliced into its own range; the borrow checker has proved the ranges disjoint (`50-borrowing.md` section 7) |
| a window declared or written inside a loop, a conditional arm, or a match arm | the window's owner joins the write set of the loop helper or arm |
| one window name declared in sibling blocks over different owners | every owner the name is declared over joins the enclosing write set |
| a span, a window, or `span(&owner)` passed to a callee that writes, through any number of calls | the callee returns the array and the caller rebinds the argument's owner |
| such a call in a loop condition, a function's result expression, or a value-position arm | the write-back follows the call there as it does after a statement, and a loop's condition writes are writes of the loop |
| a record **parameter** holding a span field, stored through `t.data[i] = v` or passed on whole | the callee returns the record and the caller rebinds it |
| a span captured by a function literal the closure pass lifts | the capture is a span parameter of the lifted function and its callee's clone |
| a method with span parameters after its receiver | as any function; the receiver is parameter 0 |
| a generic template instantiated over a span's element type | the checker's specialization, as any function |

Refused, with the function and the binding named:

| Shape | Why it is not modeled |
| --- | --- |
| a span bound from a call (`p: [*]T = pick(dst)`, the region-indexed returns of `50-borrowing.md` section 8c) | the window's start is the callee's and is not part of its result |
| a span chosen by a conditional or match | the owner depends on the path taken |
| a span bound from a record field or any other expression (`subslice(h.data, a, n)`, `r.data`) | the owner is not a variable |
| a **local** record holding a span (`t: MutTensor2 = tensor_mut_of(span(&buf), ...)`) | its stores would stay in the record; a function that takes such a record as a parameter is modeled, and so is the function that builds and returns one |
| a directly passed writable window outside the standalone single-span rule (including `fill(subslice(dst, a, n), v)`, calls inside expressions, or calls whose bounds need a do binding), a bracket slice such as `fill(dst[a:b], v)`, or a field such as `fill(h.data, v)` | use a named writable window with a tracked owner where section 3a admits its declaration |
| a match pattern that binds a span payload | the payload's owner is not tracked |
| assignment to a span variable | a borrow keeps the owner it was declared with |
| one owner passed as two writable arguments | the two results would compete for one owner |
| a window whose start calls a function | the start is rendered twice |
| a window `s` in a function that declares `s_lo` itself | the name is the window's start |
| `span(&record.field)`, `span(&items[i].field)`, `span_as` | the owner is a path, not a variable |

The borrow checker rejects the remaining shapes before extraction, and the
differential test pins that it still does: reading or writing an owner
while a window of it is live, overlapping windows, sibling `subslice`
windows (their ranges are not folded), rebinding a span, one owner as a
view and a span of the same call, and one span as two writable arguments.
The first of these is what makes a copy an adequate model of an alias at
all: between a window's write and its write-back nothing can observe the
owner.

**Floats are the host's.** `f32` and `f64` extract to Lean's `Float32` and
`Float`, whose operations are the compiled runtime's binary32 and binary64
IEEE operations — one rounding to nearest even per operation, no
contraction (each operation is its own call), subnormals kept — which is
what `20-types.md` section 11.3.3 fixes for Oak. Literals cross by bit
pattern, so Lean's decimal parser (which is not correctly rounded) never
takes part. What this does not give: `Float` is opaque to the kernel, so
`decide` cannot evaluate an extracted float program and the theorems about
float code stay against `Oak.Floats`, the abstract discipline model; the
extraction is the executable model an implementation is compared with, the
way the differential float witness compares the compiled C and the
interpreter. `fma`, `copysign`, and `round_even` have no counterpart in
Lean's core library and are defined in `Oak/FloatOps.lean` from the bit
pattern, where every step is integer arithmetic: `fma` decodes the three
operands into `±m · 2^e`, forms the exact product and sum over `Int`, and
rounds once to the format (nearest even, subnormals, overflow to infinity)
following IEEE 754-2019 §7.2 and §6.3 for the special values; `copysign` is
the sign-bit copy; `round_even` starts from Lean's ties-away `round`, whose
only error is on ties, detects a tie exactly (`x - round x` is exact) and
moves it to even, and gives a zero result the sign of its argument. The one
choice beyond IEEE: NaN payloads are not modeled — a NaN result of these
three is the canonical quiet NaN, which is one of the NaNs `20-types.md`
§11.3.3 allows an operation to yield, whereas the C runtime usually
propagates an operand's payload and may leave it signaling, so a
faithfulness comparison prints every NaN canonically. Intrinsics still without an exact carrier — `trunc`, `min`/`max`
(2019 `minimum`/`maximum`), `min_num`/`max_num`, `is_normal`, `total_order`
— the `checked` rows into integers, and the storage formats
`f16`/`bf16`/`f8` fail closed rather than approximate.

**Sixth: package state is threaded.** A top-level binding some function
assigns — a counter, a flat arena's next index, a table written by
`set_at` — is **package state**, and a function that reads or writes it,
directly or through any callee, takes it as a parameter and, when it
writes it, returns the new value in its result tuple after the threaded
spans: `def bump (counter : UInt32) (fuel : Nat) : Option (Unit ×
UInt32)`, and a caller `let (r1, counter) ← bump counter fuel` rebinds
it. The initializer is rendered as `NAME_init`, the value the state starts
at; a zero-initialized state starts at `0`, `false`, or an array of zeros.
This is the same shape a writable span already has (section 2), so loops
that touch state thread it as they thread any variable, and a theorem
about a stateful function quantifies over the state it is given — the
ml pilot's F25: the packages whose state lives in flat arenas extract, and
the oracle's `view` package reaches Lean without being rewritten as pure
functions over parameters. A read-only global stays a constant.

**Seventh: `f32` arithmetic and comparisons at the bit level, on request.** Lean's
`Float32` is the host's binary32 with opaque arithmetic: it computes the
right bits but a theorem cannot see how `+` rounds. Under `oak build --lean
out.lean --lean-floats bits` the extraction renders `f32` addition,
subtraction, and multiplication through `Oak.FloatOps.add32`, `sub32`, and
`mul32` — each one `fma` with an exact operand, so one rounding of the
exact result over the bit pattern, executable and defined — and a theorem
about the extracted code reaches the rounding. Unary negation and `abs`
likewise render through `Oak.FloatOps.neg32` and `abs32`; with the existing
`copysign32`, these are exact sign-bit operations on finite values, signed
zeros, and infinities. Lean's `Float32.ofBits` canonicalizes NaN sign and
payload, matching the verifier's result-level NaN quotient; payload-observing
bitcasts remain outside this refinement. `Oak.FloatOps.roundShift_eq_roundNat`
and `roundTo_value` are the bridge to the evaluation discipline's integer
model: the rounding `encode` performs on a significand is
`Oak.Floats.roundNat`, and in the normal range the value it packs —
significand times its exponent's power — *is* `roundNat prec n`, so the
bounds of `Oak.FloatBounds` are bounds on these functions wherever the
exact result rounds to a normal number (the ml pilot's E4, RFC 0004's
`bounded`). Subnormal and overflowing results follow IEEE 754-2019 in the
code and are outside the integer model, as `Oak.Floats` says of itself.
The six comparison operators render through `Oak.FloatOps.eq32`, `ne32`,
`lt32`, `le32`, `gt32`, and `ge32`: NaN is unordered, either signed zero equals
the other, and nonzero values use the IEEE sign-magnitude order. Division and
`f64` comparisons stay Lean's. `compiler/lean_float_bits_test.go` holds all
twelve functions to binary32 on explicit zeros, infinities and NaNs plus edge
and random operands—arithmetic against the host, sign operations against their
exact bit transforms under the canonical-NaN carrier, and comparisons against
the host's IEEE predicates. The default mode is unchanged, so an extraction
that never states a rounding or bit-level comparison fact keeps Lean's
operators. Pure guards compose comparison leaves with Boolean literals, `!`,
`&&`, and `||`; the theorem is intentionally about effect-free leaves, where
strict verifier conjunction/disjunction and Oak's short circuit have the same
value. A value-position Bool conditional over these expressions keeps the same
carriers in its guard and arms and renders as Lean `if`;
`Oak.FloatLoweringRefinement.lowerFlow_eval` closes every finite nesting of
such value conditionals. `lowerConditionalAssignment_eval` closes the first
statement-position case as a corollary of the general
`lowerConditionalBlock_eval`: any finite sequence of scalar `f32` locals may
be initialized, and each arm may then assign any finite sequence in statement
order from the same incoming scope. The theorem derives the union write set,
merges each written name with the verifier's `iteTerm`, and proves that scope
agrees with the tuple the extraction's selected do-block returns. Nested
statement conditionals and effectful arms remain outside this slice.
Pure `f32` calls compose too:
arguments are evaluated in the caller scope, bound by the callee's ordered
parameter list, and the straight-line callee body uses the same bit-level
carriers. Borrowing, recursion, and effectful calls are outside this slice.
Explicit `f64(e)` also composes when `e` is in that straight-line `f32` slice:
`Oak.FloatLoweringRefinement.lowerWiden_eval` proves that extraction's
`Float32.toFloat` and the verifier's width-changing `fcvt64` consume the same
binary32 value. This is operation identity and width/operand composition, not
an independent proof of IEEE conversion, NaN-payload mapping, the production
evaluator, or either ISA instruction.
Separately, `lowerF64_eval` closes binary64 `+`, `-`, `*`, `/`, ordered FMA,
negation, `abs`, and `copysign` over parameters, already-rounded `UInt64`
literal bits, straight-line local substitution, and leaves from the widening
family. `lowerF64Condition_eval` adds all six comparisons plus recursively
composed pure Boolean guards, and `lowerF64Flow_eval` closes every finite tree
of value-position conditionals. Both readings retain the same operation
identity, carrier, and operand order for explicit source trees:
`a * b + c` remains a
multiply followed by an add, while the explicit `fma` remains one ordered
`Oak.FloatOps.fma64` application. The mixed production pin
`f64(a + b) * x + y` retains verifier `fadd32`/`fcvt64`/`fmul64`/`fadd64`
and extraction `Float32` addition/`.toFloat` followed by binary64 multiply/add.
The widened leaf reads the function's initial binary32 parameter scope, not an
arbitrary mixed-width local scope. Binary64 effectful/statement control flow,
calls, memory, the Go evaluator, IEEE implementation details, NaN payloads,
and ISA semantics remain outside this theorem. Locals are modeled by pure
substitution, so reuse may duplicate a term tree; the theorem does not claim
runtime evaluation count or sharing.

**Fourth: a target constant is uninterpreted.** A top-level binding
`NAME: c.Int = c.const("CLOCK_MONOTONIC", "<time.h>")` (`92-ffi.md` §2.11)
holds a value the target's C headers define and Oak never learns. The
extraction renders it as `opaque NAME : Int32` — the `c.*` scalar at the
width of the §2.4 target model, LP64 (`c.Int` 32 bits, `c.Long` and
`c.Size` 64) — so a theorem about a function that reads it is a theorem
for every value the constant could have, which is the only claim the
program itself makes. The C identifier and the header never appear in the
Lean text.

**Fifth: a measured constant is opaque within its range.** A top-level
binding `TILE: u32 (measured: 16, 1024) = 128` (`60-effects-allocation.md`
§10b) holds the value the load supplied, which the program admits only
inside the declared range. The extraction renders it as `opaque TILE :
UInt32` followed by `variable (TILE_range : (16 : UInt32) ≤ TILE ∧ TILE ≤
(1024 : UInt32))`, so a theorem about code that reads it quantifies over
every value the load may admit and may take the range as its hypothesis —
the set of values a run can have (`Oak.Measured.load_in_range`). The
pinned value appears only in the docstring: it is one value of the range,
not the constant's meaning.

**Fifth: UTF-8 validity is decided the same way twice.** The compiler's
`is_valid_utf8` intrinsic (`70-strings.md`) decides Unicode Table 3-7 over a
view; the extraction renders it as `Oak.Utf8Exec.valid`
(`spec/lean/Oak/Utf8Exec.lean`), an executable definition of the same
procedure over the `Array UInt8` carrier — one to four bytes, no overlongs,
no surrogates, nothing above U+10FFFF, stopping at the first ill-formed
sequence. It is a definition, not the relation `Oak.Utf8Validity.Valid`;
the theorem relating the two is listed in section 7, and the faithfulness
harness compares the definition with the compiled intrinsic on valid,
damaged, and random inputs. The `string` type itself is its UTF-8 bytes,
an `Array UInt8` like a `[]u8` view (`70-strings.md` §2): a literal is the
byte array the source decoder validated, `str_bytes` is the identity, and
`str_from_utf8` is the view under the guard `if Oak.Utf8Exec.valid v then
pure () else none` — the compiled helper traps on invalid bytes, the
extraction yields no result, and a theorem over it states validity as its
condition (`is_valid_utf8(v) ? ... | true`). The text library's functions
take and return `[]u8` views, which is why `strings`, `unicode`, `url`,
`path`, `grapheme`, and `normalize` extracted before the type did.

## 4. The subset, and what fails closed

Records and sum types of extractable fields and payloads, generic ADTs per
recorded instantiation; the fixed-width integers and Bool; arrays, views,
and spans of those; `while`; Bool conditionals, integer-constant matches,
and matches over variants in statement and value position, arms with
statements bound through do-blocks; calls to extracted functions (the
checker's specializations of generic templates included), `len`, `view`,
`span`, the widening constructors, the `trunc`/`bits`/`saturating`/`checked`
integer conversion rows, the bitwise operators and the complement,
`assert`, `subslice`; `f32` and `f64` with their literals, arithmetic,
comparisons, negation, the `round`/`bits`/`saturating`/`trunc` rows between
them and the integers, and the intrinsics of the table above (`fma`,
`copysign`, and `round_even` through `Oak.FloatOps`); assignments through
nested record fields and array/span elements rooted in a named owner
(`views[id].shape[d]`, `arr[i].meta.field`);
array literals; top-level constants, including constant tables read
through `view`, target constants (`c.const`, as opaque constants of
their `c.*` scalar type), and measured constants (opaque within their
range, section 3); `is_valid_utf8` through `Oak.Utf8Exec`; the
`string` type, its literals, `str_bytes`, and `str_from_utf8` (section 3);
methods on ADT receivers, extracted under the receiver type's name with
the receiver as the first parameter (`def Handle.peek (h : Handle) ...`)
and called through the identity the checker resolved, so a plain function
`Handle_peek` never collides. The extraction closes over the roots'
callees, so a program that calls the standard library extracts the library
functions it reaches. Calls with function-typed parameters specialize at
named Oak function arguments, including forwarded bindings and direct
self-recursion. The extractor preserves the checked expression nodes and
resolves each instance's calls before state analysis, so separate callback
bindings retain their own reads and writes. A root with an unbound function
parameter, a computed function argument, or reassignment of a bound function
parameter fails closed; this does not introduce general function values into
the Lean model. The declaration of a generic function inside a body is
no statement of the body: nothing is written for it, its instances are
functions of the program and are extracted as those, and the function
around it used to be outside the subset for the statement
(`20-types.md` §11.2). A function declared in a body that is no template
is outside the subset. Everything else — strings in encodings other than
UTF-8, generic templates
themselves, mutual recursion, extern functions, function literals the
closure pass does not lift, the writable aliases section 3a refuses, the storage
float formats and the intrinsics named in section 3, the `checked`
float rows, SIMD operations outside the byte-vector operations listed in section 2, FFI (extern calls, `c.fn_at`, `c.msg_send`) — is an
error naming the construct. Nothing is approximated. Assignment to a
global is inside the subset: the global is package state, threaded
through the functions that touch it (section 3).

**What a call is, the checker says.** The extraction reads a call from
the checker's binding (`ast.CallBinding`) before it reads the callee's
name. A program may declare a refinement under the name of a builtin
type, `u8: type = u16 where value > 5`, and `u8(x)` is then the
construction of the refinement, stated as the value guarded by its
predicate (`20-types.md` §12), and no widening constructor. The
extraction read the name first, in three places:

- The call. `u32(u8(x))` over a `u16` was stated `((x.toUInt8).toUInt32)`:
  a well-typed definition of another function than the program's,
  without the predicate. Under it `x <= 5 || g(x) < 256` holds, which is
  false of the program: `g(300)` is 300 in every build, and the Go
  decision procedure refutes the theorem at 256. Where the term around the
  call has an ascribed type the same reading is ill typed and Lean stops
  on it: a result, a binding, a literal beside it.
- Totality. A helper whose body is such a call was taken for total, and
  its bind was hoisted ahead of the Boolean operator that guards it.
- A theorem's hypotheses. A parameter annotated with the name was given
  the refinement's predicate as a hypothesis. The annotation is the
  builtin, for the checker and here: the parameter ranges over every
  value of the builtin, and a theorem has no hypothesis the program did
  not write.

`compiler/refinement_binding_emitters_test.go` holds the extraction of a
program that declares its refinement under a builtin type's name to the
extraction of the same program with the refinement under a name of its
own.

### 4a. Names

An Oak identifier is its own Lean identifier, with two exceptions. A Lean
keyword, or a name the translation uses itself, takes a trailing
underscore (`end` is `end_`, `meta` is `meta_`). A name Lean cannot read
as one identifier is escaped under the prefix `oak_name__` by the module
mangling (`modules.Escape`: `_` becomes `_u`, any other character outside
`[A-Za-z0-9]` its escape), the rule the function-argument specializations
`oak_apply__...` already use. The closure pass names a lifted literal
`0clos_lit_N` and the clone of its callee `0clos_N_callee`
(`60-effects-allocation.md` section 11), leading with a digit so that no
source name can equal them; they extract as `oak_name__0clos_ulit_uN` and
`oak_name__0clos_uN_ucallee`, with `.loopK` helpers below them. A binder
the compiler declares in generated text leads with a digit for the same
reason (`83-modules.md` section 7): the parameter `state` of a protocol's
projection is `0gen_state` and extracts as `oak_name__0gen_ustate`, and
the projection the Oak shell writes (`prove/solver/lean.oak`,
`125-verification.md`) spells it the same way. The names
are a function of the source alone, so a committed extraction does not
churn. A captureless literal is a function value with no name to bind and
stays outside the subset; a named function in its place extracts.

Rendering is checked to be injective where it matters. Two declarations of
one module that would share a Lean name (`end` beside `end_`), and two
names declared in one function that would (a local `end` beside a local
`end_`), are refused rather than merged. The names the translation
generates inside a function avoid the function's own: a hoisted call
result is the next `rN` the function does not declare, and a window whose
start name `s_lo` the function declares is refused.

A function named as a `dispatch` realization (`93-simd.md` §6) is not
part of the meaning — the dispatched function's body is — so a body-less
realization (an `.oakasm` unit's declaration, such as the hash package's
`crc32c_step7_asm`) is skipped by the extraction rather than refused as
an extern; the extraction of `crc32c_step7` is its Oak body.

## 5. Where it runs

`experiments/verification-poc/proof/OakTextExtracted.lean` is generated and
committed; `TestLeanExtractionMatchesCommitted` regenerates it and fails on
drift (`OAK_LEAN_EXTRACT_UPDATE=1` rewrites it). `OakTextCompare.lean`
requires the extraction, the hand-written transliteration, the proved file
model, and compiled Oak to return one verdict on every corpus case and on
the replayed real certificate (729 cases at the time of writing). The opt-in
verification workflow and the certificate gate build and run it.

**Faithfulness, executed.** `compiler/lean_stdlib_faithful_test.go`
builds one Oak module and one Lean driver over the committed extractions
from a fixed-seed corpus — the heap, pdq and insertion sorts, LEB128
encode and decode, hex and base64 round trips, xoshiro256** draws,
CRC-32C and SHA-256, the text library (UTF-8 validation, counting, and a
decode scan over valid, damaged, and random byte strings; grapheme
boundary chains over ZWJ sequences, flags, Hangul, and conjuncts;
`normalize_nfc`/`normalize_nfd`/`normalize_is_nfc` over composed,
decomposed, singleton, and reordering inputs; `url_parse` ranges over the
RFC 3986 examples and malformed references; `path_clean` over Go's table
shapes), and the float packages: `float_format`,
`float_format_fixed`, `float_format_f32`, `float_parse`/`float_parse_f32`
on hard values and spellings, the ml-shaped kernels (`dot_f32`, `sum_f32`,
`sum_f64`, `axpy_f32`, `max_abs_f32`, `widen_mean`, `quantize_u8`), and
the `math` package (`exp`, `exp2`, `log`, `log2`, `expm1`, `log1p`, `sin`,
`cos`, `tan`, `tanh`, `atan`, `pow`, `atan2`, `exp_f32`, `sin_f32`) on 58
binary64 and 40 binary32 bit patterns including the subnormal and range
ends — runs the compiled program and `lake env lean --run`, and compares
the two outputs byte for byte (1,428 lines; floats compare as bit patterns
with every NaN spelled canonically). That the transcendentals agree bit for
bit says Lean's `Float` and the C runtime evaluate the same binary64
operations in the same order with `fma` computed exactly, which is the
premise of section 3. The drift test
says the committed text is current; this says the text means what the
compiled code does. It skips without a Lean toolchain and runs in the
Formal Verification workflow after the Lean build. For the buffers a
function writes it compares the prefix the result reports (and the whole
array for the sorts and SHA-256), not the destination beyond it; the
whole-destination comparison is `TestLeanStdlibBytesCopyCorrespondence`
for `bytes` and `TestLeanAliasDifferential` for the aliasing shapes of
section 3a, each of which requires the extraction's result and every byte
of the written buffer to equal the compiled program's and the
interpreter's, or the extractor to refuse the program. It is what oak #186
needed: three faithfulness gaps (spans rebound through calls, windows never
written back, zero records with empty array fields) each passed the drift
test and each fails this one.

- `Oak/Stdlib/HashLaws.lean` and `Oak/Stdlib/Sha256Laws.lean`: the streaming
  laws a storage engine relies on. `crc32c_update_append` — for every pair of
  byte strings below the size limit, continuing the CRC-32C of the first
  through the second is one pass over their concatenation (`crc32c_append`
  states it for the one-shot entry); the proof is the byte loop's fold and
  its additivity. `sha256_update_append` — feeding `a` then `b` reaches a
  state *equivalent* to feeding `a ++ b` (`Equiv`: same hash words, fill
  count, byte total, and buffered prefix), `final_congr` — `sha256_final`
  cannot tell equivalent states apart, so `sha256_append` — the one-shot
  digest of `a ++ b` is the streamed digest. The relation is an equivalence
  rather than an equality because the whole-block fast path compresses
  input windows without copying them into the buffer. The compression
  function is never opened: the proof uses only that it is total and
  fuel-insensitive past its round count (`compress_fuel`), and that it
  reads the block through its first sixty-four bytes (`compress_congr`).

**The standard library.** `compiler/lean_stdlib_extract_test.go` extracts
whole packages — `varint`, `encoding`, `hash`, `random`, `uuid`, `float`
(the decimal text package, integer code over `f64` bit patterns), `math`
(the transcendentals: pure binary64 arithmetic with `fma`, `copysign`, and
`round_even` through `Oak.FloatOps`, 1,883 lines), `sort` at `u32`, and
the text library — `unicode`, `strings` (2,540 lines: the UTF-8 codec,
case folding, the split and fold cursors), `url`, `path`, `grapheme`, and
`normalize`, each closing over the `strings` functions it calls —
into `spec/lean/Oak/Stdlib/*Extracted.lean`, regenerating and
failing on drift the same way. A package's program is the core prelude
plus the flattened texts of its dependencies and itself (`stdlib.Flatten`);
the roots are the package's declarations plus a driver that instantiates
its generic templates (`sort_u32_span: (items: [*]u32): () {
sort_span[u32](items) }`), and `Compilation.EmitLeanRoots` closes over
their callees. The modules are imported from `spec/lean/Oak.lean`, so the
Lean job builds them. `FloatKernelsExtracted.lean` is the same test's
extraction of a program rather than a package: the ml shape of roadmap
item E4 — `dot_f32`, `sum_f32`, `sum_f64` in their stated left-to-right
order, `axpy_f32` into a span with its two roundings, `max_abs_f32`,
`widen_mean`, `quantize_u8`, `bits_roundtrip` — so a change to how floats
extract shows up as drift in a file a reader can compare with the source. Generated modules raise `maxRecDepth` and `maxHeartbeats`: an
unrolled compression function (SHA-256's sixty-four rounds) is one
definition with hundreds of binds, beyond the budgets sized for
hand-written code.

## 6. Theorems about the extraction

The standard library's per-package status — which packages extract, which
laws are proved universally, which are decided, what the faithfulness
harness covers, and the benchmark ratios — is kept as one table in
`stdlib/VERIFICATION.md`; this section holds the theorems themselves.

`sync` does not extract: its operations are atomic read-modify-writes, and
the extractor fails closed on the first one (`call to
atomic_compare_exchange_acquire_relaxed is outside the extracted subset`).
`Oak/Sync.lean` is therefore a hand model of the algorithms, in the manner
of `Oak/Rings.lean`: transition systems whose steps are the package's
atomic steps, with mutual exclusion and no lost wakeup for the mutex,
exclusion for the reader-writer mutex, conservation for the semaphore,
at-most-once for the once cell and the wait group's count proved as
invariants of every reachable state, and the publication each primitive
relies on stated over `Oak.HappensBefore`. Nothing relates the compiled
code to the model but the tests (`stdlib/VERIFICATION.md`, the `sync` row).
The only functions of the package without an atomic operation are `waiter`
(a record literal) and `step_of` (a five-way case), so no extraction is
kept. `Oak/Stdlib/SyncWordLaws.lean` is likewise a hand transcription, of
the word expressions the functions compute inline, with their field laws
at the real widths and with wraparound, each under exactly the bound its
function asserts or tests: the semaphore's `u64` (`sem_pack`, `sem_take`,
`sem_take_registered`, `sem_give`, `sem_register`), the reader-writer
mutex's `u32` (`rw_idle`, `rw_count`, `rw_uncount`, `rw_last_reader`,
`rw_write_release`, `rw_write_take`, `rw_mark`) and the wait group's `u32`
(`wg_raise`, `wg_lower`, `wg_mark`), with four words decided in the kernel
on which a law fails without its bound. Mutual exclusion and progress are
not in it.

`Oak/Stdlib/BytesLaws.lean` proves `copy_into_spec` and `copy_at_spec`:
for representable array lengths, a source that fits, and fuel above its length,
each extracted copy returns its length, preserves destination size, and gives
all output bytes, including the untouched destination frame. The exact range
guard is `range_fits_success_iff`; its sum is in `Nat`, excluding `u32` wrapping.
The shared 174-case Go-oracle corpus in `lean_stdlib_bytes_copy_test.go` checks
compiled/interpreted Oak and kernel-decided extraction outcomes. These proofs
and tests retain the compiler/extractor trust boundary; overlap-safe move laws
and runtime implementation refinement remain open.

`proof/ExtractionScanner.lean` proves the scanner gate: `rup_token_scan`
states that on any text of at most 65536 bytes, from any cursor inside it,
with fuel above the text length, the extracted `rup_token` returns exactly
the token the proved `Scanner.scan` returns — kind, next cursor, start,
stop, magnitude, and sign — and that its five-word state has the model's
values. The proof follows the extraction's shape: one lemma per loop
(`loop1_spec` for whitespace against `countWhile space`, `loop2_spec` for
the word against `countWhile wordByte`, `loop3_spec` for the digits against
the bounded-decimal `walk`, including the pre-multiplication threshold
guard), then the assembly against `tokenAt` and `numeric`. Every `UInt32`
step is justified by a bound the guards establish, so no wrap occurs on
the paths the theorem covers; the axioms are `propext`, `Classical.choice`,
`Quot.sound` only. The scanner gate's corpus comparison remains as a
regression check, no longer as the evidence.

`proof/ExtractionDecoder.lean` proves the decoder. `CnfRel` states how
the extracted DIMACS loop's state — six `UInt32` counters, three bounded
arrays, the five-word scanner state, and the flags — represents the
model's `Cnf` record at a cursor: every scalar through `toNat`, every
array on the prefix its counter names, with the bounds the writes rely on
(a pending clause start below the pool length, the clause count below the
declared count, which the stage machine has checked against 256 by the
time it can write). `cnf_step` proves one iteration of the extracted loop
is one `cnfStep` of the model, on top of `rup_token_scan` for the token,
`rup_word_spec` for the `c`/`p`/`cnf` tests, and `rup_encoded_spec` for
the packed literal; `cnf_loop` runs it to `cnfLoop` with both fuels above
the remaining text. `ProofRel`, `proof_step`, and `proof_loop` do the same
for the LRAT phase, whose state adds the command table and the command
under construction (`CmdRel` relates the extracted record to the model's
`Command` field by field). `guard1_spec`/`guard2_spec` are the entry
guards, `cnfStart_rel` and `proofStart_rel` the two phase starts, and
`rup_text_check_spec` the assembly: on every pair of texts below the
`UInt32` range, with fuel above both texts twice over, the extracted
`rup_text_check` either returns `false` where the model's `layout` is
`none`, or calls the extracted `rup_stream_check` on arrays that represent
the model's `Layout` element for element (`LayoutRel`). Texts over the
65536-byte limit are covered too: both reject before scanning. Same
axioms as the scanner: `propext`, `Classical.choice`, `Quot.sound`.

`proof/ExtractionRUP.lean` proves the RUP kernel under the stream checker.
`ScratchRel` states how the kernel's assignment bytes represent a model
`Scratch` on the declared variables (0, 1, 2 for unassigned, false, true;
unassigned above the count), `TableRel` how the 256-slot start, length,
and liveness arrays represent a `LiveTable.Table`. Each of the extracted
loops is proved against a function on lists — `rup_loop1_spec` zeroes the
scratch, `rup_loop2_spec` decides `slotOK` over the hints (`slotOK_db`
shows that is the model's `(db id).isSome` on a live slot),
`rup_loop6_spec` is membership in the clause's prefix, `rup_loop5_spec` is
`scan`, the clause walk with the kernel's stop-at-satisfied and
skip-duplicates behavior, `rup_loop3_spec` is `assume`, the negated-target
walk, and `rup_loop4_spec` is `walk`, the chain — and each list function is
proved to be the model's: `classify_of_scan` (the walk's outcome is
`ClauseClassifier.classify`, through a permutation of the unique
survivors), `prepare_spec` (`assume` clashes exactly when
`PropagationChain.prepare` does and otherwise yields its scratch), and
`chain_walk` (`walk` is `chain`'s `isSome`). `rup_check_spec` assembles
them: on the inputs the stream checker hands the kernel — a pool of at
most 4096 literals all below the variable count, the 256-slot tables, a
target and hints drawn from it, hints that are live slots, a 64-byte
scratch, fuel above 8800 — the extracted `rup_check` returns exactly
`(PropagationChain.check variables db target refs).isSome` for the live
table's database, the decoded target, and the one-based hint ids. Same
axioms again.

`proof/ExtractionStream.lean` proves the stream checker and closes the
chain. `StreamRel` states how the loop's state — the 256-slot tables, the
last addition id, the refutation flag — represents a `CertifiedStream.State`;
the seven loops are proved against list functions as before (the table
zeroing, the literal check against the model's pool guard, the initial
clauses against `LiveTable.initialTable` and the model's empty-clause scan,
the hint mapping as `refOK` over the reference slice, the clause copy as
`targetList` = `clauseAt`, the deletions as `clearAll`, which
`deleteIDs_clearAll` identifies with the model's sequential `deleteIDs`),
and the command loop is proved against `CertifiedStream.commands` one
command at a time through the model's own case split (`command_add_check`
and its siblings), with `rup_check_spec` discharging the kernel call: the
copied clause is the pool's clause, the mapped hints read back are the
reference slice, and the kernel's answer is `PropagationChain.check`'s.
`rup_stream_check_spec` states the result: on every layout the decoder can
hand over (`LayoutRel`, arrays inside the fixed capacities), with fuel
above 9100, the extracted `rup_stream_check` returns exactly
`CertifiedStream.check raw`.

`rup_text_check_sound` is the composition and the end of the chain: for
any pair of texts below the `UInt32` range, with fuel above twice both
lengths plus 9101, if the extracted `rup_text_check` returns `true` then
the model's layout of those texts exists and its initial database is
unsatisfiable — `CertifiedStream.check_sound` transported to the
compiler's extraction of the whole Oak program. Same axioms:
`propext`, `Classical.choice`, `Quot.sound`. `rup_text_check_sound_text`
is the string-level corollary: the same claim over the two texts as
`String`s, with the certificate model's own `OakText.layout` in the
conclusion — the theorem is over byte arrays and the model over
`ByteArray.toList`, and the module states the data lemma core Lean does
not (`byteArray_toList_eq_data_toList`) to bridge them. Same axioms.

What this buys: the scanner, decoder, kernel, and stream corpus
comparisons are all regression checks now. What remains between the
compiled binary and the theorem is the extractor's fidelity to the
compiled program and the compiler itself, which the extraction lane's
own tests and the differential witnesses cover.

The standard-library laws live next to the extractions, one file per
package, and are theorems about the extracted programs — so about the Oak
the compiler compiles, up to the extractor and the compiler being correct:

- `Oak/Stdlib/VarintLaws.lean`: the universal LEB128 round trip. `nbytes`
  and `byteOf` state the encoding in `Nat`; `size_loop`, `encode_loop`, and
  `decode_loop` relate the extracted loops to them by induction on the fuel,
  with every `UInt64`/`UInt32` wrap discharged by a bound the guards
  establish (`Nat.two_pow_add_eq_or_of_lt` turns the decoder's `|||` into
  the addition the invariant needs); `round_trip` assembles them for every
  `UInt64`, every destination of at least ten bytes, and every fuel above
  ten, `round_trip_all` closes the decided `roundTripHolds`, and
  `size_le_ten` bounds the encoding. The decided instances are kept as
  regression. Canonicity is proved as well (`canonical`): whatever
  `varint_decode` accepts at offset zero, the encoder writes back byte for
  byte with the same length. `decode_loop_any` runs the extracted decoder on
  arbitrary bytes and characterizes a successful exit — the value is the
  `groups` the consumed bytes spell, every byte but the last carries the
  continuation bit — and `nbytes_groups` identifies the length; the decoder's
  rejection of a zero final group after a continuation byte (`80 00` is
  over-long, `zero_padding_rejected`), added when the first version of this
  proof found the gap, is what makes the last group nonzero. The two ZigZag
  inverse laws extend the round trip and canonicity to every `Int64`.
  `signed_round_trip` also identifies the exact size and cursor.
  `signed_short_atomic` covers insufficient capacity at any offset.
- `Oak/Stdlib/SortLaws.lean`: `sort_insertion_spec` — the extracted
  insertion sort returns a permutation (`Array.Perm`) of its input that is
  sorted (`SortedPrefix`), for every array below the `u32` index range and
  every fuel above twice its length, by induction over the two loops with
  `SortedExcept` (sorted but for one gap) as the inner invariant and the two
  stores shown to be `Array.swap`. `sort_heap_spec` — the extracted heap sort
  returns a sorted permutation for every array below `2^32` elements and
  every fuel above `3 n + 3`: `sift_loop_spec` keeps the heap edges above a
  floor except at the hole (`SiftInv`, with the hole's parent bounding its
  children once it has moved) and only permutes positions below `end`,
  `heap_build_spec` lowers the floor to zero, `heap_extract_spec` keeps a heap
  below a sorted tail that dominates it (`heap_root_max` moves the maximum
  out). For `sort_span`: `writeback_perm` — writing a permutation of the
  window `items[lo:hi]` back over it is a permutation of `items` for every
  `lo` and `hi`; `sort_span_small` — below thirteen elements the result is a
  sorted permutation (it is insertion sort); `sort_span_budget_zero` — with
  the depth budget spent the whole span is heap sorted, so the fallback path
  is a sorted permutation for every array below `2^32`. The pattern-defeating
  path beyond the threshold is also decided on twenty-four-element sorted,
  reversed, all-equal, organ-pipe, few-distinct and sawtooth inputs and a
  budget of one on the reversed sixteen; its universal laws are the two
  entries below (the extraction drops an out-of-range store, so permutation
  itself depends on the in-bounds proof of every swap).
- The extracted stable record sort uses the upper 24 bits of a word as its key.
  `sort_stable_end_spec` proves that endpoint addition clamps without overflow,
  and `sort_stable_next_pass` identifies the next merge width.
  `sort_stable_scratch_exact` proves that for every `u32` input length,
  at most 28 loop checks suffice to compute the maximum scheduled right
  run. `sort_stable_peak_pair` identifies a first pair
  attaining this maximum for every length above 16.
  `sort_stable_merge_fits` covers partial pairs anywhere in a pass, and
  `sort_stable_scratch_mono` proves that sizing once for the largest
  batch covers every shorter batch. [Workspace proofs](../../spec/lean/Oak/Stdlib/SortStableWorkspace.lean)
  `sort_stable_short_scratch` proves that rejection preserves both arrays.
  `sort_records_sorted_spec` characterizes the view check on every representable
  input. `sort_stable_ordered` proves that an ordered input preserves both arrays
  with sufficient workspace. `sort_stable_merge_tie` shows that each tied
  backward merge step takes the full right record for the later slot.
  [SortStableLaws.lean](../../spec/lean/Oak/Stdlib/SortStableLaws.lean)
  `sort_stable_insert_window` proves that every nonempty insertion window
  becomes a sorted permutation and its prefix and suffix stay intact. For
  each key, filtering the result yields the original sequence of full records.
  `sort_stable_short_spec` proves these ordering and stability guarantees
  through the public entry point for every batch of length `n ≤ 16`.
  Fuel `2n + 4` suffices, and every scratch element keeps its initial value.
  [Insertion proofs](../../spec/lean/Oak/Stdlib/SortStableInsertion.lean)
  `sort_stable_merge_window` proves that merging any two adjacent sorted
  runs with sufficient scratch preserves the full record sequence for each
  key, both surrounding ranges and the unused scratch tail. The result is a
  sorted permutation even when one run is empty. [Merge proof](../../spec/lean/Oak/Stdlib/SortStableMerge.lean)
  `sort_stable_first_pass_spec` proves the public sort returns a stable, sorted
  permutation for every batch of length `n ≤ 32` with sufficient scratch and
  fuel `2n + 4`. It covers both the merge and the boundary check that skips
  it when the two runs are already in order. [First-pass proof](../../spec/lean/Oak/Stdlib/SortStablePair.lean)
  `sort_stable_records_spec` covers the public call for every input length
  `n < 2^32`. Insertion builds sorted runs of width 16. Each pass combines
  adjacent runs and carries any unpaired tail forward. At the advertised
  capacity the call returns a sorted permutation with the original sequence
  of full records for each key. The workspace keeps its size and every slot
  beyond the advertised capacity. A short workspace returns both arrays
  untouched. Fuel `2n + 34` suffices for the extracted loops.
  [Full scheduler proof](../../spec/lean/Oak/Stdlib/SortStablePasses.lean)
  `sort_queue_entries_spec` proves the same public guarantees for a second
  instantiation with a phantom-tagged 16-bit queue ID and a 64-bit ticket.
  Marking the occurrences of each nonzero ticket preserves every comparison
  and array move in the packed sort. Together these projections recover the
  full sequence, including zero and repeated tickets.
  [Tagged queue proof](../../spec/lean/Oak/Stdlib/SortStableQueue.lean)
- [SortDedupLaws.lean](../../spec/lean/Oak/Stdlib/SortDedupLaws.lean)
  proves `sort_u32_dedup_by_group_spec` for the extracted record specialization.
  The upper 24 bits identify a key and the low byte carries its payload.
  For every input of length `n < 2^32`, fuel `n + 1` suffices to return
  the exact first original record from each adjacent run in order. The
  returned length fits the input and the backing array keeps its size.
  `sort_u32_dedup_distinct` proves that scalar compaction returns the full
  original array and length when neighboring values differ.
- `Oak/Stdlib/PdqsortLaws.lean`: `sort_span_perm`, `sort_span_budget_perm`
  and `sort_u32_span_perm` — the pattern-defeating quicksort returns a
  permutation of its input for every array below `2^32` elements, every
  depth budget and every fuel (partial correctness: whenever the extraction
  returns). Every helper is shown to permute the window when its indices are
  in bounds — `swap_perm` (the two guarded stores are `Array.swap`),
  `insertion_perm`, `heap_perm`, `reverse_perm`, `break_patterns_perm` (the
  three pattern-breaking swaps stay inside `[a, b)` because `pattern_mask_bound`
  bounds the mask below twice the length, including the full 32-bit mask), `choose_pivot_spec` (the array is
  untouched and the pivot lies in `[a, b)`), `partial_insertion_perm`,
  `partition_equal_spec` (the returned index lies in `[a + 1, b]`) and
  `partition_spec` (the split lies in `[a, b - 1]`) — and the main loop
  `sort_span_budget_u32.loop1` carries the range-stack invariant `StackInv`
  by fuel induction: every pushed range `[a_k, b_k)` satisfies
  `a_k ≤ b_k ≤ n` and `(b_k - a_k) · 2^k ≤ n`, the live range satisfies the
  same at the current depth, and because the loop continues with the smaller
  side and pushes only ranges of thirteen or more elements the depth never
  exceeds 29. `partition_push_depth` establishes that a push can start at
  depth 28 at most. `stack_index_toNat` places all three words inside the
  87-word array and `StackInv.push` preserves the range invariant.
  `push_hints_spec` proves that each push uses two bits and preserves
  all older hints. `resume_saved_frame` proves that a pop after finishing
  an empty range resumes with both saved endpoints, the entire budget word,
  the two saved hints and the older hint stack.
- `Oak/Stdlib/PdqsortWindows.lean`, `PdqsortHelpers.lean`,
  `PdqsortSorted.lean`: `sort_span_sorted`, `sort_span_budget_sorted`,
  `sort_u32_span_sorted` and the conjunction `sort_u32_span_correct` — the
  pattern-defeating quicksort returns a *sorted* permutation of its input
  under the same hypotheses (every array below `2^32` elements, every depth
  budget, every fuel, whenever it returns). `WinPerm a b xs ys` says `ys`
  agrees with `xs` outside `[a, b)` and draws every value inside from inside;
  every helper is one (`swap_win`, `break_patterns_win`, the window
  write-back `writeback_win`), and the insertion and heap windows are sorted
  by `sort_insertion_spec`/`sort_heap_spec` transported to any fuel through
  the fuel-monotonicity lemmas `insertion_mono_le`/`heap_mono_le`. The three
  helpers that decide the order carry postconditions: `partition_post` (the
  pivot value sits at `mid`, `[a, mid)` is at most it, `(mid, b)` at least
  it — the scans keep `a + 1 ≤ i ≤ j + 1 ≤ b` and cross exactly at
  `i = j + 1`), `partition_equal_post` (`[a, i')` at most the pivot value,
  `[i', b)` above it), and `partial_insertion_spec` (when it reports the
  range sorted, `SortedRange ys a b`; the left shift keeps the `ShiftInv`
  "sorted except at the moving hole" invariant and the right shift never
  touches positions below `i`). The main loop then carries the ordered-stack
  invariant by the same fuel induction as `span_loop_perm`: `Ord items stack
  depth a b` — any two positions that do not share a pending range (the
  current `[a, b)` or a stacked one) are already in order — and `Disj` —
  the pending ranges are pairwise disjoint. A window permutation of the
  current range keeps `Ord` (`ord_win`, because a value moved inside the
  range is compared against a position outside it that no stacked range
  shares); finishing a window drops the range (`ord_finish`); a partition
  replaces it by its two sides around the final pivot, one pushed at level
  `depth` and one continued (`ord_split`/`disj_split`, with `push_slots`
  showing the lower levels untouched); the equal-elements partition shrinks
  it to `[i', b)` because the element before the range is at least the pivot
  and, by `Ord`, at most everything inside, so the low side is all equal
  (`ord_equal_step`); a pop makes the top of the stack current (`ord_pop`).
  When the stack is empty and the range is done, `Ord` is `SortedPrefix`
  (`sorted_of_ord0`).
- `Oak/Stdlib/EncodingLaws.lean`: `hex_round_trip` — for every source below
  `2^31` bytes, either symbol case, a destination that holds exactly the
  encoding, and a decode destination that holds the source, `hex_encode`
  reports the encoded length and writes the symbols and `hex_decode` of them
  reports the source length and writes the source back; proved through the
  encoder's loop, both validation loops of `hex_scan`, and the decoder's
  loop, with the symbol and value tables read in the kernel
  (`decide +kernel`). Hexadecimal strictness is proved as well:
  `hex_decode_ok_iff` — for every source below `2^32` bytes and a
  destination that holds half of it, `hex_decode` succeeds exactly when the
  source has even length and every byte is a hexadecimal digit (`AllDigits`),
  otherwise reporting `InvalidLength` or `InvalidCharacter`; the proof tracks
  bit four of the validation scan's accumulated `|||` (`Bit4`), which the
  value table sets on every non-digit and only there. `hex_decode_encode` —
  whatever the decoder accepts, re-encoding the decoded bytes in lower case
  writes the source back with its letters lowered (`lowerHex`), so the
  decoder accepts exactly the encodings, up to case. Base32 has the RFC 4648
  §10 vectors decided here; its universal round trip is `Base32Laws.lean`.
- `Oak/Stdlib/Base64Laws.lean`: `base64_round_trip` — for every source below
  `2^31 - 8` bytes, either alphabet (standard or URL), padded or not, a
  destination that holds exactly the encoding (`encSize`), and a decode
  destination that holds the source, `base64_encode` reports the encoded
  length and `base64_decode` of its output reports the source length and
  writes the source back. `base64_size_exact` proves that the size API returns
  the mathematical output length when it fits and `SizeOverflow` otherwise, for
  every `u32` input and both padding choices. `b64_encode_spec` characterizes the encoder's
  output position by position (symbols below `symCount`, pads after, the
  rest untouched) through the three-to-four group loop and its one- and
  two-byte tails; `unpadded_length_spec` shows the decoder's padding strip
  counts exactly the pads written; `b64_scan_spec` shows the validation
  scan's accumulated `|||` stays below 64 on symbols; `decoded_size_spec`
  and the group loop with its tails close the decode. The kernel checks the
  24-bit word identities at each bit position and evaluates the symbol tables directly.
- `Oak/Stdlib/PercentLaws.lean`: `percent_round_trip` — for every representable source
  whose encoded output fits the destination, and every keep set that holds no `%` (and no `+`
  when `+` decodes as a space), `percent_encode` reports the length of the
  blocks it writes (`encFrom`: a kept byte as itself, any other as `%` and
  two upper-case digits) and `percent_decode` of those bytes reports the
  source length and writes the source back. `kept_spec` relates the
  keep-set scan to `unres || anyFrom`. `percent_encoded_size_spec` proves exact
  sizing and overflow. `percent_encode_short` proves error precedence and
  preservation of a short destination. `percent_write_loop` characterizes
  each output position; `decoded_size_loop` shows the
  validation scan stays valid on the blocks (every `%` has three bytes and
  two digits below sixteen); `percent_decode_loop` reads each block back,
  the two digits through `upper_digits_join'` (decided over the 256 bytes).
- `Oak/Stdlib/Base32Laws.lean`: `base32_round_trip` — for every source of at
  most `2684354555` bytes (the padded size limit), either alphabet
  (standard or base32hex), padded or not, a destination that holds exactly
  the encoding (`encSize32`), and a decode destination that holds the
  source, `base32_encode` reports the encoded length and `base32_decode` of
  its output reports the source length and writes the source back.
  `b32_encode_spec` characterizes the encoder position by position through
  the five-to-eight group loop (`enc_loop2_unroll` folds the byte loop into
  the 40-bit word, `enc_loop3_spec` the symbol loop into `encSlot`) and its
  four tail lengths (`partial32`); `unpadded_length_spec32` shows the
  padding strip counts exactly the pads written and the misplaced-pad scan
  runs clean; `valid_loop32` shows every symbol's value is below 32;
  `decoded_size_spec32` closes the size with the canonical check on the
  last symbol's unused bits (`tail1_unused` … `tail4_unused`); `dec_word`
  shows the decoder's word loop reassembles the encoder's word
  (`reassemble8`, the fields past a partial group being zero), and
  `dec_loop1_spec` writes the bytes back (`bytes_of_w40`). The word
  identities are `bv_decide` facts on `UInt64`; the tables are read in the
  kernel. `base32_size_exact` proves the size and overflow results for every
  `u32` input, including the final partial group with padding disabled.
- `Oak/Stdlib/Base64StrictLaws.lean`: `base64_decode_ok_iff` — for every text
  below `2^31 - 8` bytes, `base64_decode` succeeds iff the text is an
  encoding (`Encoded b src url pad` for some source `b` the destination
  holds and some padding choice). For every representable input length,
  `base64_decode_strict` builds the witness from a successful decode:
  the bytes the decoder wrote (`dst'.extract 0 n`) are a source whose
  encoding — padded iff the text carries padding — is the text; the
  converse is `base64_decode_encoded`, the decode half of the round trip,
  split out of `base64_round_trip`. The rejection half follows the decoder
  on arbitrary input: `unpadded_length_gen` (the padding strip counts
  trailing `=`, at most two, and refuses inconsistent padding), `Bit6` (the
  scan's accumulated `|||` carries bit 6 once a byte outside the alphabet is
  seen, its table value being exactly 64, so `all_symbols_of_scan` recovers
  `AllSymbols` from a scan below 64), `decoded_size_gen` (the length and
  canonical checks), `b64_decode_of_size` (the group loop and the tails on
  any accepted text), and `encoded_of_decoded` (the decoded bytes
  reassemble into the decoder's words, whose six-bit fields are the symbol
  values — `sixbit_of_word`, `sixbit_of_tail2`, `sixbit_of_tail3` — and
  `symbol_symValue` inverts the value table on the alphabet).
- `Oak/Stdlib/PercentStrictLaws.lean`: `percent_decode_ok_iff` — for every
  text below `2^32 - 3` bytes, `percent_decode` succeeds iff the reference
  decoder `pdec` accepts it (every `%` starts two hexadecimal digits, read
  through `hvU`), reporting exactly its length; `percent_decode_strict`
  gives the three outcomes — `InvalidCharacter` when `pdec` refuses,
  `DestinationTooSmall` when the destination is short, and otherwise the
  decoded bytes written in order (`spelledByte` for a `%XX` block,
  `plainByte` for anything else, `+` as a space when asked) with the rest
  of the destination untouched. `percent_decoded_size_ok_iff` is the size
  pass alone; `pdec_size_loop` and `pdec_decode_loop` relate the extracted
  loops to `pdec` by strong induction on the remaining input.
- `Oak/Stdlib/Base32StrictLaws.lean`: `base32_decode_ok_iff` — for every text
  below `2^32 - 8` bytes, `base32_decode` succeeds iff the text with its
  letters uppercased (`src.map upper32`) is an encoding of a source the
  destination holds: the decoder folds case (its value tables read `a`–`z`
  as `A`–`Z`), so strictness holds up to case, as `hex_decode_ok_iff` does
  for hexadecimal. `base32_decode_strict` builds the witness: the bytes the
  decoder wrote are a source whose encoding — padded iff the text carries
  padding — is the uppercased text (`Encoded32`); the converse goes through
  `Encoded32V`, the encoding as the decoder reads it (symbol values and pad
  positions only), which `base32_decode_encoded` in `Base32Laws.lean` now
  takes and which an encoding up to case satisfies (`Encoded32V_of_upper`,
  by `val32_upper`). The rejection half follows the decoder on arbitrary
  input: `unpadded_length_gen32` (the strip counts up to six trailing `=`,
  the misplaced-pad scan refuses a `=` in the body, the padding must
  complete a group), `valid_loop_gen32` (the scan reports clean only when
  every value is below 32), `decoded_size_gen32` (the length check refuses
  one, three, or six symbols past a group; the canonical check reads the
  last symbol's unused bits), `b32_decode_of_size` (the group loop on any
  accepted text writes the bytes of `decWord32`), and `encoded_of_decoded32`
  (the decoded bytes reassemble into words whose five-bit fields are the
  symbol values — `fld_reW8` for a full group, `fld_reW2` … `fld_reW7` for
  the four tail lengths under their canonical bits — and `symbol_val32`
  inverts the value table onto the uppercased byte).
- `Oak/Stdlib/UuidLaws.lean`: every generator builds its value as two
  big-endian words and stores them once, so a call reduces to the literal
  array `words hi lo` (`put_words_eq`) and the field identities are
  `bv_decide` facts. `Stamped v x` says `uuid_version` reads `v` and
  `uuid_variant` the RFC variant. For every generator state and every
  sixteen-byte destination: `uuid_v4_spec`, `uuid_v4_from_bytes_spec`,
  `uuid_v8_spec` (stamped 4, 4, 8); `uuid_v7_spec`,
  `uuid_v7_from_bytes_spec` (stamped 7, and `uuid_v7_millis` recovers every
  timestamp up to `2^48 - 1`); `uuid_v1_spec`, `uuid_v6_spec` (stamped, and
  `uuid_gregorian_ticks` recovers every 60-bit tick count);
  `uuid_v3_stamped`, `uuid_v5_stamped` (stamped whenever the call returns:
  partial correctness, the digest loops are not bounded by a constant) with
  `uuid_v3_refused`, `uuid_v5_refused`. The monotonic generator is restated
  as `exhausted`, `advance` and `monoValue`: `uuid_v7_monotonic_ok`,
  `_range`, `_end`, `_short` (and the four `_from_bytes` forms) say exactly
  what a call returns in each case, the refusals with the generator, the
  random state and the destination unchanged; `advance_wf` and
  `advance_before` say an admitted step leaves a 48-bit timestamp and a
  42-bit counter and moves (timestamp, counter) strictly forward whatever the
  record held and whatever the clock did; `monoValue_compare` (through
  `compare_words`, the sixteen-way first-difference case split of
  `uuid_compare` on two stored values) says that order is the bytewise
  order. Together: `uuid_v7_monotonic_increasing` and
  `uuid_v7_monotonic_from_bytes_increasing` — two successive successful
  calls on one generator compare `-1`, with no other precondition — and
  `run_increasing`, the same across any number of admitted steps;
  `uuid_v7_monotonic_spec` adds version 7, the variant, and a timestamp at
  or after the clock reading. Text: `uuid_format_eq` (exactly `textOf upper
  x`), `uuid_parse_text`, `uuid_format_parse` (the identity in either
  case); `uuid_parse_any_text` and `uuid_parse_any_wrapped` (the hyphenated,
  32-digit, URN and braced spellings of a value — `textOf`, `simpleOf`,
  `urnOf`, `bracedOf` — parse back to it); `uuid_parse_any_canonical`,
  `_simple`, `_urn`, `_braced` (`uuid_parse_any` is the parser of that
  length on every input, accepted or not); `uuid_parse_framed`, `uuid_parse_simple_framed`,
  `uuid_parse_urn_framed`, `uuid_parse_braced_framed`,
  `uuid_parse_any_framed`, `uuid_format_framed` (a refusal returns the
  destination it was given, for every destination and input);
  `uuid_v4_short`, `uuid_v7_short`, `uuid_v7_out_of_range`; `uuid_nil_spec`,
  `uuid_max_spec`. The two table facts (a symbol decodes to its nibble) are
  read in the kernel over `Fin 256`. Decided in the kernel, not laws: the
  RFC 9562 Appendix A.1 to A.6 and B.1 vectors (`uuid_v1_rfc_vector` …
  `uuid_v8_rfc_vector`), the version 3 and 5 ones running the extracted MD5
  and SHA-1, and `uuid_v4_batch_three`, `uuid_v7_monotonic_batch_three` (a
  batch of three values is its three single calls, the monotonic one
  carrying inside the batch). Not proved: that MD5 and SHA-1 are the RFC
  1321 and FIPS 180-4 functions on every input; that a batch equals its
  single calls for every length (the induction over the batch loop is not
  written; differential and property tests cover it); `uuidsecure`, which
  imports `crypto/drbg`, is not extracted, and of `uuidsimd` only the
  vector kernel is (below). The `bv_decide` steps
  depend on that tactic's certificate-checking axioms (`#print axioms` lists
  them), as they did before this round.
- `Oak/Stdlib/UuidTextLaws.lean`, `UuidFormsLaws.lean`,
  `UuidBytesLaws.lean`: the converse half of the text laws and the order,
  for every input. `WellFormed s` is the grammar of RFC 9562 section 4
  (thirty-six characters, `-` at 8, 13, 18 and 23, a hexadecimal digit of
  either case elsewhere). `uuid_parse_ok_iff`: `uuid_parse` accepts exactly
  the well-formed texts; `uuid_parse_ok`, `uuid_parse_malformed`,
  `uuid_parse_length`, `uuid_parse_short` give the result on every input
  (the bytes the digits spell; InvalidCharacter; InvalidLength;
  DestinationTooSmall, which is tested before any character).
  `uuid_parse_format`: parse then format is the text with its letters in the
  requested case, so with `uuid_format_parse` the two are inverse up to
  case; `uuid_parse_case`: two well-formed texts parse to one value exactly
  when they are equal up to case. `uuid_parse_any_ok_iff`: the lenient
  parser accepts exactly `WellFormed`, `SimpleForm` (thirty-two digits),
  `UrnForm` (`urn:uuid:` in any case, then the hyphenated form) and
  `BracedForm`, with `_ok` and `_malformed` laws per form and
  `uuid_parse_any_length`. `uuid_compare_eq`: on operands of any lengths
  `uuid_compare` is shorter-first, then `cmpFrom`, the first differing
  byte; hence `uuid_compare_eq_zero_iff`, `uuid_compare_lt_iff`,
  `uuid_compare_gt_iff`, `uuid_compare_cases`, `uuid_compare_swap`,
  `uuid_compare_trans` (a strict total order, the bytewise one on values).
  `uuid_equal_eq`, `uuid_equal_other`, `uuid_equal_iff_compare`;
  `uuid_is_nil_iff`, `uuid_is_max_iff`. `uuid_v4_from_bytes_bytes`,
  `uuid_v7_from_bytes_bytes`: the exact sixteen bytes of RFC 9562 sections
  5.4 and 5.7 for every input (only the version nibble of byte 6 and the
  top two bits of byte 8 differ from the caller's bytes; the timestamp is
  big-endian in bytes 0..5); `uuid_v4_eq`, `uuid_v7_eq` for the package's
  generator. `exhausted_wf_iff`: on reachable states the monotonic
  generator's CounterOverflow is the single state at timestamp `2^48 - 1`
  with counter `2^42 - 1`. The loops of `uuid_compare`, `uuid_equal` and
  `uuid_is_max` are handled by induction over the extracted loop functions
  (`compare_loop`, `equal_loop`, `is_max_loop`), with fuel above the
  length. Preconditions the proofs carry that the code does not check:
  lengths below `2^32` (an Oak length is a `u32`; the extraction reads
  `Array.size` through `toUInt32`), and a destination of exactly sixteen
  bytes where the code accepts sixteen or more.
- `Oak/Stdlib/UuidSimdLaws.lean`, over `UuidSimdExtracted.lean`: the
  extraction of `uuidsimd`'s vector kernel `chunk`, of its lookup tables,
  and of three drivers (`drive_chunk_a`, `_b`, `_c`, in
  `compiler/lean_stdlib_extract_test.go`) that make the three calls of the
  loop body with those tables; the vector operations are the lane-wise
  model `Oak.Simd.Bytes16`. `chunk_eq` gives every lane of `chunk` for any
  operands. `drive_chunk_a_eq`, `drive_chunk_b_eq`, `drive_chunk_c_eq`: for
  every sixteen-byte value and either case the three vectors are
  characters 0..15, 16..31 and 20..35 of `textOf upper x`, the text
  `uuid_format` writes; `chunks_cover` and `kernel_is_scalar`: stored at
  offsets 0, 16 and 20 they are that text byte for byte. Each lane is one
  of three kinds (high digit, low digit, hyphen), decided over every byte
  in the kernel (`lane_hi`, `lane_lo`, `lane_hy`). Not proved:
  `uuidsimd_format` itself, whose loop stores through `simd.store_u8x16`
  (outside the extracted subset) and is excluded; its loads, store offsets,
  length checks and behavior on more than one value are covered by the
  differential and property tests only.

- `Oak/Stdlib/TestingPropertyLaws.lean` (over `TestingPropertyExtracted.lean`,
  the generators of `testing/property`; `110-testing.md`, "Generators"): for
  every one-cell cursor and every tape below `2^32` bytes, `word_total` — a
  draw succeeds, consumes four bytes or exhausts the tape, and is zero when
  fewer than four remain; `range_total` — `range` succeeds and its value is
  inside `[low, high]`; `range_exhausted` — an exhausted tape draws `low`;
  `range_mono` with `scale_mono` — a smaller word gives a value no larger,
  the shrinking rule; `scale_eq`/`scale_lt` — the scaling is
  `floor(w * n / 2^32)` and below `n`. The other generators extract and are
  not yet proved.
- `Oak/Stdlib/UuidLaws.lean`: for every one-cell generator state and every
  sixteen-byte destination, `uuid_v4_spec` — `uuid_v4` succeeds and the
  value reports version 4 (`uuid_version`) and the RFC variant
  (`uuid_variant`); `uuid_v7_spec` — for every timestamp below `2^48`,
  `uuid_v7` succeeds, reports version 7 and the RFC variant, and
  `uuid_v7_millis` recovers the timestamp; `uuid_format_parse` — for every
  sixteen-byte value, `uuid_format` writes exactly `textOf upper x` (two
  digits per byte in the requested case, hyphens at 8, 13, 18, 23) and
  `uuid_parse` reads it back to the value, in either case. Every loop in the
  package runs a fixed number of times, so the proofs unroll the extracted
  loops by simplification; the byte identities are `bv_decide` facts, the
  two table facts (a symbol decodes to its nibble, a symbol is never a
  hyphen) are read in the kernel over `Fin 256`, and writing every slot of a
  fixed-size destination in order is shown to yield a literal array
  (`overwrite36`, `overwrite16`) that the parser reads at literal positions.
- `Oak/Stdlib/StridedLaws.lean` over `Oak/Views.lean`: the strided view
  package (`stdlib/strided.oak`, lifted from the ml tensor compiler). The
  value operations extract as straight-line `u32`/`u64` arithmetic with
  no fueled loop, which is what makes the bridge universal: under the
  invariant `Wf` (rank, normal-form padding, positive extents, a count
  below `2^32`, the last position below the buffer length),
  `address_spec` shows `address` is the hand model's `index` with no wrap
  and in bounds, the constructors establish `Wf` (`contiguous_wf`,
  `checked_wf`), `permute_wf`/`expand_wf`/`shrink_wf` show an accepted
  call is the model's operation and keeps `Wf`, `reshape_wf` shows an
  accepted reshape keeps `Wf` (through the last-position comparison
  `settle` makes, without a proof of the regrouping walk), and
  `is_contiguous_iff` shows the contiguity predicate is exactly row-major
  addressing. The hand model carries the algebra: the nine theorems
  ported from ml and the general permutation, shrink, composition and
  contiguity laws added with the lift. The package has no state, so
  ml's arena invariant has no counterpart.
  Not proved: that the regrouping walk of `reshape` addresses the same
  elements (pairwise in the model, three evaluated instances, and an
  exact differential test).
- `Oak/Stdlib/CanonLaws.lean`: the canonical order's rules
  (`stdlib/canon.oak`, lifted from the ml tensor compiler), over two
  extractions of one source: `CanonExtracted.lean` with Lean's `Float32`
  and `CanonBitsExtracted.lean` under the bit-level float rendering of
  section 3. The measured constants `TILE_GROUPS` and `SPLIT_THREADS` are
  opaque, so each theorem covers every value a load may admit. Ported
  from ml: the lane rules answer 1, 4, 8, 32 or 256
  (`lanes_rule_cases` and its corollaries), a tiled shape gets one lane
  (`matmul_lanes_tiled`), the split count is a power of two up to 64
  (`matmul_splits_cases`), and `plus` is `Oak.FloatOps.add32`
  (`plus_is_add32`). New: every lane count a rule returns passes the
  assertion `reduce.lanes` makes (`lanes_rule_admissible`), the split
  count divides the inner axis and a real split leaves chunks of at least
  32 (`matmul_splits_divides`, `matmul_splits_chunk`), and
  `sum_grouping_immaterial` restates `Oak.Reduce.lanes_eq_left` beside
  the rules it licenses. Not proved: that the extracted `canonical_sum`
  loops refine `Oak.Reduce.lanes` (the same gap `reduce` has).
- `Oak/Stdlib/UuidSharedLaws.lean`: the pure part of `uuidshared` (the
  entry point `uuidshared_v7` is an atomic compare-exchange loop and is
  excluded from the extraction). For every word and clock reading:
  `pack_millis`, `pack_counter`, `pack_unpack` (the packing round-trips);
  `next_gt` (the successor is strictly greater unless `exhausted`, which
  `exhausted_iff` shows is only the largest word); `next_millis_ge`,
  `next_not_behind`, `next_fresh`, `next_stale` (the timestamp never
  decreases and is never behind the clock; a stalled or reversed clock only
  counts); `value_eq`, `value_stamped`, `value_millis` (the UUID of a word
  is a version 7 value carrying the word's timestamp, read by the `uuid`
  package's own functions); `value_compare`, `value_injective` (word order
  is `uuid_compare` order and distinct words are distinct values, whatever
  the random bits). Not proved: every concurrent property, which is
  model-checked in `spec/tla/uuid` and stress-tested.
- `Oak/Stdlib/UuidSharedSequential.lean`: NOT about an extraction. The
  extraction fails closed on atomics, so `uuidshared_v7` has no extracted
  form; `v7Seq` is a hand transcription of its body, line for line, over a
  cell that only the call touches (`casSeq` is a compare-exchange with no
  other writer), whose pure callees are the extracted
  `uuidshared_exhausted`, `uuidshared_next` and `uuidshared_value`. For
  every word, clock reading and random word: `v7Seq_outcome` and
  `v7Seq_ok_iff` (DestinationTooSmall, TimestampOutOfRange, CounterOverflow
  exactly when the cell is `2^64 - 1`, otherwise the cell becomes
  `next word now` and the value is that word's UUID; a refusal changes
  nothing); `v7Seq_increasing` (two successive successful calls: the second
  value is greater under `uuid_compare`, whatever the two clock readings);
  `seqRun_increasing` (any number of calls later, for every sequence of
  clock readings); `seqRun_overflow` and `seqRun_stale` (a run stops only
  at a reading above `2^48 - 1` or at the cell `2^64 - 1`; while no reading
  passes the cell's timestamp exactly `2^64 - 1 - w` calls succeed from the
  word `w`). This is the sequential step. Linearizability, and distinctness
  and order across threads, are model-checked in `spec/tla/uuid` only.
- `Oak/Stdlib/RandomLaws.lean`: `random_next_spec` — the extracted step is
  the xoshiro256** reference `refNext` on the one-cell state; `random_below_lt`
  — a successful draw is below a non-zero bound; `random_range_mem` — a
  successful draw lies in `[low, high]`, including the full-range case.

- `Oak/Stdlib/CrdtCounterLaws.lean`, `CrdtRegisterLaws.lean`,
  `CrdtLaws.lean` (the `crdt` package, [106-crdt.md](106-crdt.md)):
  `vv_merge_spec` — the extracted merge loop of version vectors, G-Counters
  and PN-Counters returns the pointwise maximum `vvJoin`, by induction over
  the loop, and `vvJoin_refines` — read as frontiers it is
  `Oak.CausalFrontier.join`; `vvJoin_comm`, `vvJoin_assoc`, `vvJoin_idem`;
  `gcounter_inc_spec` (checked, adds exactly the amount, stores nothing on
  error), `vv_sum_spec` (the saturating sum of the words),
  `gcounter_apply_delta_spec` (the delta is merged as a state),
  `pnDiff_toInt` (the clamped difference); `lwwLess_total`,
  `lwwJoin_comm`, `lwwJoin_assoc`, `lwwJoin_idem`, `lww_apply_max` (the
  register holds the maximum of the total order, tie-break included);
  `hlc_now_increases`, `hlc_recv_dominates`, `hlc_recv_total`; and
  `gset_merge_failure_frame`, `lwwset_merge_failure_frame`,
  `dots_merge_failure_frame` (a merge that reports an error returns its
  destination unchanged, for every input and fuel), with
  `bcounter_inc_failure_frame`, `bcounter_dec_failure_frame` and
  `bcounter_transfer_failure_frame` for the bounded counter
  (`CrdtBoundedLaws.lean`). `Oak/Stdlib/CrdtMergeRefinement.lean` relates
  the package's sorted merges to the hand models of `CrdtSetLaws.lean` and
  `CrdtDotsLaws.lean`, by induction over the fuel of each extracted loop:
  `gset_merge_spec`, `lwwset_merge_spec`, `dots_merge_spec` — for span
  lengths below `2^32` and fuel above the source lengths (and, for the dot
  store, three vectors of one length and strictly increasing source
  clouds), the extracted merge returns `Ok` with a list function of its
  sources (`gsetUnion`, `lwwUnion`, `dotsJoinState`) stored at the front
  of the destination exactly when it fits, `Err(.Full)` and the
  destination unchanged otherwise; `gsetUnion_refines`,
  `lwwUnion_refines`, `dotsJoinState_refines` — that function is the
  model's join (`setLattice`, `lwwSetLattice`, `DotStore.join`);
  `gset_merge_refines`, `lwwset_merge_refines`, `dots_merge_refines` —
  the two combined, with a valid result; `gsetOf_inj`, `lwwOf_inj`,
  `dotsOf_inj` — valid layouts are canonical; and from these
  `gset_merge_comm`/`_assoc`/`_idem`, `lwwset_merge_comm`/`_assoc`/`_idem`,
  `dots_merge_comm`/`_assoc`/`_idem` and the `Semilattice`s
  `gsetMergeLattice`, `lwwMergeLattice`, `dotsMergeLattice` on valid
  states: the extracted merges are commutative, associative and
  idempotent, so `Semilattice.converges` holds for what they compute. The
  loop proofs cover the binary search of `gset_contains` (inside
  `ctx_contains`), `causal_frontier_join_into`, `ctx_compact` and the
  counting passes `gset_union_count`, `lwwset_union_count`,
  `dots_join_count`. Four packing facts about dots are `bv_decide` facts
  and carry its native-checker axioms.
  `Oak/Stdlib/CrdtMutatorRefinement.lean` adds, by the same method:
  `gset_valid_spec`, `lwwset_valid_spec`, `dots_valid_spec` — for span
  lengths below `2^32` and fuel above the lengths, the extracted validity
  check returns `true` exactly when the validity proposition holds
  (`GSetValid`, `LwwValid`, and `DotsChecked`: `DotsValid` with every
  entry's dot observed), and `gset_merge_checked`, `lwwset_merge_checked`,
  `dots_merge_checked` — the merge theorems with the check's result as
  the hypothesis; `gset_add_spec` and `lwwset_touch_spec` (`lwwset_add`,
  `lwwset_remove`) — on a valid set with fuel above its count, every
  outcome of the mutator: unchanged or updated in place, `Err(.Full)` with
  nothing written, or inserted in order, the live prefix being `gsetUnion`
  or `lwwUnion` of the old set and the one-element delta, with
  `gset_add_shape`, `lwwset_touch_shape`, `lwwset_touch_invalid` for the
  refused calls; `gset_add_refines`, `lwwset_add_refines`,
  `lwwset_remove_refines` — the result is the model's join with the
  delta; `gset_add_eq_merge_delta`, `lwwset_touch_eq_merge_delta` — a
  successful extracted merge of the old set with the delta leaves the
  same live storage as the mutator. The loop proofs cover
  `gset_lower_span`, `lwwset_lower_span`, `words_shift_up` (window and
  write-back) and the shift loop of `lwwset_touch`. `Oak/Stdlib/CrdtDotsMutatorRefinement.lean` adds `ctx_add_spec` — for
  a valid context, a dot whose actor is in the vector, room for one more
  cloud word and fuel above `count + 2`, the extracted `ctx_add` leaves
  `compactL` of the old vector against `gsetUnion` of the old cloud and
  the dot (with `ctx_add_has`, `ctx_add_valid`), by induction over its
  absorb loop, `gset_lower_span`, `words_shift_up` and both paths of
  `words_shift_down`; `dots_assign_live_seq` and `dots_clear_no_live` —
  the shape of the deltas the entry mutators return, for every input and
  fuel; and `dots_assign_not_compact`, a kernel-checked instance on which
  `dots_assign` turns a state `dots_valid` accepts into one it refuses.
  `Oak/Stdlib/CrdtDotsAssignRefinement.lean` adds `dots_assign_spec` —
  for a range `lo <= hi <= count` inside the storage, span lengths below
  `2^32` and fuel above `count + 1`, every outcome of `dots_assign`: the
  three errors with nothing written, or `Ok` with the delta, the live
  entries `old[0, lo) ++ [entry] ++ old[hi, count)`, the storage past them
  untouched, the vector word advanced and the removed entries recorded —
  by induction over the recording loop, `dots_shift_up` and both paths of
  `dots_shift_down`; and `dots_assign_refines` — on a state `dots_valid`
  accepts, with the callers' sort guarantee, a range holding exactly the
  entries a predicate drops and a cloud without a dot of the actor, the
  state after satisfies `DotsChecked` and denotes `DotStore.assign`
  (`assignState_checked`, `assignState_refines`, `nextDot_fresh`); the
  fields of the new dot (`pack_next_fields`) are a `bv_decide` fact.
  `dots_clear_spec` and `dots_clear_refines` are the same for
  `dots_clear`: `Err(.Full)` with nothing written or `Ok` with the live
  entries `old[0, lo) ++ old[hi, count)`, and on a state `dots_valid`
  accepts with a range holding exactly the dropped entries the state
  after satisfies `DotsChecked` and denotes `DotStore.clear`
  (`clearState_checked`, `clearState_refines`).
  `dots_apply_delta_spec` — on a state `dots_valid` accepts, with fuel above the entry, cloud and dead
  lengths plus three, every outcome of `dots_apply_delta`:
  `Err(.ActorOutOfRange)` or `Err(.Full)` (`DeltaFull`) with nothing
  written, or `Ok` with a live state that is `Applied` (checked again,
  the old entries not listed dead plus the fresh live entry, the context
  enlarged by the delta's dots) — by induction over its checking loop and
  its applying loop (`apply_loop1`, `apply_loop2`), with `dots_seek_spec`,
  `dots_find_spec`, `ctx_contains_span_spec` and `ctx_add_room`
  (`ctx_add_spec` with room required only for a dot that takes a cloud
  word, which is what `dots_apply_delta` provides at its two calls);
  `dots_apply_delta_refines` — for a delta whose dots name one event
  each, that state denotes `DotStore.join` with the delta;
  `dots_apply_delta_seq_zero` — a live dot the vector covers is not
  inserted; and the kernel-checked instances
  `dots_apply_delta_two_keys` and `dots_apply_delta_live_dead`, where
  `dots_apply_delta` and `dots_merge` differ on deltas outside that
  condition.
  `dots_assign_eq_apply_delta` and `dots_clear_eq_apply_delta` are the
  delta-mutator law over the extraction: on a state in which a dot is
  attached to one key, `dots_apply_delta` given the state the mutator
  started from and the delta it returned leaves the same entries, vector
  and cloud as the mutator.
  The wrappers that are one `dots_assign` or `dots_clear` after searches
  that do not write (`key_range` for `dots_lower` and `dots_upper`):
  `awset_add_delta_refines`, `awset_add_refines` (`DotStore.add`),
  `awset_remove_delta_refines`, `awset_remove_refines`
  (`DotStore.remove`), `mvreg_write_delta_refines`, `mvreg_write_refines`
  (`DotStore.assign` dropping every sibling), and the equalities that
  make the flags and the set-valued map instances of them
  (`ewflag_enable_eq`, `dwflag_disable_eq`, `ewflag_disable_eq`,
  `dwflag_enable_eq`, `ormap_set_add_delta_eq`, `ormap_set_add_eq`,
  `ormap_set_remove_delta_eq`, `ormap_set_remove_eq`).
  `Oak/Stdlib/CrdtWrapperRefinement.lean` adds the remove-wins set,
  whose keys are packed words. `rwset_event_eq`: on a sorted store and an
  element below `2^63`, `rwset_event` is one `dots_assign` at the range
  of the element's entries of either polarity (`RwRange`; `dots_lower`
  and two `dots_upper` calls that do not write) under the key
  `2e + polarity` (`rwKey`), for every outcome of `dots_assign`;
  `rwset_event_invalid`: a larger element is `Err(.Invalid)` with
  nothing written. `rwset_event_refines` and the four public wrappers
  (`rwset_add_delta_refines`, `rwset_add_refines`,
  `rwset_remove_delta_refines`, `rwset_remove_refines`): on a state
  `dots_valid` accepts, the state after satisfies `DotsChecked` and,
  read through the packing (`rwStore`, an instance of `DotStore.unpack`
  that loses no entry: `rwStore_entries`), is `rwAdd` or `rwRemove` of
  `CrdtRemoveWinsLaws.lean`. The packing facts (`rwKey_inj`,
  `rwKey_shift`, `rwKey_surj` and the order facts) are `bv_decide`
  facts. The map of registers, in the same file: `ormap_span_spec` —
  on a sorted store `ormap_span` returns the range of the entries whose
  high 32 bits are `k` (`MapRange`; two `dots_lower` calls, or one and
  `count` for `k = 2^32 - 1`) and writes nothing; `ormap_put_event_eq`
  and `ormap_remove_delta_eq` — `ormap_put_event` is one `dots_assign`
  and `ormap_remove_delta` one `dots_clear` at that range, for every
  outcome; `ormap_put_event_refines`, `ormap_put_delta_refines`,
  `ormap_put_refines`, `ormap_remove_delta_refines`,
  `ormap_remove_refines` — on a state `dots_valid` accepts, the state
  after satisfies `DotsChecked` and, read through the packing
  `k << 32 | value` (`mapStore`, which loses no entry:
  `mapStore_entries`), is `OrMap.put` or `OrMap.remove` of
  `CrdtMapLaws.lean`. The delta-mutator law is restated there for each
  public function that returns a delta (`DeltaLaw`;
  `awset_add_delta_law`, `awset_remove_delta_law`,
  `mvreg_write_delta_law`, `rwset_add_delta_law`,
  `rwset_remove_delta_law`, `ormap_put_delta_law`,
  `ormap_remove_delta_law`).
  `Oak/Stdlib/CrdtMapCounterRefinement.lean` adds the increment of the
  counter-valued map, the one mutator that is not a single `dots_assign`
  or `dots_clear`: `ormap_counter_event_refines` — on a state
  `dots_valid` accepts in which the actor holds at most one entry of the
  key (`OwnOnce`, which the code does not check), the search stops at
  the actor's entry or at the end of the key's range
  (`counter_search_loop`), and both success paths — a new entry
  (`counter_event_new`), or `dots_clear` of the actor's entry and
  `dots_assign` of the sum on the intermediate state, neither of which
  fails (`counter_event_replace`) — return `Ok`, leave a state that
  satisfies `DotsChecked`, and denote `OrMap.counterInc` through
  `counterStore`, which reads the actor from the entry's dot and the
  count from the low 32 bits of its key. `ormap_counter_event_two_own`
  is a kernel-checked state with two entries of the actor: the code
  replaces the first and keeps the second.
  `Oak/Stdlib/CrdtSeqRefinement.lean` starts the sequence:
  `seq_valid_spec` — `seq_valid` decides the state's invariant
  `SeqValid`; `seq_len_spec`, `seq_read_spec`, `seq_read_full` — under
  `IndexReads` (the index describes the nodes) the reads return the
  document `doc`, the values of the nodes of the Fugue traversal `order`
  that are not deleted. `seq_read_stale_index` is a kernel-checked
  instance in which the header test of the reads passes on a stale index.
  `seq_apply_delete_spec`, `seq_apply_delete_doc` — a remote delete
  keeps `SeqValid` and the mutators' index invariant `Indexed` and
  removes exactly its element from `doc`; `seq_locate_spec`,
  `seq_delete_spec` — a local delete erases the element at its position
  and returns its delta (`seq_delete_delta`); `applyDeletes_converges` —
  deletes converge.
  `Oak/Stdlib/CrdtSeqTreeRefinement.lean`, `…PlaceRefinement.lean`,
  `…InsertRefinement.lean` and `…ApplyRefinement.lean` are the remote
  insert: `Depths` — the invariant of the two depth columns, which the
  deletes keep (`seq_apply_delete_depths`, `seq_delete_depths`);
  `seq_place_spec` — what `seq_place` writes; `orderC_insert` — the
  order with a new leaf is the old one with the leaf at the slot the
  column search finds (`scan_siblings`, `seq_right_slot_spec`,
  `seq_left_slot_spec`); `seq_apply_insert_new` — a well-formed new node
  whose parent and right origin are held is inserted, the state stays
  valid, the index keeps `Indexed` and `Depths`, the order is the old
  one with the node at that slot and `doc` gains exactly its value;
  `seq_apply_insert_held` — a held node gets the delta's deleted bit;
  `seq_apply_insert_refused` — the refusals write nothing.
  `Oak/Stdlib/CrdtSeqLocalRefinement.lean` is the local insert:
  `seq_insert_spec` — `doc` afterwards is the old one with the value at
  the position, the state stays valid and the index keeps both
  invariants; `seq_insert_delta` — the returned node replayed by
  `seq_apply_insert` at a replica with the same live nodes gives the
  same live nodes; `seq_insert_refused` — the five refusals write
  nothing.
  `Oak/Stdlib/CrdtSeqShapeRefinement.lean`, `…LinkRefinement.lean`,
  `…WalkRefinement.lean` and `…IndexRefinement.lean` are `seq_index`:
  `seq_index_spec` — on a valid state it terminates, answers `Ok` with
  the length of `doc` and writes an index that satisfies `Indexed` and
  `Depths` when the nodes are a tree under the root, and answers
  `Invalid` with the index untouched when they are not
  (`seq_index_tree`, `seq_index_not_tree`, `rooted_iff`);
  `seq_index_full` — too little room answers `Full`; `order_deep`,
  `order_nodup`, `once_of_reads` — the completeness clause of `Depths`
  and the one-slot clause of `Indexed` follow from `SeqValid` and the
  other clauses; `seq_index_links`, `walk_node`, `seq_index_loop4` — the
  linking loops, the threaded walk and the copying loop.
  `Oak/Stdlib/CrdtSeqMergeRefinement.lean` is the merge:
  `seq_merge_spec` — the merge stores the two-pointer union `seqUnion`
  and the pointwise maximum of the vectors when the union fits and has at
  most `SEQ_SLOT` nodes, and marks the index it is given;
  `seqUnion_refines`, `seqUnion_comm`, `seqUnion_assoc`,
  `seqUnion_idem` — the union by id is a join; `seq_merge_valid` — two
  valid states whose records of one id agree up to the deleted bit merge
  into a valid state, a tree when both are; `seq_merge_index` — followed
  by `seq_index` every invariant holds; `seq_merge_comm` — the two
  orders give the same live nodes, vector and document;
  `seq_merge_oversize`, `seq_merge_ok_slots` — a larger union is `Full`
  with nothing written; `marked_reads`, `marked_fits`, `seq_merge_marks`
  — no read and no mutator accepts the index a successful merge returns,
  until `seq_index` rebuilds it; `seq_merge_marks_instance` — the
  kernel-checked merge that changes no count and used to leave the old
  index wrong.
  `Oak/Stdlib/CrdtVarintRefinement.lean` is the LEB128 integers of the
  encoding over the extracted `enc_put`, `enc_get` and `enc_size`, at
  any offset: `enc_get_eq` (total, fuel-independent), `enc_put_spec`,
  `enc_get_encoded`, `enc_get_canonical` — a successful read consumed
  exactly the shortest encoding of its value — `enc_get_congr`,
  `enc_round_trip`, and the two counterexamples `enc_get_zero` and
  `enc_put_short`; `varint_decode_shift` carries the offset-zero
  theorems of `VarintLaws.lean` to the crdt extraction's copy of the
  decoder at an offset.
  `Oak/Stdlib/CrdtSyncRefinement.lean` is the log of the anti-entropy
  layer against a model of the log of `CausalSync.tla` (`Model`, with
  `start`, `record`, `trim`): `Refines` — the invariant of a log and its
  abstraction; `sync_open_refines`; `sync_delta_ok_spec`;
  `sync_room_spec` — making room is the least number of `trim` steps;
  `sync_record_shape`, `sync_record_noop`, `sync_record_overflow`,
  `sync_record_invalid`, `sync_record_ok` — `sync_record` is total on a
  log with the invariant, its refusals write nothing, and a logged delta
  is `record` followed by the least `trim` that fits the storage.
  `sync_collect_spec` — the records numbered below the least of `next`
  and the acknowledged counters leave, and no other.
  `Oak/Stdlib/CrdtSyncReceiveRefinement.lean`: `sync_ack_spec`,
  `sync_ack_advances`, `sync_ack_bounded`, `sync_ack_refusal_lowers`;
  the guard of `sync_receive_changes` in terms of the scanned header —
  `sync_receive_malformed`, `sync_receive_refuses`,
  `sync_receive_duplicate`, `sync_receive_refused_iff`;
  `sync_receive_seen` — `seen` only advances, within the message;
  `sync_receive_state_refines` — a full state keeps the log's invariant.
  `Oak/Stdlib/CrdtSyncRelogRefinement.lean`: `recAt`, `recEnd` — a
  record of a message as the model's, read with the extracted `enc_get`;
  `sync_relog_ok` — `sync_relog` is `record` followed by the least
  `trim` that fits; `scan_cases` — what `sync_scan` checked of a deltas
  message, which is what `sync_relog_ok` assumes; `sync_skip_some`,
  `sync_apply_next`; `sync_receive_refines`, `sync_receive_keeps` —
  every outcome of `sync_receive_changes` keeps the log's invariant.
  `Oak/Stdlib/CrdtSyncAckRefinement.lean`: `sync_ack_round_trip` —
  `sync_ack` on the bytes `sync_ack_encode` wrote returns what the
  written `seen` and `refused` mean (`ackOf`); `sync_ack_encode_full`.
  `Oak/Stdlib/CrdtSyncWireRefinement.lean`: the deltas message as a
  list of bytes (`encV`, `encEntry`, `encRec`, `msgOf`), `At` with its
  frame rule, and `sync_scan_msg` — `sync_scan` accepts bytes that are
  `msgOf lo hi records` with that header and those records, or answers
  `ActorOutOfRange` when a dot names an actor outside the receiver's
  range. `Oak/Stdlib/CrdtSyncSendRefinement.lean`: `slot_eq`,
  `sync_lower_spec`, `sync_record_end_spec`, `sync_record_size_spec`,
  `sync_record_put_spec`, `sync_send_deltas_spec`; `sync_send_scan` —
  for a counter inside a log with the invariant, `sync_send_changes` returns
  `Full` and the destination as given, or writes exactly `msgOf acked hi`
  of the logged records from `acked` on, as many as fit, which
  `sync_scan` at the receiver accepts with that header and those
  records; `sync_send_receive`; `sync_send_shape`, `sync_send_nothing`,
  `sync_send_eq_state`; `sync_send_actor_out_of_range` and
  `sync_send_full_counts_next` (kernel-checked instances: the sender
  does not check actors, and `Full` is decided with the length of
  `next`). `Oak/Stdlib/CrdtSyncApplyRefinement.lean`: `Fits`,
  `sync_fits_spec` — `sync_fits` returns, writes nothing, and a `true`
  answer means the record fits the state; `sync_apply_spec` — on a
  record in place that fits a valid state without a cloud, `sync_apply`
  leaves a state that is `Applied` (the specification of
  `dots_apply_delta`) and returns the position after the record;
  `sync_apply_join` — that state is the model's join with the record's
  delta. The last two inherit the `bv_decide` axioms of the dot-store
  lemmas they reuse. `Oak/Stdlib/CrdtSyncDeltasRefinement.lean`:
  `sync_fits_iff` — on sorted entries `sync_fits` answers `true`
  exactly when the record fits; `sync_skip_eq`, `receive_fwd1`,
  `receive_fwd2` — the skip and apply loops of `sync_receive_deltas`,
  forward; `Run`, `Run.stopped`, `Run.join` — the records applied in
  order until one does not fit, and the join they denote;
  `sync_receive_deltas_msg`, `sync_send_receive_deltas` — for a deltas
  message that is the encoding of records (what `sync_send_changes` wrote), at
  a valid state without a cloud and a log with the invariant,
  `sync_receive_changes` returns and the outcome is `Received`: `Full` with
  nothing changed when the first record from `seen` on does not fit,
  otherwise a receipt whose `seen` advanced by the records applied,
  whose state is a `Run` of the records from `seen` on and whose log
  has the invariant; `Received.join`; and five kernel-checked instances
  (`sync_receive_later_full`, `sync_receive_first_full`,
  `sync_receive_live_dead`, `sync_receive_two_keys`,
  `sync_receive_unchecked_state`). These inherit the same `bv_decide`
  axioms through `sync_apply_spec` and `Applied.refines`.
  `Oak/Stdlib/CrdtSyncCanonRefinement.lean`: `getV_canon`, `item_canon`,
  `scan_loop2_at`, `scan_loop1_at`; `sync_scan_canonical` — a deltas
  message `sync_scan` accepts is byte for byte `msgOf lo hi rs` for the
  records it reads as; `scan_records_at` — each of its records is in
  place; `sync_receive_deltas_accepted` — the outcome of `sync_receive_changes`
  is `Received` for every deltas message it accepts.
  `Oak/Stdlib/CrdtSyncEchoRefinement.lean` is what the public
  `sync_send` and `sync_receive` add around `sync_send_changes` and
  `sync_receive_changes` (echoes, section 15.12 of `106-crdt.md`):
  `sync_echo_same`, `sync_echo_extends`, `sync_echo_replaces`;
  `sync_send_in_echo` — inside the echo the message is `sync_echo_put`;
  `sync_send_below_echo` — below it, `sync_send_changes` on the log cut
  at the echo's start; `sync_send_plain`, `sync_send_no_echo`,
  `sync_send_past_echo` — everywhere else `sync_send` is
  `sync_send_changes`; `sync_receive_not_echo`,
  `sync_receive_changes_type` — on a deltas or state message
  `sync_receive` is `sync_receive_changes`; `sync_receive_echo` — an
  echo message changes neither the state nor the log;
  `sync_echo_get_ok`, `sync_echo_get_addressee`; and
  `seq_sync_send_in_echo`, `seq_sync_send_below_echo`,
  `seq_sync_send_plain`, `seq_sync_receive_not_echo` for sequences. Three
  standard axioms only.
  `Oak/Stdlib/CrdtCodecEncodeRefinement.lean` and
  `Oak/Stdlib/CrdtCodecDecodeRefinement.lean` are the dot-store codec
  against one byte model, `encDots`: `enc_word_eq`, `wordN_canon`,
  `enc_put_word_spec`; `dots_put_spec` — `dots_put` writes exactly the
  canonical bytes; `dots_size_spec`; `dots_encode_spec` — every outcome
  of `dots_encode`; `dots_seen_spec`; `dots_scan_spec` — the scan is
  total and what it accepts is the canonical encoding of a state
  `dots_valid` accepts; `dots_scan_encoded`, `dots_scan_reject` — it
  accepts every such encoding; `dots_fill_spec`; `dots_decode_spec` —
  every outcome of `dots_decode`; `dots_encode_decode` and
  `dots_decode_encode` — the two round trips through the extracted
  functions. These depend on the three standard axioms only.
  `Oak/Stdlib/CrdtCodecWordsRefinement.lean` and
  `Oak/Stdlib/CrdtCodecSetRefinement.lean` are the registers, the three
  counters and the G-Set the same way (`encReg`, `encLww`, `encWords`,
  `encGSet`): `vals_at`, `vals_canon`; `reg_encode_spec`,
  `lww_encode_spec`, `words_encode_spec`, `gset_encode_spec`;
  `reg_decode_spec`, `lww_decode_spec`, `words_scan_spec`,
  `gset_scan_spec` — total, and what is accepted is canonical;
  `reg_decode_encoded`, `lww_decode_encoded`, `words_scan_encoded`,
  `gset_scan_encoded`; `words_decode_spec`, `gset_decode_spec`;
  `reg_encode_decode`, `lww_encode_decode`, `words_encode_decode`,
  `gset_encode_decode`; and the counter wrappers
  (`gcounter_encode_eq`, …, `words_shaped_total`).
  `Oak/Stdlib/CrdtCodecLwwSetRefinement.lean` is the LWW-Element-Set the
  same way (`encLwwSet`): `lwwset_size_spec`, `lwwset_put_spec`,
  `lwwset_encode_spec`; `lwwset_scan_spec` — total, and what is accepted
  is canonical and `lwwset_valid`; `lwwset_scan_encoded`;
  `lwwset_fill_spec`, `lwwset_decode_spec`; `lwwset_encode_decode`.
  `Oak/Stdlib/CrdtCodecShapeRefinement.lean`: `bcounter_shape_spec` —
  `bcounter_shape` accepts exactly the lengths `n * n + n`;
  `shaped_bcounter`. The sequence codec is not refined.
  `Oak/Stdlib/CrdtSyncStateRefinement.lean` is the full-state message
  against the byte model `stateMsg` (`01 0B hi` then `encDots` with an
  empty cloud): `sync_send_state_spec`, `sync_send_state_outcomes` —
  every outcome of `sync_send_changes` for a counter below the log's base;
  `sync_scan_state_spec`, `sync_scan_state_of` — the scan is total on an
  input not typed as deltas, and a state it accepts is canonical
  (`StateMsg`); `sync_scan_state_encoded`; `sync_send_state_scan` — the
  receiver's scan accepts the bytes the sender wrote, with the state
  header for `log.next`, holding the sender's state. Three standard
  axioms only.
  `Oak/Stdlib/CrdtSyncJoinRefinement.lean` is the in-place join:
  `join_loop1`, `join_loop2`, `join_loop3_eq`, `join_loop4`,
  `join_loop5` — the five loops of `sync_join` on lists (`keepL`, `addL`,
  `bmerge`); `merge_eq_join` — the merge of the two runs is `dotsJoin`
  for sorted entries; `sync_join_spec`, `sync_join_live` — the state
  `sync_join` leaves is `dotsJoinState` of the two states, and `changed`
  is false exactly when that is the receiver's state;
  `sync_join_checked` — it is valid and denotes `DotStore.join` (this one
  inherits the `bv_decide` axioms of `CrdtMergeRefinement.lean`);
  `sync_join_count_spec` — the count of that join, nothing written.
  `Oak/Stdlib/CrdtSyncReceiveStateRefinement.lean` is the receive path
  of a state message: `StateOutcome` — every outcome, in the order the
  code decides; `sync_receive_state_spec`; `StateOutcome.checked` — the
  state after is valid and denotes `DotStore.join`;
  `sync_receive_state_accepted` — `sync_receive_changes` on any state message
  `sync_scan` accepts returns for a stated fuel with that outcome;
  `sync_send_receive_state` — the same for the bytes `sync_send_changes` wrote;
  and four kernel-checked instances (`sync_receive_state_joins`,
  `sync_receive_state_full`, `sync_receive_state_unsorted`,
  `sync_receive_state_sorted`).
  Not over the extraction: the error outcomes of `ormap_counter_inc`
  and its delta law,
  the bounded
  counter's invariant
  (`CrdtBoundedLaws.lean`, a hand model).

- `Oak/Stdlib/ProbabilisticFiltersLaws.lean`, `…CuckooLaws.lean`,
  `…CuckooRemoveLaws.lean`,
  `…QuotientLaws.lean`, `…QuotientInvariant.lean`,
  `…QuotientReframe.lean`, `…QuotientRemove.lean`,
  `…QuotientCanonical.lean`, `…XorLaws.lean`,
  `…FuseLaws.lean`, `…BatchLaws.lean`, `…SizingLaws.lean`: laws of the
  extracted `probabilistic/filters` package. No false negatives after a
  successful insert for the Bloom, blocked Bloom, counting Bloom and cuckoo
  filters (`bloom_add_contains`, `blocked_add_contains`,
  `counting_add_contains`, `cuckoo_add_then_contains`, the last through a
  kick-loop invariant), persistence under further inserts
  (`bloom_add_persist`, `blocked_add_persist`, `counting_add_persist`,
  `cuckoo_add_preserves_contains`), insert monotonicity, the union as the
  filter of the union (`bloom_union_add_comm`), the alternate-bucket
  involution, SWAR lane-match exactness, the exact rollback of a failed
  counting removal, the batch query as the map of the single-key query
  (`cuckoo_contains_batch_spec`), and for the xor filters that a build which
  returns `.Ok` contains every key (`xor8_build_sound`, by the build's own
  re-check; `fuse8_build_sound` likewise for binary fuse, with
  `fuse_index_bounds` placing a key's three cells in three consecutive
  segments) and that every failed call returns its storage unchanged. A
  cuckoo removal that returns answers `.Ok true` exactly when the key is
  found by `cuckoo_contains` (`cuckoo_remove_ok_iff`,
  `cuckoo_remove_stored`); that it returns is proved for an absent key
  and for an empty stash, not through the kick loop. The
  quotient filter has bounds, failure frames, the empty-slot path and
  kernel-decided traces in `…QuotientLaws.lean`; `…QuotientInvariant.lean`
  states its structural invariant and the abstraction to a multiset of
  fingerprints (`Layout`, `QfRep`), shows the empty table satisfies it,
  proves a lookup exact on every state that does
  (`quotient_contains_correct`), and proves that a successful insert
  preserves it and adds exactly the key's fingerprint
  (`quotient_add_correct`), which gives no false negatives and persistence
  for the quotient filter too (`quotient_add_then_contains`,
  `quotient_add_preserves_contains`). `…QuotientReframe.lean` shows the
  invariant does not depend on the empty slot it is read from
  (`layout_reframe_mult`, `qfRep_of_frame`) and that a storage represents
  at most one multiset (`qfRep_unique`). `…QuotientRemove.lean` proves
  that a delete on a state satisfying the invariant removes exactly one
  copy of a present fingerprint and preserves the invariant, and answers
  `.NotPresent` with the storage unchanged exactly when the fingerprint is
  absent (`quotient_remove_correct`, `quotient_remove_not_present_iff`),
  and that after any list of successful inserts and deletes from a reset
  filter a key is found exactly when its fingerprint was inserted more
  often than deleted (`qfRun_reset_contains`, over the hand-written driver
  `qfRun`). `…QuotientCanonical.lean` proves the layout canonical: two
  states satisfying the invariant with the same multiset agree on the
  slot cells and the two count cells (`qfRep_canonical`; with
  `qfRep_unique`, `qfRep_storage_iff`: those cells and the multiset
  determine each other; later cells are unconstrained, `qfRep_congr`).
  Over the extracted insert and delete this gives history independence
  (`qfRun_reset_history_independent`: two successful histories from a
  reset filter leave the same cells exactly when every fingerprint has
  the same net count in both; with storage of exactly `slots + 2` cells
  the arrays are equal, `qfRun_reset_history_independent_exact`), order
  independence (`qfRun_perm`,
  `qfAddAll_perm`), and that an insert followed by a delete of the same
  key, or the reverse, restores the cells
  (`quotient_add_remove_restores`, `quotient_remove_add_restores`).
  `…SizingLaws.lean` covers the sizing helpers for every `u32`
  input: each result equals its formula over the natural numbers, so no
  intermediate value wraps; a returned configuration is one the insert
  and build theorems accept (`bloom_sized_ok`, `blocked_sized_ok`,
  `counting_sized_ok`, `cuckoo_sized_ok`, `quotient_sized_ok`,
  `xor_sized_ok`, `fuse_sized_ok`); the quotient, cuckoo and xor helpers
  answer `.Ok` exactly up to a stated key count (`quotient_sized_ok_iff`,
  `cuckoo_sized_ok_iff`, `xor_sized_ok_iff`; `fuse_sized_large` gives
  `keys ≤ 3817515691` for `keys ≥ 2^31`); and a quotient filter of the
  sized configuration takes `keys` insertions without a `.Full`
  (`quotient_sized_no_full`). `log2_q16` is proved to return with an exact
  integer part (`log2_q16_spec`); the accuracy of its fraction is not
  proved.
  False-positive rates are not theorems. The bit-level facts are
  `bv_decide` facts and carry its native-checker axioms.
  `compiler/lean_stdlib_probabilistic_filters_test.go` is the scoped
  faithfulness check for this extraction.
  The concurrent forms (`bloom_add_shared` and its siblings) touch
  `Atomic[u64]` cells and are excluded from the extraction; their probe
  functions are extracted and `…ConcurrentLaws.lean` shows them equal to
  `bloom_add`'s probe, and a hand model of the loop body equal to
  `bloom_add`'s step. `…SharedSequential.lean` writes all four bodies out
  by hand in the extraction's style, calling the extracted helpers, with a
  span of atomic words read as a plain array and the fetch-or as a plain
  or: a sequential reading, not a concurrency proof, and not a theorem
  about an extraction. Over those hand models the shared forms equal the
  extracted plain functions on every outcome (`bloomAddSharedSeq_eq`,
  `bloomContainsSharedSeq_eq`, `blockedAddSharedSeq_eq`,
  `blockedContainsSharedSeq_eq`), so on one thread a shared insert sets
  every bit of its key and clears none (`bloomAddSharedSeq_sets_bits`,
  `blockedAddSharedSeq_sets_bits`), a shared query after it answers
  `.Ok(true)` (`bloomSharedSeq_no_false_negative`,
  `blockedSharedSeq_no_false_negative`), and a shared query answers
  `.Ok(true)` only if every probed bit is set
  (`bloomContainsSharedSeq_sound`, `blockedContainsSharedSeq_sound`).
  That the Oak bodies are the hand models is by reading and by the
  sequential test. Their behavior between threads is model-checked
  (`spec/tla/filters`), not proved.

All of these hold with `propext`, `Classical.choice`, and `Quot.sound` at
most; the kernel-decided facts use no axioms.

- `Oak/Stdlib/IntrusiveListLaws.lean` over `IntrusiveExtracted.lean`, with
  the abstract ring model `Oak/Stdlib/IntrusiveRing.lean`: for every hook
  array, index and fuel. `Ring links` is the whole-array invariant (`next`
  and `prev` are inverse bijections on the indices: a disjoint union of
  rings) and `ListAt links s xs` says the list with sentinel `s` denotes
  the sequence `xs`. `links_init_spec` establishes both; `ring_unlink`,
  `InsertedAfter.ring` and `ring_splice` preserve the invariant;
  `list_push_front_refines` (cons), `list_push_back_refines` (snoc),
  `list_insert_after_refines`, `list_insert_before_refines`,
  `unlink_refines` (removes exactly that element), `list_pop_front_cons`,
  `list_pop_back_snoc` and `list_splice_refines` (append at a split point)
  are the refinements; `unlink_frame`, `InsertedAfter.frame`,
  `unlink_hooks_frame` are the frames; `unlink_noop` is totality of the
  auto-unlink; the `list_try_*` theorems characterize safe mode (the error
  and an unchanged array, or `Ok` and the normal-mode result). The loops
  `list_reverse`, `list_sort`, `list_merge` are decided by `native_decide`
  on every permutation of up to five elements under every assignment of
  three keys (`Decided.list_sort_is_stable_sort` and its neighbors); all
  three are also proved universally (next items).
- `Oak/Stdlib/IntrusiveListLoops.lean`: the list loops, over the same
  abstraction. `list_size_spec`: on a ring structure, for the list with
  sentinel `s` denoting `xs` and fuel above its length, `list_size`
  returns the length of `xs` and leaves the hook array unchanged
  (`size_loop` walks the chain; `length_le_of_bounded` shows the step
  bound, the size of the hook array, is never reached).
  `list_validate_spec`: for every hook array of fewer than 2^32 hooks,
  every sentinel index and fuel at least the array size plus two,
  `list_validate` returns, leaves the hook array unchanged, and answers
  `true` exactly when some sequence `xs` satisfies `ValidAt links s xs`
  (the sentinel is in range, the `next` walk from it visits the in-range
  hooks `xs` without repetition and returns, and `prev` undoes every
  `next` step of the walk); `validate_sound`, `validate_complete` and
  `validate_total` are the loop, `nodup_of_prev` derives that the walk
  repeats no hook. `ValidAt` is the invariant of one list, weaker than
  `Ring`; `list_validate_ring`: on a ring structure every list is
  accepted. `list_reverse_spec`: for every hook array of fewer than 2^32
  hooks and every list satisfying `ValidAt links s xs`, with fuel above
  the length plus one, `list_reverse` returns the array in which the two
  links of every hook of the list (the sentinel included) are exchanged
  and every other hook is untouched (`Reversed`, from `reverse_loop`), and
  the list satisfies `ValidAt` for `xs.reverse` (`isList_reverse`: the
  `prev` links of a list spell its reverse). `list_reverse_refines` is
  the form on a ring structure: the result is a ring structure
  (`wf_reverse`), the list denotes `xs.reverse`, hooks outside it are
  untouched and every list with another sentinel denotes what it did;
  `list_reverse_twice`: two calls restore the hook array.
- `Oak/Stdlib/IntrusiveListRange.lean`: `list_splice_range` on a ring
  structure. `list_splice_range_other`: the run `first :: ys` ending at
  `last` is a segment of the list `src` and `pos` is the hook after a
  split point of a disjoint list `dst`; afterwards `src` denotes its
  sequence without the run and `dst` its sequence with the run inserted
  at the split point. `list_splice_range_same`: `pos` is a hook of the
  same list outside the run (the hook directly after the run included,
  which changes nothing); the list denotes its sequence with the run
  moved to before `pos`. Both give `Ring` of the result
  (`ring_splice_range`, from `wf_splice_range`: the links are the old ones
  composed with one 3-cycle). `list_splice_range_frame`: a list holding
  none of `first`, `last`, `pos` denotes what it did. The six stores are
  read as `cutArr` (the run bypassed) then `linkArr` (the run linked
  before `pos`), over `isList_remove_run` and `isList_insert_run`.
  `splice_range_pos_inside` (evaluated by the kernel): with `pos` inside
  the run the call returns, the list is left empty and the hooks of the
  run are in rings with no sentinel; the package does not check this.
- `Oak/Stdlib/IntrusiveListMerge.lean`: `list_merge` against the model
  `merge key as bs`, the stable two-way merge that takes the head of `bs`
  only when its key is strictly less than the key of the head of `as`
  (`key j` is `keys.getD j 0`). `list_merge_spec`: for every hook array,
  every keys array and two lists with no hook in common that each satisfy
  `ValidAt`, with fuel above the sum of the lengths, the call returns an
  array in which `dst` satisfies `ValidAt` for `merge key as bs`, `src` is
  the empty list and every hook outside the two lists is untouched.
  `list_merge_refines`: on a ring structure the result is a ring
  structure (`wf_local`) and every list with a sentinel outside the two
  lists denotes what it did. Sortedness is not a hypothesis: it is needed
  only for `merge_sorted` (the merge of two sorted sequences is sorted);
  `merge_perm`: the merge is a permutation of `as ++ bs`. The loop is
  `merge_loop` over the invariant `Inv` (a doubly linked prefix `DChain`
  ending at `tail`, the two remaining parts `Rem`, all hooks distinct);
  each iteration is `link2`, the two stores of one link. A key index out
  of range reads 0 in the extraction and traps in compiled code, so the
  documented bound on member indices stays a precondition of the compiled
  function. `merge_self_empties` (evaluated by the kernel): with
  `dst = src` the list is left empty and its elements are in no list; the
  package does not check that the lists differ.
- `Oak/Stdlib/IntrusiveListSort.lean`: `list_is_sorted_spec`: for every
  hook array of fewer than 2^32 hooks, every keys array and every list
  whose `next` walk from the sentinel visits the in-range hooks `xs` and
  returns (the `prev` links are not read), with fuel above the length
  plus one, `list_is_sorted` returns the hook array unchanged and answers
  `true` exactly when the keys are non-decreasing along `xs`
  (`sorted_loop`; the step bound of the loop is never reached). The model
  of `list_sort` is `msort key xs`: `feed` takes the elements one at a
  time onto a stack of pending runs, newest first, each as a run of its
  own on top of `reduce count rs` (skip one run per trailing one bit of
  the count of elements taken; if a bit is left, merge the run reached
  with the one below it, the older run first), and `collapse` merges what
  is pending, newest first. `msort_sorted`, `msort_perm` and
  `msort_stable` (for every key, the elements with that key are in input
  order, `byKey`) hold for every input; `msort_unique`: a sorted sequence
  that keeps the input order of the elements of every key is `msort`, so
  the model is the stable sort. `merge_runs_spec`: `list_merge_runs` on
  two non-empty NIL-terminated runs (`Run`) with no hook in common, with
  fuel above the sum of the lengths, returns the head of a run that
  spells `merge` of the two and changes no `prev` link and no hook
  outside the runs.
- `Oak/Stdlib/IntrusiveListSortLoops.lean`: `list_sort` against `msort`.
  `list_sort_spec`: for every hook array of fewer than 2^32 hooks, every
  keys array and every list satisfying `ValidAt links s xs`, with fuel at
  least twice the length plus two (the inner loops and `list_merge_runs`
  run on the fuel left by the first loop), the call returns an array in
  which the list satisfies `ValidAt` for `msort key xs` and every hook
  outside the list is untouched; `list_sort_sorted_stable` states the
  result as sorted, a permutation and stable. `list_sort_refines`: on a
  ring structure the result is a ring structure (`wf_local`) and every
  list with another sentinel denotes what it did. The pending runs are
  stacked through the `prev` links of their heads (`Stk`), so no bound on
  the length is needed beyond the size of the hook array; the number of
  pending runs is the number of binary digits of the count (`Depth`,
  `reduce_length`, `depth_push`), which keeps the walk over the trailing
  one bits inside the stack. `phase_spec` is one iteration before the
  push, by induction over the stack with the link to the current run
  (`pending` itself, or the `prev` of a hook) as a parameter;
  `sort_loop1`, `sort_loop3` and `sort_loop4` are the three loops.
  `list_sort_repairs`: with two or more elements the only `prev` link
  read is the sentinel's, and every `prev` link of the list is rebuilt.
  `sort_stale_prev_drops` (evaluated by the kernel): that link is needed
  and not checked; with the `next` links a ring through 1 and 2 and
  `prev[s] = 1` the call returns and the list holds 1 only.
  `sort_single_keeps_prev`: a list of fewer than two elements is returned
  as it is. A key index out of range reads 0 in the extraction and traps
  in compiled code, as for `list_merge`.
- `Oak/Stdlib/IntrusiveTreeLaws.lean`: a hand model (inductive tree with
  the red-black invariant) proving `rb_height_bound` (height at most
  `2 * log2 (n + 1)`) and that rotations preserve the in-order sequence;
  on the extraction, the safe-mode error frames (`rb_try_*`) universally
  and, decided by `native_decide`, every insertion order of up to five
  elements followed by every removal order keeps `rb_validate` true and
  the in-order walk equal to the sorted-multiset model after each
  operation, with `tree_select` and `tree_rank` equal to positions in that
  walk. The order-statistic augmentation has a hand model (`CTree`):
  rotations and leaf insertion preserve the count invariant, select by
  counts is select on the in-order weights, and select and rank are
  inverse on a weight sequence.
- `Oak/Stdlib/IntrusiveTreeRefinement.lean`: universal statements about
  the extracted tree, by induction. `Tree ns h t` abstracts a hook array
  and header to a binary tree `t` of hook indices (the shape reachable
  from the header's root link through the left and right links; every
  index in range and distinct from the header, parent links consistent,
  no hook twice, array size below `2 ^ 32`); `Sorted` is the search order
  of the in-order keys and `Counted` the count invariant without overflow
  (every stored count is the total weight of its subtree). Descents are
  proved by induction on `t`, walks to the root by induction on a context
  (a tree with a hole, `plug`), with fuel above the height of `t`.
  Proved: `tree_first_spec`, `tree_last_spec`, `tree_next_spec`,
  `tree_prev_spec` (the first, last, next and previous hook in order);
  `tree_find_spec`, `tree_lower_bound_spec`, `tree_upper_bound_spec` (on
  a `Sorted` tree); `tree_select_spec` and `tree_rank_spec` (positions in
  the in-order weight sequence, through the hand model's `selectList` and
  `rankList`, for arbitrary weights); `tree_rotate_left_spec` and
  `tree_rotate_right_spec` (well-formedness, in-order sequence and count
  invariant kept, every changed field named); the link steps
  `tree_attach_after_spec`, `tree_attach_before_spec` and their `_nil`
  forms, `tree_link_equal_spec`, and `tree_set_weight_spec` (one element
  added at the stated position, or one weight changed, with the count
  invariant kept); and, for the whole insert, `rb_insert_fixup_spec`,
  `rb_link_after_spec`, `rb_link_before_spec`, `rb_insert_equal_spec`:
  well-formedness, search order and the count invariant are kept, exactly
  one element is added, the header and the root end black.
- `Oak/Stdlib/IntrusiveTreeColoring.lean`: the red-black coloring of the
  extracted insert, for every hook array. `RedBlack ns h t` reads colors
  from `meta_`: a black header and a black root, every hook black or red
  with two black children, and equal black heights of the two subtrees of
  every hook. The loop of `rb_insert_fixup` is proved by induction with
  the invariant that the hook `x` is red over a colored subtree and its
  context is colored for a black-rooted hole (`fixup_loop_colored`); the
  result tree of each case is the explicit shape of `rotL_tree` and
  `rotR_tree`. Proved: `rb_insert_fixup_colored`,
  `fixup_after_insert_colored`, and `rb_link_after_balanced`,
  `rb_link_before_balanced` (and `_nil` forms), `rb_insert_equal_balanced`
  (a `RedBlack` tree in, a `RedBlack` tree out, with everything the
  `_spec` forms state); `tree_init_spec`; `RedBlack.height_le` (height at
  most `2 * log2 (n + 1)`, by `rb_height_bound` of the hand model through
  `toModel`); and the query, link and weight theorems restated with fuel
  above `2 * log2 (n + 1)` (`tree_*_balanced`).
- `Oak/Stdlib/IntrusiveTreeUnique.lean`: the unique and the hinted
  insert, for every hook array spelling a search tree.
  `tree_link_unique_spec` and `rb_insert_unique_spec`: either no element
  has the key and the hook is linked between the smaller and the greater
  keys and returned (a search tree; `Fixed` and `RedBlack` after the
  fix-up), or an element with the key is returned and the hook array is
  unchanged (`tree_count_path` undoes the counts the descent raised).
  `tree_link_after_spec` and `rb_insert_after_spec` (and `_nil` forms):
  the hint is used exactly when the key fits directly after the finger,
  and in either case the hook ends after every element whose key is not
  greater and before every element whose key is greater, in a search tree
  with the red-black coloring.
- `Oak/Stdlib/IntrusiveTreeValidate.lean`: the validators decide the
  invariants, for every hook array of fewer than `2 ^ 32` hooks. The
  three-state walk of `tree_validate` is restated as a step function
  (`vstep`, `run`, `loop_eq`). `tree_validate_sound`: a true result gives
  a tree `t` that is `Valid` (`Tree`, `Sorted`, `FirstCached`, the
  header's key equal to the number of elements, a zero header balance
  word and count, and `CountedWrap`, the count equation at every hook in
  `u32` arithmetic); the proof is by strong induction on the fuel and
  does not use the step limit, because a run that meets a hook whose
  right link repeats its left link never accepts. `tree_validate_complete`:
  on a valid tree the walk takes three steps per hook and returns true.
  `tree_validate_decides` and `rb_validate_decides`: with fuel
  `3 * size + 5` the validators return, leave the array unchanged, and
  return true exactly when some tree is `Valid` (and `RedBlack`, for
  `rb_validate`). `counted_iff_wrap` and `Valid.counted_iff` state the
  gap to `Counted` exactly: on a valid tree it holds if and only if the
  total weight is below `2 ^ 32`; `gap_accepted` (kernel `decide`, no
  `native_decide`) and `gap_not_counted` exhibit two hooks of weight
  `2 ^ 31` that pass `rb_validate` while no tree of the array is
  `Counted`.
- `Oak/Stdlib/IntrusiveTreeErase.lean`: `tree_unlink` removes exactly
  one element, for every hook array. `unlink_eq` splits the extracted
  function into three verbatim parts (`firstCode`, `midCode`,
  `tailCode`). `first_spec` (the cached leftmost element) and `tail_spec`
  (the header's key, the counts on the path from the removed position to
  the root by `count_path_loop`, the unlinked state of the removed hook;
  well-formedness and the count invariant of the result) hold for every
  element and do not depend on how the middle relinked the position.
  The middle has two cases: a missing child (`midA_spec`: the other
  subtree takes the place) and two children (`midB_spec`: the leftmost
  hook `y` of the right subtree, found by `desc_loop` and described by
  `min_split`, is detached — `detach_spec`, with `pathL_retop` for the
  path whose hole and top are relinked and `drop_loop` for
  `tree_unlink.loop2`, which stops at `y` — and put in the place by the
  six stores of `six_spec`). `tree_unlink_spec` joins them: the result is
  `Removed` (the in-order sequence without the element; keys, weights and
  hooks outside the tree kept; the element unlinked; search order, count
  invariant and cached leftmost element kept), and the returned `child`,
  `parent` and `meta` are the root index of the subtree now at the removed
  position, the hook above it, and the old color of the one hook whose
  color may have changed.
- `Oak/Stdlib/IntrusiveTreeEraseFixup.lean`: `rb_erase_fixup` and
  `rb_erase` restore the coloring, for every hook array. The start state
  of the fix-up is a position one
  black hook short: the hole of a context `C` colored for a black-rooted
  hole of black height `n + 1`, holding a colored subtree `S` of black
  height `n`, under a black header and (unless `S` is the whole tree) a
  black root. `loop_succ` splits an iteration into verbatim parts
  (`normL`/`normR` for a red sibling, `caseL`/`caseR` for a black one).
  `Short` is the loop invariant; `move_spec` (both nephews black),
  `nearL`/`nearR` (far nephew black), `farL`/`farR` (far nephew red) and
  `normL_red`/`normR_red` (red sibling, a normalizing step) are the cases,
  each with the explicit result shape of `rotL_tree`/`rotR_tree`;
  `loop_spec` is the induction. `rb_erase_fixup_spec`: with fuel above
  the depth of the position plus one the fix-up returns a well-formed
  tree with the same in-order sequence that is `RedBlack`, and `Trans`
  holds: the array size, every key and weight, the header's cached
  leftmost element and count, the count invariant and every hook outside
  the tree other than the header are kept. `tree_unlink_ready`:
  `tree_unlink` of an element of a `RedBlack` tree leaves that start
  state when it reports a black position and a `RedBlack` tree when it
  reports a red one (`ready_one` for a missing child, `ready_two` with
  `ctx_rename` for two children, from the shapes the two case theorems of
  `IntrusiveTreeErase.lean` state). `rb_erase_spec`: on a well-formed
  `RedBlack` tree with an exact cached leftmost element and a zero header
  count, `rb_erase` of an element returns, with fuel above the height, a
  result that is `Removed` and `RedBlack`; `rb_erase_balanced` adds the
  search order and the count invariant to hypothesis and conclusion and
  takes fuel above `2 * log2 (n + 1)`. Not proved here: `rb_try_erase`
  (see `good_try_erase` below), and that the count equations modulo
  `2 ^ 32` are kept when the total weight does not fit in 32 bits.
- `Oak/Stdlib/IntrusiveTreeHistory.lean`: the closing corollary. `Good`
  is `Valid` (everything `tree_validate` checks), `RedBlack` and the
  count invariant without overflow. `good_init`, `good_insert_equal`,
  `good_insert_unique` and `good_erase`: `tree_init` gives a `Good` empty
  tree, and each of `rb_insert_equal`, `rb_insert_unique` and `rb_erase`,
  on a `Good` tree and an admissible argument, returns with fuel at least
  66 and gives a `Good` tree (an insert takes a hook in range that is not
  the header and not an element, whose weight keeps the total below
  `2 ^ 32`; an erase takes an element; `fuel_ok`: 66 exceeds
  `2 * log2 (n + 1) + 1` for every tree of a hook array). The cached size
  in the header's key follows from `Fixed.hkey` and `Removed.hkey`.
  `Reach h ns` is the set of hook arrays reached from `tree_init` by such
  steps; `reach_valid`: a reached array spells a tree that is `Valid` and
  `RedBlack`, of height at most `2 * log2 (n + 1)`; `reach_validates`:
  `rb_validate` returns true on it and leaves it unchanged. The
  positional inserts are steps too: `good_insert_after` (a finger that is
  `NIL` or an element), `good_link_after` and `good_link_before` (a
  position that is `NIL` or an element, and a hook whose key agrees with
  the position, `KeyFits`: not less than the key of the element directly
  before, not greater than the key of the element directly after). The
  key condition is needed and the package does not check it:
  `link_after_unfit_rejected` and `link_before_unfit_rejected` evaluate
  in the kernel a positional link of a hook with key 3 after an element
  with key 5, and `rb_validate` returns false on the result.
  `tree_set_weight` is a step in two forms: `good_set_weight` (an element
  and a weight that keeps the total below `2 ^ 32`) and
  `good_set_weight_unlinked` (a hook in range that is not the header and
  whose parent link is itself, any weight: only that hook's weight and
  count change; `elem_parent_ne` shows such a hook is not an element).
  `set_weight_header_rejected`: on the header after `tree_init` it sets
  the header's count and `rb_validate` returns false. The safe-mode
  forms are steps for every hook index (the inserts given only that the
  total weight stays below `2 ^ 32` when the hook is inserted, the erase
  with no condition):
  `rb_try_insert_equal_ok`, `rb_try_insert_unique_ok` and
  `rb_try_erase_ok` (on an argument that passes the check, and for the
  erase the membership walk, the safe-mode form is the normal-mode
  form), `rb_try_erase_refused` (when the walk returns false the erase
  is `Err NotLinked` and the array is unchanged), `good_try_insert_equal`,
  `good_try_insert_unique` and `good_try_erase` (on a `Good` tree: an
  error and the unchanged array, or the normal-mode operation and a
  `Good` result; the erase returns `Ok` exactly for an element).
  `try_erase_foreign_refused`: `rb_try_erase` of an element of a tree
  under another header of the same hook array returns `Err NotLinked`
  and changes nothing (kernel evaluation).
  `good_build_sorted`: `rb_build_sorted` on an empty `Good` tree and a
  run of distinct hooks in range, none the header, with non-decreasing
  keys and total weight below `2 ^ 32`, gives a `Good` tree whose
  in-order sequence is the run; it is a step of `Reach` (fuel `n + 34`).
  `build_overflow_accepted`, `build_header_rejected` and
  `build_duplicate_stuck` evaluate in the kernel what happens without
  the weight bound, with the header in the run, and with a repeated hook.
  `good_clear_unlink`: `tree_clear_unlink` on a well-formed tree gives
  the empty `Good` tree; `tree_clear` and `tree_clear_unlink` (fuel at
  least twice the size of the hook array) are steps of `Reach`.
  Not steps of `Reach`: `tree_set_weight` on a hook linked under
  another header, and any step that takes the total weight to `2 ^ 32`
  or more.
- `Oak/Stdlib/IntrusiveTreeOwns.lean`: `rb_owns`, the membership walk of
  `rb_try_erase` (parent links from the hook, each checked against the
  parent's child links, at most 64 steps). On a well-formed `RedBlack`
  tree, for every hook index other than the header and fuel at least 66:
  `rb_owns_mem` (true on an element; the height bound
  `2 * log2 (n + 1) ≤ 64` shows the step limit cuts no element off) and
  `rb_owns_not_mem` (false on any other hook, whatever its links).
  `rb_owns_total`: it returns for any hook array.
- `Oak/Stdlib/IntrusiveTreeBuild.lean`: the bulk build. `build order lo m`
  is the median-split tree of the run `order[lo .. lo + m)` and
  `inorder_build` its in-order sequence, the run. `painted_colored`: with
  `2 ^ k ≤ m + 1 ≤ 2 ^ (k + 1)`, painting the hooks deeper than `k`
  levels red gives a red-black subtree of black height `k`.
  `tree_bits_spec`: `tree_bits m` is the bit length of `m`. The loop is
  cut into `step_two`, `step_left`, `step_leaf` (one iteration at a hook
  with two children, a left child, no child) and `up` (the step after a
  finished subtree: its count joins its parent's, then the climb;
  `up_stop`, `up_step`, `up_top`). `walk`, by strong induction on the
  length of the run: started at a pending hook (run bounds in its child
  fields, depth in its balance word) the loop builds the subtree of the
  run in one iteration per hook and continues with `up`.
  `rb_build_sorted_spec`: for every hook array and nonempty run of
  distinct hooks in range, none the header, with total weight below
  `2 ^ 32`, and fuel `n + 34`, the result spells `build order 0 n` with
  exact cached first element, size and counts and the red-black
  coloring; keys and weights are kept and hooks outside the run other
  than the header are untouched. The hooks of the run need not be
  unlinked. Evaluation: raw stores are folded into `upd` by `set_parent`,
  `set_left`, `set_right`, `set_meta`, `set_cw` inside the same `simp
  only` that rewrites the conditions; without the fold the twelve stores
  of one iteration make a term on which `rfl` does not terminate.
- `Oak/Stdlib/IntrusiveTreeBulk.lean`: `tree_clear_unlink`. `clear_eq`
  is one iteration of the loop as a four-way case; `detach` the two
  stores that remove a leaf. `clear_loop`, by induction on the fuel: the
  walk is at the root of a subtree `S` in a context `c` (`Shape`,
  `Path`), descends while `S` has a child and detaches the leaf
  otherwise, moving to the parent with the smaller tree `plug c' S'`;
  `2 * n < fuel + |c|` is kept by every iteration. `clear_finish` is the
  bookkeeping of one detached leaf. `tree_clear_unlink_spec`: the count
  returned, the header `tree_init` writes, every former element with its
  parent link at itself and its child links at the header and its other
  fields kept, every other hook untouched. `tree_find_batch`: `fstep` is
  one step of the descent for a key and `Done` its stopping condition;
  `find_char` shows `tree_find` returns where the iterated `fstep` stops
  (`tree_find_unique`: for any fuel that suffices). The five loops of the
  batch are `init_loop` (the lanes are set to the root), `pass_loop` (one
  `fstep` in every lane, the number of lanes that moved), `passes_loop`
  (passes until none moves: every lane is where its descent stops),
  `out_loop` (the results are written) and `batch_loop` (the groups of
  eight). `tree_find_batch_spec`: for every hook array, if `tree_find`
  returns for each key with fuel `d`, the batch with fuel
  `keys.size + d + 13` writes those results to `out[0 .. keys.size)` and
  changes nothing else, given `keys.size ≤ out.size`;
  `tree_find_batch_tree` is the instance on a sorted tree.
- `Oak/Stdlib/IntrusiveHeapHashLaws.lean`: the safe-mode error frames of
  the hash set and the heap universally; heap push, erase by handle,
  decrease-key, pop order and `heap_build` decided on every push order of
  up to five elements.
- `Oak/Stdlib/IntrusiveHeap.lean`: the addressable heap. The reads are
  `K`, `Nd` (key and element of a slot) and `Pn` (the hook of an element,
  as a number); the invariants are stated over these three functions, so
  a store is a pointwise update (`upd`, `K_set`, `Nd_set`, `Pn_set`).
  `Heap slots pos`: the size in the header slot is below the array length,
  the slots `1..size` and the nonzero hooks are inverse to each other
  (`Links`), and no slot has a key smaller than its parent's (`Ord`). The
  abstract value is `val slots pos i`, the key of element `i` or `none`.
  A sift is proved with a hole (`Hole`: `Linked`, the links with one slot
  empty and one element in transit, and `HoleOrd`, the order around the
  hole): `up_loop`/`sift_up_spec` when the children of the hole are not
  below the key, `down_loop`/`sift_down_spec` when its parent is not above
  it, with fuel `h < 2 ^ fuel` and `n < h * 2 ^ fuel` for a hole at `h`.
  `heap_push_spec`, `heap_pop_spec`, `heap_erase_spec`,
  `heap_update_spec` and `heap_decrease_key_spec` return with fuel 32,
  keep `Heap` and change `val` at one element; `heap_pop_spec` also
  states that no key of the heap is below the key of the returned
  element.
- `Oak/Stdlib/IntrusiveHeapValidate.lean`: `heap_validate_decides` (sizes
  that fit `u32`, fuel above their sum: true exactly when `Heap` holds;
  the validator counts nonzero hooks, and `links_iff_count` shows that the
  count equals the size exactly when every nonzero hook names its slot),
  and the multiset form of the operations over `entries` with `List.Perm`
  (`heap_push_perm`, `heap_pop_perm`, `heap_erase_perm`,
  `heap_update_perm`, `heap_decrease_key_perm`).
- `Oak/Stdlib/IntrusiveHeapBuild.lean`: `heap_build_spec` and
  `heap_build_perm` (an empty heap, distinct items in range, fuel at least
  their number plus 34). `sift_down_spec` is used with heap order assumed
  only for parents after the current slot. Keys are read as 0 past the
  end of `keys`.
- `Oak/Stdlib/IntrusiveHeapSafe.lean`: `heap_try_push_heap`,
  `heap_try_pop_heap`, `heap_try_erase_heap`, `heap_try_update_heap` (on a
  `Heap`, every argument: an error and unchanged arrays, or `Ok` and the
  normal-mode effect), and kernel-evaluated witnesses that the unchecked
  preconditions are needed: a larger key in `heap_decrease_key` and a
  present element in `heap_push` give arrays `heap_validate` rejects;
  `heap_erase` and `heap_update` of an element that is not in the heap do
  not return.
- `Oak/Stdlib/IntrusiveHashSet.lean`: the chained hash set over one
  bucket array. The reads are `Hs`, `Nx`, `Pv` (hash and links of a hook)
  and `Bk` (the head of a bucket); `Chain Nx Pv m p x xs` says the chain
  from `x` with predecessor link `p` spells `xs` and ends in `NIL`.
  `Table buckets nodes ch` gives every bucket its chain `ch b` and puts
  every hook in the bucket of its stored hash (`ix`). `hash_insert_eq`
  and `hash_erase_eq` state the stores as updates of the read functions;
  `insert_chain` and `erase_seg` are the chain arguments on those
  functions. `hash_find_spec`, `hash_insert_spec`,
  `hash_insert_unique_spec`, `hash_erase_spec`, `hash_buckets_init_spec`
  and `hash_node_init_spec` are the statements on the extraction;
  `member_insert` and `member_erase` read them as set operations.
- `Oak/Stdlib/IntrusiveHashWalk.lean`: the walks over a `Table`.
  `flat ch n` concatenates the chains of buckets `0 .. n - 1`; on a
  `Table` it has no repetition, lists exactly the members and is no
  longer than the hook array (`Table.flat_nodup`, `Table.member_flat`,
  `Table.flat_le`). `hash_count_spec` returns its length.
  `hash_find_first` and `hash_find_next_spec` return `firstWith`, the
  first hook of a list that stores the hash (`NIL` when none does), of
  the bucket's chain and of the part of the chain after the hook.
  `hash_validate_decides`: for arrays of any contents whose sizes fit
  `u32`, with fuel above `buckets.size + nodes.size + 3`, the validator
  returns and is true exactly when some `ch` makes the arrays a `Table`.
  `validate_loop2` is the inner loop from any state (it keeps `ok`
  exactly when the links spell a chain of the bucket within the
  remaining step budget), `Chain.unique` identifies that chain with the
  one of a given `Table`, and `Table.flat_le` shows the budget is never
  exceeded on a `Table`. `hash_try_insert_table`,
  `hash_try_insert_unique_table` and `hash_try_erase_table` are the
  safe-mode forms on a `Table` for every hook index.
  `hash_holds_spec`: the membership walk of `hash_try_erase` (the chain
  of the hook's bucket from its head) returns true exactly for a hook in
  a chain, so `hash_try_erase_table` gives `Err NotLinked` and unchanged
  arrays for every hook in no chain, whatever its links (fuel above
  `nodes.size`). `try_erase_stale_refused` is the kernel-evaluated
  instance: a hook in no chain whose `prev` link names a member.
- `Oak/Stdlib/IntrusiveHashRehash.lean`: the incremental rehash.
  `Split old new nodes cursor co cn` is the invariant of a set in the
  middle of one: a `Table` on each bucket array over the same hooks, the
  buckets of `old` below the cursor empty, and every hook of `new` with
  an old bucket index below the cursor; `SMember co cn` is the set.
  `hash_insert_frame` and `hash_erase_frame` add to the single-array
  statements the links they leave unchanged, and `Table.frame` carries
  the other table across (`Split.insert_old`, `Split.insert_new`).
  `hash_split_find_spec`, `hash_split_insert_spec`,
  `hash_split_insert_unique_spec` and `hash_split_erase_spec` are the set
  operations on `SMember`. `rehash_loop2` is the inner loop of a step
  over `NChain`, the hooks still to move as a chain of `next` links only
  (their `prev` links are stale once the first has moved);
  `rehash_loop1` is the outer loop; `hash_rehash_step_spec` keeps `Split`
  and the members with fuel above `old.size + nodes.size` and returns the
  cursor `min old.size (cursor + budget)`; `hash_rehash_all_spec` ends in
  a `Table` on `new` with the members of `old`.
  `try_erase_wrong_array_refused` (kernel evaluation): during a rehash,
  `hash_try_erase` given `old` for a hook that has moved to `new` is
  `Err NotLinked` and changes nothing. `rehash_into_empty_loses` is a
  kernel-evaluated witness of a condition that is not checked.
- `Oak/Stdlib/IntrusiveForward.lean`: the singly linked list and the FIFO
  queue against a sequence. `Fn next i` reads a link; `Seg nx m t x xs`
  says that following `nx` from `x` spells `xs` and then reaches `t`;
  `seg_insert` and `seg_erase` are insertion after and removal after a
  hook on the link function. `FList next s xs` is the circular list with
  sentinel `s` (`Seg` from `s` over `s :: xs` back to `s`, no
  repetition), so the sentinel is a position like any element:
  `forward_insert_after_spec` and `forward_erase_after_spec` take the
  position as a split `s :: xs = pre ++ pos :: post`, and
  `forward_push_front_spec` and `forward_pop_front_spec` are the case
  `pre = []`. `QList q next xs` is the queue (`Seg` from the cached head
  to `NIL`, no repetition, the cached tail the last hook):
  `queue_push_back_spec`, `queue_push_front_spec`,
  `queue_pop_front_spec`, `queue_front_spec`, `queue_init_spec`.
  `insert_after_member_drops`, `erase_after_foreign_pos` and
  `push_back_member_drops` are kernel-evaluated witnesses that the
  preconditions are needed.
- `Oak/Stdlib/IntrusiveForwardWalk.lean`: the walks over `FList` and
  `QList`. `forward_size_spec` and `queue_size_spec`: the result is the
  length of the sequence and nothing changes; the step bound is never
  reached (`FList.length_lt`). `forward_previous_spec`: for a hook other
  than the sentinel, the hook directly before it in `s :: xs`, or `NIL`
  when it is not an element. `forward_erase_spec`: an element leaves the
  sequence and is reset to unlinked, with result `true` (from
  `forward_previous_spec`, `forward_erase_after_spec` and `split_unique`);
  `forward_erase_absent`: the sentinel or a hook that is not an element
  gives `false` and no change. `forward_reverse`, `forward_splice_after`,
  `forward_validate`, `queue_append`, `queue_validate` and the safe-mode
  forms are not covered.
- `Oak/Stdlib/IntrusiveCounted.lean`: the counted header over the ring
  model of `IntrusiveListLaws.lean`. `CList list links xs` adds to `Ring`
  and `ListAt` that the count is the length; `counted_push_front_spec`,
  `counted_push_back_spec`, `counted_pop_front_spec`,
  `counted_pop_back_spec` and `counted_size_spec` follow from the list
  statements, as do `counted_init_spec`, `counted_insert_before_spec`,
  `counted_insert_after_spec` (insertion at a split point),
  `counted_erase_spec` (an element) and `counted_splice_spec` (two
  counted lists of one array that share no hook: the second is appended
  to the first and emptied; the sum of the counts does not wrap).
- `Oak/Stdlib/IntrusiveWheelPlace.lean`, `IntrusiveWheelSlots.lean`,
  `IntrusiveWheelModel.lean`, `IntrusiveWheel.lean`,
  `IntrusiveWheelTick.lean`: the hierarchical timer wheel, for every `u64`
  tick and deadline. Slots are numbered `0 .. 255` (slot `64 * l + j` is
  slot `j` of level `l`); `gap n k` is the number of ticks from tick `n`
  until slot `k` is next expired (level 0) or cascaded (upper levels), and
  `Placed n d k` says a timer with deadline `d` may sit in slot `k` at
  tick `n`: on level 0 the slot is the one the next tick expires and
  `d <= n`, or it is expired exactly at tick `d`; on an upper level the
  slot is next cascaded at or before tick `d`. `wheel_slot_spec` gives the
  slot `wheel_slot` returns (`slotIdx`); `placed_slot`, `slot_quiet`,
  `placed_step`, `placed_due` and `placed_fire` are the arithmetic of one
  tick, proved over the naturals by `omega` (no `bv_decide`). `Lists links
  sen m S` is a family of `m` lists in one `Ring` with distinct in-range
  sentinels none of which is an element; `Lists.remove`,
  `Lists.push_back` and `Lists.splice` are `list_unlink`,
  `list_insert_before` and `list_splice` with the frame over the whole
  family. `Inv w links deadlines S`: the 257 hooks from `base` are the
  sentinels of such a family, the scratch list is empty, and every timer
  is `Placed` by `deadlines`. `wheel_init_spec`, `wheel_add_spec` (with
  `armed_add`), `wheel_cancel_armed`, `wheel_cancel_unarmed` and
  `wheel_cascade_spec` keep it and state the change of the slot
  sequences. `wheel_tick_spec`: one tick appends to the caller's list
  exactly the armed timers with deadline at or before the current tick,
  in the order of `phase_order` (the level-0 slot, then the due timers of
  the cascaded level-1, level-2 and level-3 slots), keeps exactly the
  others armed, and advances the tick by one, with no hypothesis on the
  tick: at `2^64 - 1` every armed timer is due. `wheel_run_spec`: over
  `m` ticks from `n0` (not wrapping), tick `i` expires exactly the timers
  armed at the start with deadline `n0 + i` (at or before `n0` for
  `i = 0`), and the expired list has no repetition, so each timer fires
  once, at its deadline tick. `casc_self_nil`: no timer is placed back
  into the slot being cascaded. `add_without_deadline_entry_fires_early`
  and `cancel_sentinel_strands_timers` are kernel-evaluated witnesses of
  two conditions that are not checked. `wheel_now` and timers added or
  cancelled between the ticks of a run are covered by composing the
  single-call theorems, not by a theorem over traces.

## 7. Next

- The SHA-256 and CRC-32C
  extractions against reference definitions (the streaming laws hold; the
  compression and the table remain opaque to the proofs).
- `Oak.Utf8Exec.valid bytes = true ↔ Oak.Utf8Validity.Valid bytes.toList`,
  tying the executable procedure the extraction uses to the relation the
  source gate is proved against; then the `strings` laws on the
  extraction (`utf8_decode` inverts `utf8_encode`, `utf8_count` counts the
  scalars `utf8_decode` yields) and the `url`/`path` laws (`url_parse`
  ranges partition the input; `path_clean` is idempotent).
- The subset: mutual recursion; instantiations whose arguments are arrays
  or views; the `checked` float rows; `json` and the other `string`-holding
  libraries as committed extractions with faithfulness coverage, now that
  the type is in — `json` first needs the portable vectors in the subset
  (`json_string_run` scans with `simd.U8x16`), the one construct its
  extraction stops on today.
The constructs
the verification programs need next (matches over records, the `checked`
rows), each added with its own fail-closed test. Integer-constant matches and the integer
conversion rows were added for the ml subset (op dispatch on constants,
`u64` index arithmetic narrowed to `u32`); the `checked` rows landed with
the standard-library round; `f32`/`f64` landed with the float round
(section 3), the storage formats and the inexact intrinsics still fail
closed.
