# Note: feedback from the ml tensor-compiler pilot, and its disposition

**Status: record of decisions.** 2026-09-09. Baseline: `specification` at
`d047334`. Source: the ml project's `docs/notes/oak-asks.md`,
`docs/notes/oak-findings.md`, and `docs/notes/oak-capability-survey.md`
(SCKelemen/ml), written against Oak `ed496d9` after training a 784-128-10
MLP to 97.5 percent on MNIST through a runtime whose kernels Oak emits.

The ml project used Oak as a tensor *compiler* — flat IR in static arenas,
index algebra, byte emission, property and simulation testing — and kept
floats, files, and buffers on the C side of the boundary because Oak has
none of them. Its asks are ordered by leverage. This note records what each
ask became: a change in this branch, a normative section awaiting
implementation, or a recorded direction.

## Tier 0 — fixes

| # | Ask | Disposition |
| --- | --- | --- |
| 0.1 | Commit the identifier-mangling fix (F11) | Already on `specification` since `2750864` (compiler temporaries in the reserved namespace). ml should advance its pin. |
| 0.2 | Source locations on discipline diagnostics (F8) | **Done.** `OAK-D0103` names the enclosing function, its primary label says which part of the canonical shape is missing, and the renderer prints `file:line:col` — or `line:col` when no file is known — instead of dropping the position. The spliced prelude is now stamped `stdlib.oak`, so prelude loops report `stdlib.oak:348:7: loop in bytes_move_within ...`. `85-discipline.md` §3. |
| 0.3 | Accept `T(literal)` as a loop step (F6) | **Done.** An integer-type constructor over one literal is an integer constant in the step and in the bound. `85-discipline.md` §3; `discipline/loops.go`. |
| 0.4 | `--profile` on the CLI | **Done.** `oak build`, `oak run`, `oak test` accept `--profile default\|strict`; anything else is a usage error. `85-discipline.md` §1. |
| 0.5 | Maybe-uninitialized `combined` in `bitset_combine` (F4) | **Done, in the backend rather than the library.** A guarded ADT/literal match with no fallback arm now ends in `else { __builtin_trap(); }`: exhaustiveness is proven upstream, the branch is unreachable, and the C data flow is total, so `-Wall` is clean for every match-valued binding, not just this one. Golden `generic_adt` regenerated (one added line). |
| 0.6 | `text_literal` escape semantics (F1) | **Decided: escapes are processed, by the scanner, once.** `\n \t \r \0 \\ \" \xHH`; anything else is a parse error. No `.oak` source in the repository contained a backslash inside a literal, so nothing changed meaning. `10-syntax.md` §2a, `70-strings.md` §12. |

## Tier 1 — modularity

| # | Ask | Disposition |
| --- | --- | --- |
| 1.1 | Scope the no-shadowing rule per package (F5) | **Done, by scoping the check rather than by mangling the root.** The typechecker records the declaring package of every package-level declaration and checks a local, parameter, or receiver against the *declaring package's* scope: a root `pub rank` no longer forbids `rank` as a local in `view` or in the prelude. Root-package code keeps the whole rule, since prelude exports are unqualified there. Mangling the root (`main__name`) was rejected because ml links against root functions by their C names. `83-modules.md` §7 and law 6. Not modeled in Lean; recorded gap. |
| 1.2 | Make the strict profile usable with the prelude (F7) | **Done, by scoping profiles per module.** 0.3 cut `import(std)` under strict from 106 `OAK-D0103` warnings to 85; the rest are genuinely non-canonical (`while i < n` with an early exit, a non-constant step, a bound reassigned in the body). Profiles are now per module: `profile <default\|strict>` in `oak.mod`, the flag overriding it for the root module only, dependencies judged under their own declaration, and the spliced prelude under `default`. A strict root that imports the prelude compiles, and its own warnings still reject (`85-discipline.md` §1, `83-modules.md` §4.1, `compiler/e2e_module_profiles_test.go`). Making the prelude itself strict-clean (85 loops) remains the standard library's own obligation. |
| 1.3 | A discard form (F3) | **Done.** `_ = expr` is an expression statement marked discard; discarding unit is rejected. The unused-result rule (`OAK-D0104`) is specified as planned and now has something to point at. `85-discipline.md` §6, `10-syntax.md` §2b. |

## Tier 2 — floating point

**`f32`/`f64` implemented and tested; the rest specified.** `20-types.md`
§11.3 is the normative section the ask proposed, taken nearly as written and
tightened where the survey's evidence demanded it. The first increment lands
literals, operators, comparisons, every conversion row, the full intrinsic
set, the C lowering with `FP_CONTRACT OFF` and exact hexadecimal literal
constants, and the Go `float32`/`float64` interpreter as first witness; a
35-check program agrees bit for bit between the two (`compiler/e2e_floats_test.go`,
golden `floats`). The second increment added the `f16`/`bf16` storage
formats (bit-exact round-to-nearest-even into the formats and exact widening,
in C and in the interpreter, fuzzed through random round trips), hexadecimal
float literals, and the `f32 <-> c.Float` / `f64 <-> c.Double` rows (tested
against libm's `sqrtf`). The third increment added the float vectors
`simd.F32x4`/`simd.F64x2` with `fma`, the 2019 `min`/`max`, lane access, and
the pairwise `reduce_add` (`93-simd.md` §1.2a), agreeing across NEON, the
portable lane loop, and the interpreter — this closes revisit criterion O5.
The fourth, fifth, and sixth increments added the `math` package
(`import("math")`): `exp exp2 expm1 log log2 log1p sin cos tan asin acos
atan atan2 sinh cosh tanh asinh acosh atanh pow` and their `_f32` forms written in Oak over the correctly rounded
primitives, so every implementation computes identical bits — the answer to
ml's `exp2f` finding is that the library is the one implementation — with
documented bounds (1 ulp; 2 for `tanh`, `atan2`, and the hyperbolics)
checked by an arbitrary-precision fourth witness
(`compiler/e2e_math_test.go`), and placed float fields in records with
`size_of` over float types; `Oak.Floats` models the evaluation discipline in
Lean and proves the reproducibility theorem, exact widening, commutativity,
and the reassociation and contraction counterexamples. The design:

- `f32`/`f64` arithmetic; `f16`/`bf16` storage-only with exactly four
  operations; contextual literals with `f64` as the no-context default;
  `x: f32 = 1` is an error, spelled `1.0`.
- Semantics fixed in every backend and profile: round to nearest even,
  subnormals preserved, no reassociation or contraction ever, IEEE default
  results instead of traps, quiet NaNs with unspecified payload. Two
  conforming implementations produce bit-identical results for the core
  set; only the transcendental library may differ, and it says by how much.
- Conversions in the `{target}_{op}_{source}` scheme: `round` (including
  from every integer type — the `f32(x: i32)` constructor is deliberately
  absent because it would be exact for some widths and rounding for others),
  `bits`, and trapping/saturating/checked integer conversions.
- Intrinsics restricted to correctly rounded operations, because only those
  admit three equal witnesses; `min`/`max` take the IEEE 754-2019 semantics
  with `min_num`/`max_num` for the 2008 ones; `derive.equal/hash/compare`
  are not derivable over float fields.
- Transcendentals in a `math` package under a **fourth witness**: each
  implementation is compared to a correctly rounded reference within a
  documented ulp bound, never to each other bit for bit. This is the
  language-level form of ml's runtime finding that two `exp2f`
  implementations in one process differed by one ulp.
- `F32x4`/`F64x2` with `reduce_add` as a specified pairwise tree
  (`55-parallelism.md` §4, fourth option), `#pragma STDC FP_CONTRACT OFF`
  and `-ffp-contract=off` in the C backend (`90-backend.md` §7a), Go
  `float32`/`float64` as the interpreter witness.

Implementation order when it starts: scanner (fraction and exponent in
`readNumber`), literal typing, primitive tables, operators, conversions,
interpreter, C lowering, intrinsics, then the Lean lattice model. Every
phase must land together for the STATUS row to gain I.

## Tier 3 — spans across the FFI

**Implemented** for every element type the design admits: fixed-width
integers, `Bool`, `f32`/`f64` and the `f16`/`bf16` storage formats, boundary
tagged unions, and declared `struct` types whose fields are recursively
those, executed end to end against libc `write`, `getcwd`, and `puts`
(`compiler/e2e_ffi_spans_test.go`, `e2e_ffi_float_spans_test.go`, golden
`c_ffi_spans`). A `[]f32` weight buffer or a `[]Point` of float fields
crosses to a C kernel as pointer and count with its layout asserted at C
compile time. This closes revisit criterion O2. The
design, `92-ffi.md` §2.5: `c.span_of(v: []T)` and
`c.span_mut_of(s: [*]T)` occupy a `c.Ptr, c.Size` parameter pair of an
extern binding for the duration of that call and nowhere else; the borrow
checker treats the call as a read or write use of the owner, so the
existing exclusivity rule keeps C from receiving two writable aliases, and
the form has no type, so the pointer cannot escape. `c.String` is
constructible from a literal only. The reverse direction stays opaque. This
retires byte-at-a-time emission and lets Oak read results back once
implemented; the `Buffer[CpuOwned]` typestate of `50-borrowing.md` §11
remains the stronger later form.

## Tier 4 — storage

Recorded, not changed here. Views and spans inside records and as return
values (`OAK-B0109`) need field-sensitive provenance, which is the
authority-contracts roadmap (`roadmap-authority-resources.md`). A
runtime-sized arena with `Memory.Allocate[arena]` as its effect belongs to
the allocation-phase partition of `85-discipline.md` §4 and
`60-effects-allocation.md` §6, both still planned.

## Tier 5 — the experience

Recorded, not changed here, in the order the ask proposed and this note
endorses:

1. The pipeline operator and field accessors of `10-syntax.md` §12 are
   **already implemented** on this branch: `p |> .x |> double |> add(u32(1))`
   compiles under the strict profile and runs. The survey's "not
   implemented" was stale; ml can use them now.
2. **Done.** Uniform call syntax (`10-syntax.md` §13): `x.matmul(w).relu()`
   is `relu(matmul(x, w))` when the receiver has no method or field of that
   name — a function visible at the call site or an exported function of
   the package declaring the receiver's type. The checker rewrites the call
   in place; nothing is dispatched. Closes revisit criterion O6.
3. **Done.** Operator definitions (`10-syntax.md` §14): `operator(+) add:
   (a: Vec, b: Vec): Vec` binds `+` for a left operand of `Vec`, declared
   only in `Vec`'s package, one binding per type and symbol; `a + b` is
   exactly `add(a, b)`, rewritten into the plain call after type checking so
   nothing is dispatched or hidden. The constitution's bar is met by the
   marker and the home-package rule: every `+` on a tensor names one
   function a reader can find. Declared operator properties (7.3) remain
   the follow-on.
4. **Done.** Array literals take their shape from context (`10-syntax.md`
   §2c): `[3]u32 = [1, 2, 3]`, `sum3([4, 5, 6])`, and `dims([28, 28])`
   where `dims` takes a `[]u32` (the literal form of the variadic view;
   previously such a literal typechecked in argument position but emitted
   invalid C). `pub OP_ADD: u32 = 2` was already exported as a value readable
   as `ops.OP_ADD` and is now locked in by `compiler/e2e_module_constants_test.go`;
   const parameters on functions are 7.1 below.

## Tier 6 — verification and debugging

`#line` directives in generated C are **done** (`oak build --lines`,
`90-backend.md` §10: every function and statement maps to its Oak line).
Per-module profiles (tier 1.2) are done. A kernel launch sequence under
`oak test` landed as `Launch` targets (`110-testing.md`): `test_launch`
runs the kernel on the host, the harness records the launch, and the
runner replays it on the device and compares; a trace schema for a
program's own FFI launches remains recorded.

## Tier 7 — the numeric-runtime asks (2026-09-10)

Four asks arrived after the float and const-generic increments landed. Their
disposition, in the order to work them:

| # | Ask | Disposition |
| --- | --- | --- |
| 7.1 | Size-indexed function parameters: `matmul[m, n, k]: (a: [m*k]f32, b: [k*n]f32): [m*n]f32` | **Done.** Const-generic functions (`20-types.md` §11.0) infer the const from an argument's static length or take it explicitly and monomorphize per instantiation; arrays return by value (`90-backend.md` §10); and lengths may be arithmetic over const parameters (`[M*K]f32`, `[N+1]T`), folded to literals at instantiation so the backend never sees a symbolic extent. A product does not determine its factors, so `matmul` takes its dimensions explicitly or from a plain `[N]T` position. |
| 7.2 | Consuming parameters (uniqueness types) for buffers handed to a kernel | **Specified, not frozen.** `50-borrowing.md` §9 defines consumption semantically — use after consume is `OAK-B0111`, call-local alias exclusivity over marked arguments is `OAK-B0112` and is implemented for resource callables — and leaves the parameter spelling open (`consume File` is the working form). Implementing it for ordinary owned buffers means giving `[N]T` and records an opt-in resource protocol; that is the authority-contracts roadmap (`roadmap-authority-resources.md`), not a local change. |
| 7.3 | Declared operator properties: associative, commutative, neutral | **Direction.** A property declaration on a function (`add: (a: f32, b: f32): f32 with associative, commutative, neutral(0.0)`) would be a *claim* the compiler may use for reassociation and a *proof obligation* the test runner may discharge by property tests over the choice tape (`110-testing.md`). Floats make the associative claim false in general, which is exactly why the runner, not the compiler, should own it; the compiler would consume only claims the profile allows. Needs a normative section before implementation, alongside the operator-definition question of tier 5 (3). |
| 7.4 | Data-driven `oak test` blocks for numeric conformance | **Done.** `110-testing.md` "Table targets": a `Table` function `(row: []u8): ()` runs once per file of `testdata/oak/<Test>/rows/` in name order; results and artifacts name the failing row, rows are never minimized, a missing table is an error. `import(testing)` gained little-endian row readers (`test_row_f64` and friends) and float comparison by ULP distance or exact bits (`test_ulp_distance_*`, `test_check_ulps_*`, `test_check_bits_*`), never by `==`. Rows are byte records decoded by offset; decoding through derived codecs (`71-codecs.md`) is the later refinement once those are derivable for float fields. `testrunner/runner_test.go` (`TestTableRows`). |

## Revisit criteria (from the ml survey), current state

| Item | Criterion | State |
| --- | --- | --- |
| O1 | `f32`/`f64` with literals, arithmetic, core intrinsics, `f32 ↔ c.Float` | **implemented**, `c.Float`/`c.Double` rows included (`20-types.md` §11.3); the complete v1 `math` package implemented bit-exactly |
| O2 | `c.Ptr` plus length constructible from `[*]T`/`[]T`, checked at the boundary | **implemented** (`92-ffi.md` §2.5; integer, float, `Bool`, tagged-union, and proven-layout struct elements) |
| O3 | Any runtime-sized allocation surface | **implemented**: `Buffer[T]` owning runtime memory with custody states and Buffer fields in records (`92-ffi.md` §2.8), the `arena` package |
| O4 | Views or spans in records or as return values | **implemented**: borrows inside aggregates and region records (`50-borrowing.md` §8b), region-indexed borrowed returns (§8c), scalar views of record views (§8d) |
| O5 | `F32x4` with `mul` and `fma` | **implemented** (`93-simd.md` §1.2a; NEON and portable lowerings agree with the interpreter) |
| O6 | A frontend surface for `x.matmul(w).relu()` | **implemented**: uniform call syntax (`10-syntax.md` §13), operator definitions (§14), and the pipeline operator (`x \|> matmul(w) \|> relu`) |

## Tier 8 — the second numeric-runtime list (2026-09-11)

The list arrived as six items; most were already on the branch. Their state
against the current tree, with what changed today:

| # | Ask | Disposition |
| --- | --- | --- |
| 1 | Floats (tier 2) | **Already done**: `f32`/`f64` with fixed IEEE semantics, `FP_CONTRACT OFF` and `-ffp-contract=off`, `f16`/`bf16` storage, the `bits` and `round` rows, correctly rounded intrinsics, the `math` package under a fourth witness (`20-types.md` §11.3, STATUS row). Not yet: the Lean lattice model. |
| 2 | Spans across the FFI (tier 3) | **Already done** for integers, floats, storage formats, tagged unions, and proven-layout structs (`92-ffi.md` §2.5). **New today**: structs by value in extern signatures (§2.3) — Metal's struct-by-value calls and libc's `div_t` return without a pointer. |
| 3 | F13 declarations before use | **Already done**: annotated top-level bindings are predeclared (STATUS "Order-independent package scope"). |
| 3 | F14 assertions without locations | **Already done**: `assert` traps name file and line in hosted builds (STATUS "Located assertion traps"). |
| 3 | F16 `\|` inside a `?` arm | **Fixed today** (`10-syntax.md` §3b): a third bare `\|` after a Bool conditional's two arms is a parse error naming the fix; it used to parse as a bitwise or over the whole conditional. Inside a bare arm `\|` stays the separator; `(a \| b)` or a braced arm spells the operator. |
| 3 | F18 a line starting with `(` continues the expression | **Fixed today** (`10-syntax.md` §4a): a call or index never continues across a line break; a line beginning with `(` or `[` begins a new statement. |
| 3 | F19 a float conversion as a global initializer fails inside clang | **Fixed today** (`60-effects-allocation.md` §10a): conversions and float constructors over constants are compile-time constants, folded through the interpreter and emitted as literals (`HALF: f16 = f16_round_f32(0.5)`, a `[4]bf16` table, nested and inside record/array literals); anything still non-constant fails C emission with `OAK-T0501` as an Oak error naming the global and its position, never a clang error against the marker macro. |
| 4 | Pipeline operator, shape literals, `pub` constants, size-indexed parameters | **Already done** (tier 5 items 1 and 4, tier 7.1). |
| 4 | Match on integer constants | **Already done**: `x ? \| 1 => a \| 2 => b \| _ => c` typechecks and runs; the nine-deep `?` chain can be one match today. |
| 4 | `break` in bounded loops | **Done today** (`85-discipline.md` §3a): `break` leaves the innermost `while`; a certified bounded loop stays certified; executed both ways. |
| 5 | `f8` and packed 4-bit with block scales as storage types | **Done today** (`20-types.md` §11.3.1, §11.3.1a; STATUS rows). `f8e4m3` and `f8e5m2` are storage types on the `f16`/`bf16` pattern: exact widening, `round` with each format's own overflow rule (E4M3 to NaN, E5M2 to infinity), a `saturating` narrowing that clamps to the largest finite value, `bits` with `u8`, one-byte layout, `uint8_t` at the boundary; C helpers and interpreter swept against a Go reference over every pattern. Packed 4-bit is a library package, not a type: `import("mx")` gives the OCP MXFP4 block (32 E2M1 elements, one E8M0 scale, 17 proven bytes) with quantize, dequantize, and element access, written in Oak. |
| 6 | `#line` directives | **Already done** (`oak build --lines`). |
| 6 | Per-package discipline profiles | **Already done**: `profile <default\|strict>` in `oak.mod`, judged per module (`85-discipline.md` §1). |
| 6 | A trace schema so `oak test --sim` can replay a launch sequence | **Dropped, by decision.** A launch-sequence replay would need every FFI call and its arguments recorded as a trace event, and recording at the boundary adds latency to the path the project tunes for throughput; the project values that performance over the replay. `testing_trace` stays as it is (semantic events only, `110-testing.md`), and a replay design would have to find its events somewhere other than the boundary. |

## Tier 9 — the third list (2026-09-11, evening)

Six items, of which three were requests for design and three could be
answered against the tree today:

| # | Ask | Disposition |
| --- | --- | --- |
| 1 | Inbound buffers: a borrowed view over a `c.Ptr` plus length under a stated trust contract, or the `Buffer[CpuOwned]` typestate | **First increment done today** (`92-ffi.md` §2.7): inside an `unsafe` block, `v: []f32 = c.borrow[f32](p, n)` views `n` elements of runtime-owned memory and `s: [*]f32 = c.borrow_mut[f32](p, n)` writes them, for the block's extent, under the stated foreign buffer contract (the pointer addresses `n` elements with Oak's layout, stays mapped, is unaliased for writes). The borrow cannot leave the block, indexing is bounds-checked against `n`, the element types are the boundary types of §2.5.1, and each borrow is recorded as an `OAK-B0110` assumption. Readback, host-side conversion, and test comparison can move into Oak on this; uploads write through `c.borrow_mut`. The `Buffer[CpuOwned]` record that owns a foreign allocation across calls is the increment after runtime-sized arenas (§2.7.5). |
| 2 | Runtime-sized allocation and views inside records | **Done today, first increment** (`92-ffi.md` §2.8, `60-effects-allocation.md` §6): `weights: Buffer[f32] = c.own[f32](p, count)` inside `unsafe` owns a runtime allocation of any size until `free(c.disown(weights))`; `view(&weights)`/`span(&weights)` borrow it like a fixed array, so `tensor_of(view(&weights), rows, cols)` builds a `Tensor[R]` region record over it and `subslice` carves ranges; `import("arena")` reserves aligned element ranges as offsets. The `Tensor` record holding a view already worked through the region records of `50-borrowing.md` §8c — both `Tensor { data: v, rows, cols }` locally and `tensor_of(v, rows, cols)` across calls — and is now executed over a buffer. Outside this increment: a buffer inside a record or global (the custody typestate) and several writable ranges live at once (§6 disjointness or an `unsafe` assumption). |
| 3 | F19 float conversion as a global initializer | **Fixed today** (Tier 8 table above, `60-effects-allocation.md` §10a): folded, or an Oak error. |
| 4 | `pub` constants, match on integer constants, the pipeline operator | **Already done**, verified today: `pub MX_BLOCK: u32 = u32(32)` is exported and read as `mx.MX_BLOCK` (`83-modules.md` §5 example `geo.MAX_POINTS`); `op ? \| 0 => a \| 1 => b \| _ => c` typechecks, runs, and now extracts to Lean; the pipeline operator is `10-syntax.md` §12. If the packages still export `op_add(): u32` functions, that is a port left over from before exported constants landed. |
| 5 | Lean extraction reaching the ml subset | **Extended today** (`95-extraction.md` §2): integer-constant matches (the scheduler's op dispatch) extract as if-chains in value and statement position; the integer conversion rows extract (`trunc`/`bits` as Lean's wrapping conversions, `saturating` as a clamp); Oak's implicit same-signedness widening is made explicit. An ml-shaped sample — a `Shape` record of `u64`s, view algebra over a `[16]u64`, a lane reduction with a `while` loop and `%`, a window `subslice`, an op dispatch on constants — extracts, compiles under Lean 4.33.1, and `main` evaluates to the compiled program's exit code. Still outside: floats, records with more than one level of field assignment, `checked` conversions, matches over records. |
| 6 | A strict-clean prelude, or `json` under strict | **Verified clean today**: a strict-profile module importing `json`, `strings`, `hash`, or `mx`, and a strict-profile program using the derived JSON encoder, all compile without a strict diagnostic (probed against `WithProfile("strict")` and `profile strict` in `oak.mod`). If a root module still has to default, the trigger is in the module's own code; send the diagnostic and it gets a row here. |

## Follow-up asks from the authority work (2026-09-11)

Gaps the authority roadmap (milestones 1–4, `roadmap-authority-resources.md`)
ran into while landing callee-entry authority, callable boundaries,
provenance, and result contracts. The first group blocks using the features
from Oak source; the second is fixture friction that keeps recurring.

Two constraints govern every proposal here: **syntax stays lightweight** —
reuse the words and positions Oak already has, add no punctuation-heavy
clauses and at most one contextual word — and **no allocation is
introduced** (00-constitution: no hidden work). Every authority fact is
checked at compile time and erased; none of the features below adds a
runtime representation, a copy, or an allocation. Where the checker today
*forces* a copy (items 4 and 8), that is the allocation to remove.

Prerequisites for adopting the authority features:

1. **Source spelling for result identities and callable contracts.** Fresh,
   alias-of-argument, borrow-of-arguments, and mutable reborrow exist only
   as protocol declarations and SemIR effects (`return-fresh`,
   `return-alias`, `return-borrow`, `return-borrow-mut`); contracts on
   function-typed parameters (`callable-*`) likewise. `via f(consumed h)`
   covers parameter modes only. Proposal, reusing the mode words and the
   `:` result position of the `via` line, with elision like section 8c's
   region returns:

   ```oak
   via open(): fresh                         // fresh result
   via same(consumed h): h                   // alias: the result is h
   via cursor_of(borrowed a): borrowed       // borrow of every borrowed parameter (elided)
   via merge(borrowed a, borrowed b): borrowed a   // explicit origin subset
   via mut_cursor(borrowed-mut a): borrowed-mut    // mutable reborrow
   via apply(consumed h, f(consumed))        // callable contract: f's modes, positional
   ```

   `fresh` is the only new (contextual) word; a bare parameter name is the
   alias form; `borrowed`/`borrowed-mut` in result position borrow every
   parameter of that mode unless origins are named. No result clause keeps
   today's meaning (unknown, fail closed).
2. **A trusted boundary for resource primitives.** Definition-less
   declarations require an asm unit and `c.extern` requires C types, so a
   primitive such as a cursor over an arena cannot state a borrow honestly;
   today a provenance-free body is accepted for a borrow claim because a
   borrow is the most conservative claim. Proposal: no new keyword — a
   definition-less declaration that a `via` line gives a result clause is
   the trusted boundary, and the compilation requires the body from an asm
   unit or an extern as it does today.
3. **Method calls on ADT receivers do not lower to C.** Receiver contracts
   typecheck and round-trip through SemIR but cannot be executed compiled.
4. **Record-typed parameters and results carrying resource fields are not
   governed at calls.** A record with resource fields passed by value to an
   unmarked function is not checked; records holding borrowed fields
   therefore fail closed (cannot be passed or returned), which forces the
   caller to copy the borrowed value out — the one place the current rules
   cost an allocation-shaped copy. Proposal: the `via` parameter list
   accepts field paths (`via take(borrowed h.c)`), and a record result
   clause names the field (`: borrowed h.c`); no record-level mode word.

Fixture and ergonomics friction:

5. No bare block statement: scoping requires `flag ? { } | { }`, which
   matters more now that dependencies and suspension are lexical. A bare
   `{ ... }` statement is the lightest fix and allocates nothing. (`defer`
   landed 2026-09-12, `10-syntax.md` §4b, so the most common reason to
   want an inner scope — closing at a known point — no longer needs one.)
6. Statement lines cannot start with `(`, `-`, or `!`.
7. Closure literals cannot take typed parameters.
8. One protocol per resource type; array elements never carry provenance,
   so a borrowed result cannot sit in an array without copying.
9. `20-types.md` §11.3.8 should cite bf16 as the bfloat16 convention
   (Google Brain, vendor ISA documents) rather than IEEE 754, which does
   not define it.

## Tier 10 — the fourth list (2026-09-13): the road to the top

Source: the ml pilot's asks as filed after design logs 0080–0086 and RFC
0004 ("declared order"), nine items. Each row names the Oak reading and
its state; rows move to **Landed** with the PR that carries them.

| # | Ask | Oak reading | State |
| --- | --- | --- | --- |
| 1 | **F3 / 5.16, declared order.** `add with associative, commutative, neutral(0.0)` as a claim on the reducing operator, a scope form that declares the order once, no `any`. RFC 0004 is the specification; ml's `ml_order_default` / `ORDER_BOUNDED` the working reading; a measured 2x on the large matmuls. | Oak already had `laws { }` on operator definitions and `order tree \| left \| any { }` with `reduce.reduce` (#273). The gaps were three: an operator cannot be declared over a builtin type, so an `f32` add could carry no claim; `any` was the wrong name for a checked permission; and `reduce.tree` over a lawful operator regrouped silently, against "the exact order is the default". **Landed** (`feat(reduce): declared order — laws on plain functions, order bounded, tree keeps its name`): `laws { associative, commutative, identity(0.0) }` on any plain function of two parameters of one type (`identity` is the spelling of `neutral`; the element is checked at the operand type; `oak vet` lists it, `:lean` and `oak prove` state `law_<fn>_<law>` for it); `order bounded { }` replaces `any` — the permission to regroup, refused without the claim, and `order any` is a parse error that names `bounded`: there is no unchecked order; `reduce.tree` and `reduce.left` are the grouping they name everywhere, and only `reduce.reduce` under `bounded` lowers to `chain`. `Oak.Reduce.resolve` is the checker's rule (`resolve_default_exact`, `resolve_bounded_needs_claim`, `resolve_regroups_only_bounded`, `resolve_named`, `bounded_sound`); the rounding bound stays `Oak.FloatBounds`. `55-parallelism.md` §4, `10-syntax.md` §14a. | **Landed** |
| 2 | **F2, the reduction primitive whose order is a language fact.** `reduce[op](xs, lanes, run)` with the lane rule as its specified order, identical in the interpreter, C, and Metal; `canon` is that primitive by hand. | **Landed** (`feat(reduce): the lane rule as an order — reduce.lanes, group_lanes on the device`): `reduce.lane_of(i, run, count)` and `reduce.lanes(xs, zero, f, count, run)` — `count` lane-strided partials (a power of two up to 256) folding in index order from `zero`, then the xor butterfly at offsets `count/2 … 1` with lane 0 the result, exactly `canon.canonical_sum` — and `reduce.group_lanes(G, xs, lo, m, zero, f, run)`, the cooperative form the Metal emitter realizes with the threads as lanes and the butterfly over threadgroup scratch, run on this machine's GPU in the tests against the host's value. `Oak.Reduce.lanes` is the model: `bfly_two/four/eight` spell the grouping, `lanes_one` is `left`, and `lanes_eq_left` proves that under `laws { associative, commutative, identity(zero) }` every lane count and run is the sequential fold, so the canonical order is a legal regrouping under the claim and the exact one without it. `canon` can now be `reduce.lanes` with `lanes = canon.reduce_lanes(...)`, and its theorems are about the language's definition. `55-parallelism.md` §4 "The lane rule as an order", `56-kernels.md` §7. | **Landed** |
| 3 | **5.21, measured constants.** A constant marked `measured` with a range, supplied at load time within it, theorems quantified over the range. | **Landed** (`feat(globals): measured constants — a range, a pinned value, the load's value`): `TILE_GROUPS: u32 (measured: 16, 1024) = 128` (`60-effects-allocation.md` §10b). The compiled program asks one weak hook, `oak_measured_value(name, pinned)`, at load — hosted builds define it over `OAK_MEASURED_<NAME>` and run the initializer as a constructor, so a `dlopen`ed library sees its values at load; ml's runtime may define the hook itself from its tuning — checks the answer against the range, and stops the program by name otherwise, so a hung GPU never comes from an unchecked knob; the interpreter reads the same variables. The constant is never assigned or folded (`OAK-T0502`, `OAK-T0501`); `oak vet` lists it. The extraction renders it `opaque` with `NAME_range` as the hypothesis, so `matmul_splits_with`'s cases theorem is stated once over the range and `TILE_GROUPS`/`SPLIT_THREADS` need no parameters; `Oak.Measured.load_in_range` is why the range is the whole set of values a run can have. | **Landed** |
| 4 | **F1, kernels as Oak functions.** The strict subset plus thread-index intrinsics, threadgroup memory as a typed arena, simd intrinsics under the three-witness rule, compiled by Oak to MSL and C; replaces the string-assembling emitters (~4000 lines of `schedule.oak`). | `56-kernels.md` has kernels as functions with a Metal emitter (F1 first increment), the cooperative `group_tree` and `group_lanes` (this list's item 2), records and layout-typed matrices as parameters (item 6). What the string emitters still express and the subset does not, in the order the increments go: **(a) the thread's place in its group** — a `lane()` intrinsic in group kernels (the `oak_lid` the emitter already binds), with the store rule extended from "one thread stores" to "each lane stores its own slot", `out[base + lane()]`, judged like the tile shape; **(b) threadgroup memory as a typed arena** — a kernel-local `[N]T` declared `threadgroup` (one per kernel, `N` a literal), indexed under the same check as a fixed array, with `barrier()` as a statement and the uniformity rule the group kernels already have; the exact tiled matmul's staging tile is this; **(c) simdgroup intrinsics under the three-witness rule** — `simd_shuffle_xor(x, off)` and `simd_sum` as builtins whose host and interpreter realizations are the lane model of `reduce.lanes` (`Oak.Reduce.bfly`), so a kernel that spells the butterfly by hand computes the bits `group_lanes` computes; **(d) fusion as a pass** — a kernel that calls another kernel's body helper is one kernel, which is what `schedule.oak`'s fused epilogues do by string. Each is a subset row with a Metal realization, a C realization, an interpreter realization, and a Lean statement (`Oak.Kernel` for the store rules, `Oak.Reduce` for the intrinsics). The 4000 lines of `schedule.oak` shrink as each lands; the first two are the next Oak increments after this list. | **(a) and (b) landed** (`feat(kernels): lanes, threadgroup memory, and barriers — the host form and the device agree`): `lane(G)`, lane-indexed stores as the lane's own slot, `name: [N]T (threadgroup)`, `barrier()` at the top level, one host rewrite shared by the C backend and the interpreter (phases as lane loops, private locals as `[G]T`), `Oak.Kernel.lane_disjoint` and `phases_perm`, device runs in the tests (`56-kernels.md` §2a). **(c) landed** (`feat(kernels): the simdgroup shuffle — simd_shuffle_xor under three witnesses`): `simd_shuffle_xor(v, off)` in top-level statements, the host form's partner reads through per-lane temps, `Oak.Reduce.shuffle_butterfly_lane0` for the hand-spelled butterfly; `simd_sum` stays a spelling, not an intrinsic. **(d) landed** (`feat(kernels): fusion — a kernel calls a kernel at its position`): an ordinary kernel calls another with its own position, the callee is inlined as a helper, its accesses are judged as the caller's, one shape per fused kernel (`Oak.Kernel.fuse`, `independent_fuse`, `run_fuse`). The intermediate buffer stays a buffer; register-level epilogues are helpers applied to the value, which the subset always had. **F1's four increments are complete**; `schedule.oak`'s string emitters now have an Oak spelling for everything they express. |
| 5 | **F4 / 5.19, steps as values.** `Launch` and `Readback` as effects; a step admits the first and refuses the second. | **Landed as an idiom** (`docs(effects): steps as values — Device.Launch, Device.Readback, and the Step record`): effect rows already carried it. `Device.Launch` and `Device.Readback` are declared on the runtime's externs (`effects { }` classes are `Namespace.Name`, free to declare), and `Step: type = struct { run: (u32) -> () effects { Device.Launch } }` is the step: `Step { run: body }` is checked where it is built, so a body that reads back is refused by the reader's name (`OAK-E0105`), and a replay declaring `forbids { Device.Readback }` calls the field through a rowed local and holds through the stored value (`Oak.EffectRows.forbids_sound`). `60-effects-allocation.md` §2b writes the idiom down; `compiler/e2e_steps_test.go` pins it (admitted, refused, stored and replayed). The persistent form is a `Step` whose body is one launch. What ml changes: the capture API's callers become `Step` values. | **Landed** |
| 6 | **F6 / 5.20, layout in the type.** `Tensor[n, k, layout]` so `ml_linear` refuses the layout it cannot make fast and the lane rule is stated over the type. | **Landed** (`feat(tensor): layout in the type — RowMajor2 and ColMajor2`): `RowMajor2[R]` and `ColMajor2[R]` are matrices whose strides are their type's (no stride fields), `row_major_transpose`/`col_major_transpose` retype the same storage, `matvec_rows(w: RowMajor2, x, out)` is the k-contiguous form and a `ColMajor2` argument is a type error at the call — `ml_linear` written this way refuses the layout it cannot make fast — and `row_major_tensor`/`col_major_tensor` give the strided `Tensor2` for the general accessors; kernels take the records as they take `Tensor2`. Lean over the extraction: `row_major_contiguous`, `col_major_contiguous`, `transpose_retypes`, `row_major_tensor_at`, `col_major_tensor_at`. **Shape in the type followed** (`feat(shape): matrices with const dimensions — shape agreement as a type equation`): `import("shape")`'s `Mat[R, N, K]`, `mat_matvec` and `mat_matmul` sharing `K` in their signatures, a mismatch refused at the call; the checker now recovers const parameters through a region record's erased regions and instantiates generic bodies with float literals, which the shaped matrix was the first to need. `ml_linear` can carry both its layout and its shape in the type. `56-kernels.md` §8a–§8b. | **Landed** |
| 7 | **D3, D5, E2 — the FFI items that move the runtime into Oak.** | All three are landed on Oak's side (calls through a `c.Ptr` with a declared signature, `c.msg_send` under a signature, `link`/`framework` in `oak.mod`; the rows above). What remains is ml's adoption; Oak's part is to answer the gaps that adoption finds. | Landed (Oak side) |
| 8 | **Proof plumbing: E4** (extracted `Float32` to `Oak.Floats`), **F25** (extraction of package-level state), **F23**, **F24**. | **F25 landed** (`feat(lean): package state threads through the extraction`): a global some function assigns is package state — the functions that touch it take it as a parameter and return it when they write it, after the threaded spans, exactly as writable spans are threaded; `NAME_init` is the starting value; loops thread it as a variable (`95-extraction.md` §3 "Sixth"). ml's `view` package and every flat-arena package extract without a rewrite. **F23 landed** (`fix(codecs): the codec words stay ordinary where the program declares them`): only an undeclared `encode`/`from`/… is the codec form, and the diagnostic carries its position. **F24** was fixed in round two. **E4, first bridge increment landed** (`feat(lean): bit-level f32 arithmetic and the rounding bridge`): `Oak.FloatOps.add32/sub32/mul32` are binary32 addition, subtraction, and multiplication at the bit level (one `fma` each), `--lean-floats bits` renders `f32` arithmetic through them, and `roundShift_eq_roundNat` with `roundTo_value` prove that what `encode` packs in the normal range is `Oak.Floats.roundNat` of the exact significand, so `Oak.FloatBounds`'s bounds are bounds on the extracted operations wherever the result is normal; a differential test holds them to the host on edge and random operands (NaN, infinities, subnormals, signed zeros included). What remains for RFC 0004's bound end to end is stating the butterfly of `canon` over `add32` and instantiating `Oak.FloatBounds.tree_error_log` at `p = 24` — a statement in ml's Lean, over these definitions. | **F25, F23, F24 landed; E4 landed** |
| 9 | **String building in the strict subset.** | Two strings cannot be joined without an open/close pair or a bound variable; the `strings` builder exists. The increment is `+` on `string` views into a caller's span under the strict rules (no allocation), or the builder's `append` accepted as an expression. | Planned |

**What ml changes on this list (2026-09-14).** Ask 1: `order bounded { }` around the training step's matmuls, `laws { associative, commutative, identity(0.0) }` on `canon`'s add, and `ml_order_default` becomes a scope form. Ask 2: `canon.canonical_sum` becomes `reduce.lanes(values, 0.0, add, lanes, run)` and the kernels' hand-spelled lane loops and butterflies become `reduce.group_lanes` where a threadgroup reduces; the canonical-order theorems of `spec/lean/Ml/Canonical.lean` are then statements about `Oak.Reduce.lanes`. Ask 3: `TILE_GROUPS: u32 (measured: 16, 1024) = 128` and `SPLIT_THREADS` likewise; `ml_tune_set` becomes the `oak_measured_value` hook (or `OAK_MEASURED_TILE_GROUPS` from the bench), `matmul_splits_with`'s parameters go, and its cases theorem is stated once over the range. Ask 5: the capture API's callers become `Step` values whose `run` carries `{ Device.Launch }`. Ask 6: `ml_linear_t`'s weight is a `RowMajor2` and the `[K, N]` matvec row is refused by type. Ask 7: nothing on Oak's side. Ask 8: the `view` package and every flat-arena package extract as they are; `encode`/`from` keep their names. Ask 9: literal spellings assemble with `+`.

## F23 follow-up (2026-09-16): bootstrap codec names

**Fixed** (`71-codecs.md` §12, `83-modules.md` §9). The bootstrap loader
no longer lists `from`, `encode`, `decode`, or `encoded_size` as synthetic
exports. `from: u32 = 3` and ordinary codec-named functions now compile
after either `import(std)` or `import("std")`; generic functions with
explicit type arguments also keep their ordinary meaning. Actual library
export collisions are still rejected. `compiler/e2e_codec_names_test.go`
checks compiled C and interpreter results and the real-export rejection;
the existing JSON and Binary codec tests retain coverage of the contextual
codec forms.

## F32 follow-up (2026-09-16): group stores

**Fixed by rejection in the kernel subset** (`56-kernels.md` §2a).
A lane-independent span store used to receive a Metal-only lane-0 guard
even when its Oak guard selected another lane. The host executed the store
and the device dropped it. The compiler now requires uniform control and
values, or an explicit enclosing lane-0 selection, before it permits that
lowering; otherwise ordinary compilation rejects it with `OAK-K0101`.
The dependency analysis follows assignments and loop back edges as well as
branch conditions, including lane-dependent breaks. Local aggregate and
mutable-buffer reads are conservative. Existing lane-indexed outputs,
cooperative reductions, and explicitly selected lane-0 shuffle outputs
retain their behavior.

`compiler/e2e_kernel_uniformity_test.go` covers direct and indirect guards,
control-dependent values, loops, aggregates, helper-state isolation, and
accepted uniform/lane-0 forms. `compiler/e2e_kernels_gpu_test.go` compares
the accepted forms on the device with the host tests' expected values.

## F29 follow-up (2026-09-16): imported measured names

**Fixed** (`60-effects-allocation.md` §10b). The C backend and interpreter
now decode imported measured constants with the module system's canonical
name decoder before calling the hook or looking up the environment key.
`TILE_GROUPS` in an imported package is supplied by
`OAK_MEASURED_TILE_GROUPS`; it is no longer asked for as `TILE_uGROUPS`.
Root names keep their source spelling, including a literal `_u`, and the
internal C symbols retain their package mangling. Range checks and malformed
integer rejection still run before `main`, including for custom hooks.
`compiler/e2e_measured_imports_test.go` covers imported and root spellings,
ignored escaped aliases, invalid overrides, and custom hooks in addition
to interpreter/C agreement.

## F30 follow-up (2026-09-16): Metal helper names

**Fixed** (`56-kernels.md` §2). Metal helpers now occupy a private compiler
namespace. Each function name and specialization binding is escaped as a
separate component, so `plus` and `minus` cannot collide with Metal's
standard library, `thread` and `thread_` remain distinct, and separate
function-parameter bindings get separate symbols. Fused kernels and
cooperative reduction combiners use the same naming rule. Kernel entries
and launch descriptors retain their existing names.
`compiler/e2e_kernel_helper_names_test.go` checks the C and interpreter
results, the emitted symbols, and compilation and execution on Metal;
the device regression reproduced both the library ambiguity and the
keyword-suffix collision before the fix.

## F33 follow-up (2026-09-16): effects of foreign borrows

**Fixed** (`92-ffi.md` §2.7.1). The effect checker recognizes
`c.borrow[T]` and `c.borrow_mut[T]` as compiler intrinsics constructing a
view or span, so they no longer make a caller's effects unknown. Calls
that provide the pointer or count retain their effects, as do other calls
inside `unsafe`. Foreign borrow placement, lifetime, bounds checks, and
the recorded `OAK-B0110` contract still apply. The tests cover direct and
transitive `forbids`, default and strict profiles, C-backed reads and
writes, and rejection of forbidden or unknown operand effects.

## F31 follow-up (2026-09-16): test child diagnostics

**Requested diagnostics implemented; failure reproduced in resident mode.**
`oak test --trace-processes` records compiler and harness launch argv,
working directory, full environment, and exec/fork mode on stderr
(`110-testing.md`, "Process diagnostics"). Every case names its test and,
for resident execution, the worker PID and inherited launch context.
The default resident path forks cases; `--resident=false` supplies a fresh
exec. The diagnostics are opt-in, separate from result JSON
and test output, and do not alter process setup or verdicts. Tests verify
the observed child context and both modes, including concurrent cases and
passing/failing tests in the same run.

An isolated copy of ml's sources and linked runtime reproduces the report
with host Metal access: `TestCheck10` passes and `TestCheck39` cannot reach
`MTLCompilerService` in resident mode; both pass with `--resident=false`.
The case traces show identical working directories and launch environments.
The copy restores `TestCheck39` and adds the explicit lane-0 store guard
that F32 now requires for `matvec32`'s handwritten shuffle reduction;
ml's checkout is unchanged. Fresh exec passes on a second run as well, but
the repeated resident run also passes: the failure is intermittent in this
probe. `--resident=false` is a tested comparison option, not an established
fix for the underlying service failure, whose cause remains open.

## F27 follow-up (2026-09-16): nested stores in the extraction

**Fixed** (`95-extraction.md` §2). Assignments such as
`views[id].shape[d] = value` rebuild every enclosing record and array back
to the named owner. Loops, conditionals, span calls and span windows carry
that updated owner. Global records and arrays of records now use the same
zero defaults as local records, preserving fixed-size array fields.
`compiler/e2e_lean_nested_assignment_test.go` compares C and interpreter
execution and checks the extracted result in Lean's kernel, including
neighboring elements, nested fields, package state, exhausted fuel and
the existing out-of-bounds totalization. The actual ml `view` and `graph`
packages now emit extractions that pass Lean without source changes. This
also required escaping the Lean keyword `matches` used as an ml local name.

## F28 follow-up (2026-09-16): named function arguments in the extraction

**Fixed for named function arguments** (`95-extraction.md` §2, §4).
`reduce.lanes(values, zero, plus, lanes, run)` extracts by specializing the
checked callee at `plus`. Distinct callback bindings produce distinct
definitions, and forwarding a function parameter preserves the binding.
Callback span writes and package-state reads/writes propagate through
loops, conditionals and self-recursive calls. The checked AST is unchanged.
Computed function values, unbound function parameters at extraction roots,
and reassignment of a bound function parameter remain outside the subset.

`compiler/e2e_lean_function_arguments_test.go` compares C, interpreter and
Lean execution for `reduce.lanes` with sum and maximum callbacks at 1, 4,
32 and 256 lanes. Lean's kernel also checks a stateful callback program
with forwarding, multiple function slots, recursion and span writes inside
a loop; unsupported dynamic bindings fail closed. A temporary copy of ml's
`canon` package replaces the handwritten `canonical_sum` body with
`reduce.lanes`; its extraction passes Lean. ml's checkout is unchanged.

## Ask 5.25 follow-up (2026-09-16): lane-strided stores

**Implemented for the quotient-loop form** (`56-kernels.md` §6).
`out[gid * T + s * G + lane(G)]` is admitted under `while s < T / G`,
with the counter changed only as the body's last statement, the literal
stride matching the group size, and an immutable tile width. The base,
lane, and bounded offset may be held in immutable locals. Stores execute
in every owning lane. A partial row tail is untouched; arbitrary
offset guards remain outside this rule, and buffer bounds checks remain.

`compiler/e2e_kernel_strided_test.go` compares C, the interpreter, and
Metal across three rows with zero, short, divisible, and nondivisible
widths. Regressions reject mismatched strides and bounds, changed aliases
and counters, and span reads outside the proven row. `Oak.Kernel` proves
the offset bound, disjoint grid positions, and disjoint lanes.

## Ask 5.27 follow-up (2026-09-16): extraction namespaces

**Implemented** (`95-extraction.md` §1). `oak build --lean out.lean
--lean-namespace Ml.CanonBits --lean-floats bits ./canon` emits the complete
extraction under the chosen namespace; the ordinary extraction can use
`Ml.Canon`. Omitting the option retains `Oak.Canon`. `lean_cli_test.go`
builds both modes and imports them together into Lean, checking their
definitions and results without editing generated text. The namespace and
float mode leave the generated C identical. This removes the gate's
namespace-line `sed`.

## Roadmap disposition (2026-09-11, night)

ml's `docs/notes/oak-roadmap.md` (stages A–E) against the Oak tree, after the
Stage B branch `sam/roadmap-stage-b`:

| Item | Ask | Disposition |
| --- | --- | --- |
| A1 (F22) | a strict module may borrow runtime memory (`OAK-B0110` as an assumption severity or an `oak.mod` admission) | **Fixed** (`feat(modules): admit recorded assumptions in oak.mod so strict modules can borrow runtime memory`): the manifest directive `admit OAK-B0110` (`83-modules.md` §4.1, `85-discipline.md` §7). The admitted assumption stays recorded — `oak vet` and `:obligations` list it marked "admitted by oak.mod", `:lean` still states it — but no longer rejects that module's packages under strict; the zero-warning rule is otherwise unchanged. Admissible codes are exactly the recorded assumptions (`OAK-B0110`, `OAK-D0102`, `OAK-D0103`); an error code fails the manifest (`OAK-M0112`). Per module, like profiles: a dependency's manifest speaks for its own packages; `--profile strict` on the command line grants nothing. Tests: `compiler/e2e_strict_admit_test.go`, `modules.TestManifestAdmit`, the CLI vet case. The admission shape was chosen over an assumption severity because it keeps strict's rule intact and makes the accepted contract a reviewable line in the module. |
| B1 (F21) | assertion traps name the file, not the root directory | **Fixed** (`fix(codegen): attribute assertion traps to the token's source file`): `oak_assert` and `#line` take the file from the token's `package#file` stamp, relative to the package directory (`fuzz/fuzz.oak:4`). |
| B2 (F20, oak #149) | a slice of an inline view compiles | **Fixed** (`fix(codegen): slice inline views and spans through the checked helpers`): `view(&x)[lo:hi]` and `span(&x)[lo:hi]` classify as the view/span of `x` and lower through `oak_view_slice_T`/`oak_span_slice_T`, bounds-checked; `len(view(&x))` folds the same way. |
| B3 (F9, F10) | string literals usable directly as arguments | **Fixed** (`fix(borrow): string view conversions as call-argument temporaries`): `f(str_bytes("x"))` and `f(str_bytes(name))` borrow for the call's extent and are dropped after it (`50-borrowing.md` §12); a `string` parameter takes any tracked string (`count(who)` with `who: string = "oak"`), and the `path` package is callable with spelled text (`path_clean(dst, str_bytes("a/./b"))`). |
| B4 (F15) | shape arity | As the roadmap says: eased by list literals in argument position; closable with a note once const generics cover the `[]u32` shape parameter. |
| D1 | `c.String` from Oak bytes | **Fixed** (`feat(ffi): c.cstr hands C a NUL-terminated view for one call (D1)`): `c.cstr(v)` in an extern call stands for a `c.String` parameter and passes the base pointer of a named `[]u8` view whose last byte is NUL (checked at the call, trapping with the source position) or of a NUL-terminated literal (checked at compile time); `OAK-F0110`; a read use of the owner for the call's extent (`92-ffi.md` §2.5.3). |
| D2 | inbound C strings | **Fixed** (`feat(ffi): c.borrow_string views a NUL-terminated C string inside unsafe (D2)`): `c.borrow_string(p)` yields a `[]u8` view of the bytes before the terminator, length scanned at runtime, NULL the empty view, under `c.borrow`'s placement rule and `OAK-B0110` contract, so `getenv` results are read by Oak (`92-ffi.md` §2.7.1). |
| D3 | calls through a pointer (a `c.Ptr` from `dlsym` invoked with a declared signature) | **Fixed** (`feat(ffi): calls through a pointer with a declared signature (D3)`): `f: c.Fn[(c.Ptr, c.UInt32) -> c.Int32] = c.fn_at(p)` inside `unsafe` names the function at `p` with the annotated boundary signature; `f(args)` is checked exactly as an extern call (every argument form of §2.5), lowered to a cast-and-call, fails closed under `forbids` (`OAK-E0103`), and records the trust contract as `OAK-B0122` (strict modules `admit OAK-B0122`); `c.fn_at` of NULL traps at the conversion; `c.Fn` anywhere but that binding is `OAK-F0113` (`92-ffi.md` §2.10, `compiler/e2e_ffi_fnptr_test.go` calls `strlen` and `time` resolved through `dlsym`). |
| D4 | process spawning | **Fixed** (`feat(ffi): argument vectors, out-parameters, and the null pointer for process spawning (D4)`): `c.argv_of(bytes, slots)` forms a NUL-terminated `char *const argv[]` at the call over Oak-owned strings and `[*]c.Ptr` slots, checked for the terminator and the slot count at the call; `c.out(x)` passes the address of a local `c.*` scalar or boundary struct for one call; `c.null()` spells the optional pointers. `posix_spawn` of `/bin/echo` and `/usr/bin/false` with `waitpid` reading the status is executed (`compiler/e2e_ffi_spawn_test.go`; `92-ffi.md` §2.5.6–2.5.7). `posix_spawn`/`waitpid`/`execve` are plain externs now. |
| D5 | the Objective-C bridge (`c.msg_send[Sig](receiver, selector, args...)` casting `objc_msgSend` to the declared signature, plus selector registration) | **Fixed** (`feat(ffi): Objective-C message sends under a declared signature (D5)`, `92-ffi.md` §2.12): `c.msg_send[(params) -> ret](receiver, selector, args...)` inside `unsafe` is checked as an extern call of `(c.Ptr, c.Ptr, params) -> ret` with every §2.5 argument form, lowered to `objc_msgSend` cast to that prototype, recorded per send as `OAK-B0122` (the admission `c.fn_at` uses), arm64-only with an `#error` guard elsewhere; `stdlib/objc.oak` (`import("objc")`) wraps `objc_getClass`/`sel_registerName`; the module's `framework Foundation` line links the runtime. Executed against Foundation (`NSString` length, `NSNumber` round trip, `NSRange` by value). Metal itself is the consumer's next step: device, library, pipeline, encoder, dispatch, sync are sends of this shape plus `framework Metal`. |
| D6 | a clock | **Fixed** (`feat(ffi): target constants, and the native clock in pure Oak`, `92-ffi.md` §2.11, closes oak #211 and #179): `c.const("CLOCK_MONOTONIC", "<time.h>")` binds the header's constant per target, and `stdlib/timenative.oak` reads `CLOCK_REALTIME`/`CLOCK_MONOTONIC` through `clock_gettime` and `c.out` with nothing linked but the C library — the host-symbol shim is gone, so `rt.now_ns` can retire as a runtime row. History: PR #178 adds `TimeSource` (fixed, simulated, native) to `time`, `timesim` fault injection from the choice tape, and `timenative` host symbols with a POSIX shim; the FFI gap (library externs bind every importer; no out-pointer form for `clock_gettime`) is oak #179. The out-pointer half is closed by `c.out` (D4 row): a boundary-struct `timespec` can be filled in place, `gettimeofday(c.out(tv), c.null())` is executed; what remains is `CLOCK_MONOTONIC`'s host-dependent value (1 on Linux, 6 on Darwin), which needs a target-constant facility or the IO port before `time_source_native()` can leave the shim. |
| D7 | float formatting for text output | **Landed** as the `float` package (#161): shortest and correctly rounded `f64`/`f32` text, Go's `strconv` slow path in Oak, differential-tested against `strconv`; integer text via `append_u64`/`append_i64`/`text_parse_i64` (#151). |
| E1 | C ABI exports from any package | **Fixed** (`feat(ffi): C ABI exports from any package (E1)`): `export("symbol") pub name: (...)` in any package defines the function under that C symbol and lists it in the header with its package (`92-ffi.md` §2.9); symbols are C identifiers, program-unique against every other export and the root's implicit `oak_<name>` (`OAK-F0108`), and only pub non-generic free functions qualify (`OAK-F0109`). The root's implicit exports are unchanged; a dependency's plain `pub` functions no longer leak into the header under internal names. ml can split `tensor/tensor.oak` into `ops/`, `gpt2/`, `mnist/`, `checks/`, `bench/` packages that keep their own exports. |
| E2 | `oak test` linking a native runtime | **Fixed** (`feat(modules): link native libraries and frameworks from oak.mod (E2)`): `link runtime/libmlrt.a` and `framework Metal` in `oak.mod` (`83-modules.md` §4.6) name the module's native inputs; `oak build`, `oak run`, `oak install`, and `oak test` pass them to the C compiler as argv entries in link order (root first, then dependencies by module path), with the objects' bytes in the build-cache identity and the test replay fingerprint. ml's tests can be Oak tests with `Table` targets against `libmlrt.a`, and the Metal tests link on a machine with Metal (`framework Metal` is skipped with a note elsewhere). The `--adapter` manifest stays the pinned determinism assertion for `Sim` targets and composes with `link`. |
| E3 | assertions with values (`expect_eq(got, want)` naming both values) | **Fixed** (`feat(testing): assertions that name both values (E3)`): `assert_eq`/`assert_ne` builtins for fixed-width integers, `f32`/`f64`, and `Bool` print `got <a>, want <b>` at `file:line` before the trap (`85-discipline.md` §5, `OAK-T0601` on mismatched operands); `test_check_eq_*`/`test_check_ne_*` in the testing prelude carry both values into `oak test` output and JSON (`110-testing.md`). Floats print with round-trip precision; the `float` package (D7) remains the shortest-form spelling for text output. |
| E4 | Lean extraction of float code | **First increment (2026-09-11, night)**: `f32`/`f64` extract to Lean's `Float32`/`Float` — literals by bit pattern, `+ - * /`, negation, comparisons, the `round`/`bits`/`saturating`/`trunc` rows, `sqrt`/`abs`/`floor`/`ceil`/`round`/`is_nan`/`is_finite`/`is_infinite` — and `spec/lean/Oak/Stdlib/FloatKernelsExtracted.lean` commits the ml shape (`dot_f32`, `sum_f32`/`sum_f64`, `axpy_f32`, `max_abs_f32`, `widen_mean`, `quantize_u8`) with a drift test (`95-extraction.md` §2–§5). Lean's `Float` is opaque to the kernel, so theorems about extracted float code are stated against `Oak.Floats`; `fma`, `copysign`, `min`/`max`, `round_even`, `total_order`, the `checked` float rows, and `f16`/`bf16`/`f8` fail closed. |
10. Codegen: a span index inside a ternary that is a record literal's field
    value (`error: slot >= ring[0].files ? { a } | { b }`) emits raw
    `ring[0]` in C instead of the span accessor; binding the value to a
    local first avoids it (met in `stdlib/ionative.oak`, 2026-09-12, and
    again as a span read inside a call argument in a record literal field,
    `Instant { nanos: f(x, source[0].wall) }`, in `stdlib/timesim.oak`).
    The interpreter is unaffected; only the runner's and the e2e tests'
    C builds catch it, which argues for a codegen test that emits every
    stdlib package once.
11. Codegen: a `?` match with a block arm that itself contains a match
    (`r ? | .Ok(i) => false | .Err(e) => { e ? | .Overflowed => true | _ =>
    false }`) emits an empty `/* match expression */` placeholder in C when
    it is a binding's initializer; the same match as a function's tail
    lowers fine, so a small helper function avoids it (met in
    `compiler/e2e_time_interval_test.go`, 2026-09-12). The interpreter
    handles both positions.
