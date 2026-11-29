# adt-patterns-records: ADTs, pattern matching, records, representations, derive, metadata

Reviewer `adt-patterns-records`. Snapshot `6152059b` (`$OAK`); head `40d236d3` (`$OAK_HEAD`).
Every reproduction below was run with both compilers on darwin/arm64 with the default (C) lane unless
`--native` is stated. "Head: reproduces" means the same output with `$OAK_HEAD`.
Probe sources are in `probes/adt-patterns-records/p/<name>.oak`
(names in parentheses below), module probes under `.../adt-patterns-records/mods/` and `.../adt-patterns-records/i91/`.
Run shape: `$OAK build -o out p/<name>.oak && ./out; echo $?`.

## 1. Scope covered

**Read in full:** `docs/spec/30-adts-patterns.md`, `35-pattern-analysis.md`, `40-records.md`,
`45-representations.md`, `80-metadata.md`; `83-modules.md` §6.2, §6.6; `92-ffi.md` §2.6; `50-borrowing.md` §8d;
`20-types.md` §9; the STATUS and STABILITY rows for these features; `typechecker/pattern_analysis.go` (all);
`typechecker/typechecker.go` 3940–4200 (match, patterns) and 5281–5441 (ADT declarations); `typechecker/gadt.go`
117–207; `parser/parser.go` 2250–2300 and 4243–4590; `codegen/codegen.go` 1281–1558 and 3743–3952 (all match
emitters); `codegen/mono.go` 160–372 (type emission order); `discipline.LowerableMatchShape`;
`evaluator/evaluator.go` 1124–1196; `compiler/derive.go` 1–560; `compiler/optir_aggregate.go` arm planning;
the pattern-analysis part of the PR #745 diff; issues #91, #80, #174, #50 with comments. Legacy documents
skimmed only.

**Ran:** about 140 probe programs through `oak build`, `vet`, `test`, `prove`, `repl`, plus two-package module
probes for `pub(opaque)` and cross-package payloads. 36 of them are exhaustiveness/redundancy probes
(`e01`–`e34`, `u1`–`u5`, `g1`, `g2`, `mods/xpkg`).

**Not covered:** the Wasm emitter and the RV64 lane for matches; Lean extraction of nested patterns
(`codegen/lean/adt.go`); `oak build --header` output (spec read only); `derive.reserved_zero` and the
`derive.test_*` generators beyond the #91 reproduction; the JSON codec as a tag consumer; the Lean layout proofs.
No Go tests were run.

## 2. What is solid (checked)

- One-level ADT matching in value-returning functions and in statement position: construction, tag dispatch,
  payload binding, record payloads, field / array-element / view / span-element scrutinees, call scrutinees
  hoisted once (`t0`, `b6`, `b7`, `v1` `total`, `w3`, `w4`).
- Coverage analysis for one-level patterns and for nested patterns whose payload type is a plain name or a type
  parameter: missing constructor, `.Some(false)`, Bool, open scalar domains (all 256 `u8` literals are still
  non-exhaustive, as specified), strings, GADT reachability, narrowed re-match (T0203), duplicate arms (T0202),
  no T0201 cascade after an invalid arm, cross-package qualified payload types
  (`e01`–`e05`, `e14`–`e19`, `e31`, `e33`, `e34`, `g1`, `g2`, `mods/xpkg`).
- Falling off a guarded chain is `__builtin_trap()`: fail-stop, not undefined behavior (`u4`).
- Nominal identity of non-empty structs (`r1`); record literal checks (`r9a`–`r9c`); nested field mutation and
  by-value passing (`r17`); zero-initialized storage is the first variant (`r18`); shape-constrained generics in
  the `fn [T: Shape] name(...)` dialect (`r2`).
- `struct(packed)`, `struct(align: N)`, `struct(no_padding)`, `size_of` / `align_of` / `offset_of` /
  `static_assert` on records and ADTs give the specified numbers (`r5`, `r12`); a false `no_padding` claim is an
  Oak diagnostic with a good message (`r5c`).
- The ADT C shape of `92-ffi.md` §2.6 holds: `u32` tag at 0, payload at the strictest alignment; a payload-free
  ADT is 4 bytes; `Small: S: u8 | N` is 8; `Big: L: u64 | M: u8` is 16 (`r12`).
- Built-in `==` on records with padding, nested ADTs and floats (NaN differs from itself, `+0.0 == -0.0`)
  (`d1`, `d2`, `d7`). `derive.equal` / `hash` / `compare` over unsigned members, nested ADTs and generic record
  instantiations (`d1`, `d4`); `derive.compare` with signed fields (`d10`); `derive.format` including `i64`
  minimum, `u64` maximum and a too-small buffer returning `Err` (`d9`, `d11`).
- Typed field tags: unknown namespace, wrong value type and unknown schema field are errors (`m3`, `m3b`, `m3c`).
- `pub(opaque)`: literal, field read, variant construction and variant match are rejected outside the package
  (`OAK-M0110`).
- `oak prove` decides the native pattern model `spec/oak/patterns.oak`: 15 theorems in 0.43 s.

## 3. Findings

### F1. The C lane ignores nested payload patterns: the wrong arm runs silently
**critical · CONFIRMED · head: reproduces**

A match arm such as `.Some(true)` or `.Some(.None)` is lowered to a test of the outer tag only. The spec's own
example (`35-pattern-analysis.md` §2) is miscompiled. The checker accepts and analyses these patterns
correctly; the interpreter evaluates them correctly (`evaluator/evaluator.go:1176`); the native lane refuses
them and hands the function to the C lane (`native backend: g left to the C backend (the payload pattern 0)`).

```oak
Opt[T]: type =
  | Some: T
  | None

f: (w: Opt[Bool]): i32 {
  r: i32 = w ?
    | .Some(true) -> 1
    | .Some(false) -> 2
    | .None -> 3
  r
}

main: (): i32 {
  b: Opt[Bool] = .Some(false)
  f(b)
}
```
`n4`: exit 1, expected 2. `n3` (statement position, also `.Some(0)` before `.Some(n)`): exit 120, expected 128.
`n2` (`Opt[Opt[Bool]]`, four arms): exit 90, expected 210. Emitted C:
```c
if ( w.tag == oak_Opt_Opt_Bool_tag_Some ) { r = 1; }
else if ( w.tag == oak_Opt_Opt_Bool_tag_Some ) { r = 2; }
else if ( w.tag == oak_Opt_Opt_Bool_tag_Some ) { r = 3; }
```
Cause: `codegen/codegen.go:1502-1536` (`emitMatchStatement`) and `:1351-1388` (`emitMatchReturn`) guard a
`VariantPattern` on `.tag` alone and look at the payload only when it is a `BindingPattern` (`:1519`, `:1373`).
`discipline.LowerableMatchShape` (`discipline/discipline.go:369-381`) says "nested patterns fail closed", but
it is consulted only for return position (`codegen/codegen.go:3133`); there the match falls into
`emitMatchExpressionInline`, which writes `/* match expression */` (`:3918`) and the build dies in the C
compiler (`n1`, `e06`). Nested bindings (`.Some(.Some(n))`) are a C error, `use of undeclared identifier 'n'`
(`n5`). The repository's own tests use nested patterns only over single-variant payload types
(`compiler/e2e_stdlib_bytes_package_test.go:43`), where dropping the inner test is harmless, so nothing fails.

Why it matters: silent wrong-arm execution from type-correct code in a construct STABILITY.md marks frozen.

### F2. A `()` function whose body ends in a match runs more than one arm, or traps
**critical · CONFIRMED · head: reproduces**

```oak
// unit function ending in a match with a wildcard arm (literal patterns)
bump: (n: u32, out: [*]i32): () {
  n ?
    | 0 => { out[0] = out[0] + 1 }
    | 1 => { out[0] = out[0] + 10 }
    | _ => { out[0] = out[0] + 100 }
}

main: (): i32 {
  acc: [1]i32 = [0]
  bump(u32(0), span(&acc))
  // expected 1
  acc[0]
}
```
`w2`: exit 101, expected 1. Emitted C:
```c
if ( n == 0 ) { oak_span_store_i32( out, 0, ... + 1 ); }
if ( n == 1 ) { oak_span_store_i32( out, 0, ... + 10 ); }
oak_span_store_i32( out, 0, ... + 100 );
```
Variants: `w5` (declaration form, arms are plain calls): exit 105, expected 5. `w6` (the arm reassigns the
identifier scrutinee): all three arms run, exit 70, expected 42. `w1` (ADT, every arm tag-guarded, no wildcard):
the correct program dies with SIGTRAP (exit 133), expected 14. With `--native` the same sources give 14 and 1,
and the native lane reports `asm unit bump: proven equal to its Oak body`.

Cause: `emitMatchReturn` (`codegen/codegen.go:1339-1398`) emits each arm as a free-standing `if` and relies on
the arm returning; in a unit function `emitMatchArmReturn` (`:1402-1419`) emits statements that do not
return, so control continues into the later arms and into the trailing `__builtin_trap()` (`:1397`). The same
match followed by any other statement takes the `else if` path and is correct (`w3`).

Why it matters: this is the shape issue #50 asks for (statement arms for state machines). The default lane and
the validated lane disagree on ordinary code.

### F3. A non-exhaustive match is accepted when a nested pattern sits under a payload spelled as a type application
**critical · CONFIRMED · head: reproduces · fixed by draft PR #745**

```oak
Box[T]: type =
  | Put: T
  | Nil

Envelope[T]: type =
  | Wrap: Box[Bool]
  | Other: T

f: (e: Envelope[i32]): i32 {
  r: i32 = 0
  e ?
    | .Wrap(.Put(true)) -> { r = 1 }
  r
}

main: (): i32 {
  a: Envelope[i32] = .Wrap(.Nil)
  f(a) + 40
}
```
`u5`: `oak vet` prints `no recorded assumptions`; the build succeeds; exit 41. Three cases are uncovered
(`.Wrap(.Put(false))`, `.Wrap(.Nil)`, `.Other(_)`). At run time a missing nested case takes the first arm with
that outer tag (F1), and a missing top-level constructor traps (`u4`, `.Other(5)`: exit 133). The interpreter
raises `non-exhaustive pattern match`.

Cause: coverage computes the payload type from the variant's stored spelling:
`typechecker/pattern_analysis.go:99` calls `instantiateStoredType(variant.Payload, bindings)`, and
`typechecker/gadt.go:130-132` parses the string `"Box[Bool]"` as one identifier, which the unknown-name fallback
turns into an ADT named `Box[Bool]`. The nested `.Put` is not found, `applyCoverage` returns `valid=false`,
`analyzeMatch` sets `Reliable=false` (`:357-361`) and `emitMatchAnalysisDiagnostics` skips T0201 (`:407`).
Pattern checking uses the checked payload type (`typechecker.go:4166`, `gadt.go:197-207`) and reports nothing,
so the "malformed pattern owns the diagnostic" assumption is false. PR #745 replaces line 99 with
`instantiatedVariantPayload`, and its test asserts the witness `.Wrap(.Put(false))`.

Answer to "what does #745 fix today": three things of different weight.
1. This hole: a soundness bug today.
2. A catch-all after complete finite coverage is not reported redundant (`e07`: no warning from `oak vet`): a
   missed warning only (F19).
3. Uninhabited spaces: an ADT cannot be declared empty (`typechecker.go:5437`), so this is reachable only
   through GADT index contradictions and yields at most a spurious T0201 for a constructor nobody can build.

The PR is a draft with 24 commits and 26 changed files, of which six concern patterns. It also adds a 1024-node type
budget whose overflow is a new rejection; that limit becomes part of the compatibility surface.

### F4. Type declarations are order-dependent; a forward reference to a record resolves to a phantom ADT (generalizes #91)
**high · CONFIRMED · head: reproduces**

```oak
TwoCmd: type = TTick: WakeArg | TStop
WakeArg: type = struct { arg: u16, delta: u8 }

main: (): i32 {
  c: TwoCmd = .TTick(WakeArg { arg: 1, delta: 2 })
  c ?
    | .TTick(w) -> 7
    | .TStop -> 0
}
```
`f1`: `error[OAK-T1101]: 5:30: variant TTick payload: expected WakeArg, got WakeArg`. No `derive`, one file.
`f2` (a record field naming a record declared later): `record literal: field inner expects Inner, got Inner`.
`f4`: `index expression not supported for type: WakeArg` on `w.delta`.

Issue #91 itself reproduces at both commits (`i91/a`, `oak test .`), and so does the single-file variant with
the record declared after the sum type (`i91/c`); declaring the record first passes (`i91/b`). So #91 is not
about derived helpers or multiple files. Cause: `typechecker.go:5399-5409` resolves payload types while
declarations are visited in source order, and an undeclared name falls back to an ADT (known decision b). In a
multi-file package the order is the file-name order, which the user cannot control except by renaming files.

### F5. Tagged unions are emitted without dependency order; common compositions fail in the C compiler
**high · CONFIRMED · head: reproduces**

```oak
import(std)

inner: (r: Option[Result[i32, i32]]): i32 = r ?
  | .Some(o) -> 1
  | .None -> 0

main: (): i32 {
  v: Option[Result[i32, i32]] = .Some(.Ok(41))
  inner(v)
}
```
`o4`: `program.c:2667:9: error: unknown type name 'oak_Result_i32_i32'`, and the prototype is emitted as
`oak_inner( void r )`. `Result[Option[i32], i32]` builds (`o2`) only because `Option_i32` sorts before
`Result_...`. `Opt[Opt[i32]]` fails while `Opt[Opt[Bool]]` builds (`o1`, `n2`). Non-generic ADTs declared in use
order fail the same way (`o5`, `f3`). A non-generic ADT with a generic-instantiation payload always fails
(`u1`). A generic ADT whose payload applies another generic to its own parameter emits the parameter
unsubstituted, `oak_T Put;` (`u2`).

Cause: `emitTypesInDependencyOrder` (`codegen/mono.go:188`) runs records to a fixpoint but emits unions in list
order (`:258-263`): declared unions in source order, then instantiations in name order.

### F6. Three specified pattern forms pass the checker and fail in the C compiler
**high · CONFIRMED · head: reproduces**

| Form (`30-adts-patterns.md` §4) | Probe | Result |
|---|---|---|
| top-level binding `k -> k + 1` | `b1`, `e21` | `error: use of undeclared identifier 'k'` |
| top-level binding over an ADT `other -> 7` | `b2`, `b3` | `return ( /* match expression */ )` |
| string literal `"a" -> 1` | `b4` | `invalid operands to binary expression ('string' and 'string')` |
| value-position ADT match with a nested pattern | `n1`, `e06` | `return ( /* match expression */ )` |

The standard library uses none of these forms, which is why CI is green.

### F7. Recursive types: a compiler crash, or a C error; no checker diagnostic and no indirection type
**high · CONFIRMED · head: reproduces**

```oak
import(std)
Node: type = struct { value: i32, next: Option[Node] }
main: (): i32 {
  n: Node = Node { value: 1, next: .None }
  n.value
}
```
`r8b`: `runtime: goroutine stack exceeds 1000000000-byte limit`, exit 2; unbounded recursion between
`captureTypes.spelling` and `captureTypes.plainBody` (`compiler/closures.go:118`, `:232`). Direct recursion
`struct { next: Node }` gives `OAK_UNSUPPORTED_RECORD_LAYOUT(oak_Node);` as a C error (`r8`), and
`List: type = Cons: List | Nil` gives `must use 'struct' tag to refer to type 'oak_List'` (`r8c`). Recursive
data (expression trees, lists) cannot be written as ADTs in 1.0 as it stands.

### F8. Record composition `A & { ... }` produces a tag-only type
**high · CONFIRMED · head: reproduces**

```oak
Point2: type = struct { x: i32, y: i32 }
Point3: type = Point2 & { z: i32 }

main: (): i32 {
  p: Point3 = Point3 { x: 1, y: 2, z: 3 }
  p.x + p.y + p.z
}
```
`r3`: the checker accepts; the emitted type is `typedef struct oak_Point3 { u32 tag; } oak_Point3;` and the
build fails with `field designator 'x' does not refer to any field in type 'oak_Point3'`. Same with a shape
base (`r3b`, the form in `examples/record_composition.oak`). `size_of[Point3]()` is refused as an anonymous
shape (`r19`), so no wrong size escapes. STATUS says "partial"; `40-records.md` §10 reads as normative and
STABILITY marks records frozen.

### F9. Built-in `==` disagrees with its specification in two places
**high · CONFIRMED · head: reproduces**

- A record with a fixed-array field (`A: type = struct { buf: [4]u8, n: u32 }`, `x == y`): the equality helper is
  emitted inside a function body, `error: function definition is not allowed here` (`d5b`).
  `30-adts-patterns.md` §14 admits fixed arrays of integers.
- A generic ADT instantiation (`a: Opt[i32]`, `a == b`): §14 says refused with `OAK-T0601`; the checker accepts
  and the C compiler rejects `a == b` on structs (`d6`).

### F10. `derive.hash` fails for any signed member; derive covers less than `==`; the hash is weak and unspecified
**medium (high for derive users) · CONFIRMED · head: reproduces**

```oak
S: type = struct { x: i32, y: i64 }
s_hash: (v: S): u64 = derive.hash
main: (): i32 = 42
```
`q3` (and `d3`, which also calls it): `error[OAK-T0000]: __derive_hash_S:0:6: cannot widen i32 to u64 ...` and
`error[OAK-T1001]: __derive_hash_S:0:8: undefined variable: u64`. `hashTerm` emits `u64(value)` for every
primitive (`compiler/derive.go:442`), which is not a legal conversion from a signed type. §6.6 promises
"fixed-width integers".

Coverage: `derivePrimitives` (`compiler/derive.go:53-57`) has no `u128`, floats, strings or fixed arrays, so
`derive.equal` rejects records that `30-adts-patterns.md` §14 admits for `==` (`d2b`, `d5`, `d8`). `derive.compare` finds `Ordering` by name
and shape (`:487`), choosing the lexicographically smallest mangled name when several exist; the standard
library exports no `Ordering`. Hash quality: an integer hashes to itself, a payload variant to
`payload ^ salt` (`:424`), a unit variant to its index plus one, so `K: A: u32 | B: u32` collides for every
`x ^ y == salt_A ^ salt_B`. The format of `derive.format` is given by two examples only.

### F11. `pub(opaque)` has four holes (a fifth is fixed at head)
**medium · CONFIRMED · head: reproduces, except field write**

Package `geom` declares `pub(opaque) Point: type = struct { x: i32, y: i32 }` and
`pub make: (x: i32, y: i32): Point`. From `main`:

| Operation outside the package | Snapshot | Head |
|---|---|---|
| `p.x = 7` | accepted, runs (`mods/write`) | rejected `OAK-M0110` (fixed by `2c9142b8`) |
| `p == q` | accepted (`mods/eq`) | accepted |
| `p: geom.Point` with no initializer, then `geom.px(p)` | accepted (`mods/zero`) | accepted |
| `static_assert(offset_of[geom.Point](y) == u32(4))` | accepted (`mods/layout`) | accepted |
| `P3: type = geom.Point & { z: i32 }`, `P3 { x: 1, y: 2, z: 3 }` | checker accepts, C fails (`mods/compose`) | same |

§6.2 says an opaque value is "compared only through the package's exported functions" and that the
representation "is not public ABI: changing it is a patch change". `offset_of` names a hidden field, and the
zero value forges a value the package's only constructor never produced.

### F12. Empty structs lose nominal identity and cannot be emitted
**medium · CONFIRMED · head: reproduces**

```oak
EmptyA: type = struct {}
EmptyB: type = struct {}
take: (a: EmptyA): i32 = 3
main: (): i32 {
  a: EmptyA = EmptyA {}
  b: EmptyB = EmptyB {}
  take(b)
}
```
`r11`: `oak vet` reports no error for `take(b)`; the build then fails on
`OAK_UNSUPPORTED_RECORD_LAYOUT(oak_EmptyA);`. `40-records.md` §11 promises nominally distinct empty marker
types. `typechecker/empty_nominal_identity_test.go` pins `RecordType` equality, not what the parser and checker
build for `struct {}`.

### F13. Named shapes are storable value types with a layout, and the checker lets them interchange
**medium · CONFIRMED · head: reproduces**

```oak
A: type = { x: u8, y: u32 }
B: type = { y: u32, x: u8 }

get_y: (b: B): u32 = b.y

main: (): i32 {
  a: A = A { x: 1, y: 7 }
  b: B = a
  (get_y(a) == u32(7) && b.x == u8(1)) ? 42 | 1
}
```
`s1`: checker accepts; C fails with `initializing 'oak_B' with an expression of incompatible type 'oak_A'`.
Struct-to-shape assignment fails the same way (`s2`). `size_of[A]() == 8` and `[2]A` work (`s3`), although
`40-records.md` §1 and §5 say a shape implies no layout. C's nominal structs turn this into a build failure
rather than a layout confusion.

### F14. Phantom scalar types from the spec cannot hold a value
**medium · CONFIRMED · head: reproduces**

`Id[T]: type = u64` and `UserId: type = Id[User]` (`20-types.md` §9, `80-metadata.md` §1) and
`Meters: type = u32` are accepted, but `UserId(5)` is `undefined variable: UserId`, a `u64` is not assignable
(`expected type UserId, got u64`), a `Meters` is not assignable to `u32`, and `a + b` on `Meters` is refused
(`m9`, `m1`, `m6`). Phantom parameters on generic structs work (`m2`: `expected Tagged_A, got Tagged_B`).

### F15. ADT declarations accept three forms with no working meaning
**medium · CONFIRMED · head: reproduces**

- `| Less: i8 = 9` parses, and `.Less` without a payload is still `requires a payload of type i8` (`r13`). The
  spec's own example `= -1` does not parse (`q1`).
- `| Less := 9` builds a declaration the C compiler rejects, `use of 'oak_Comparison' with tag type that does
  not match previous declaration` (`r14`).
- `| Ok: 200 | NotFound: 404`, the legacy literal tag that §3 and §11 say is gone, is accepted and runs
  (`r15`; `parser/parser.go:2262-2264`).

### F16. Two undocumented pattern spellings
**medium (freeze) · CONFIRMED · head: reproduces**

A bare capitalized identifier is a variant pattern, so `| Circle(r) -> r | Empty -> 7` is accepted (`e12`,
`parser/parser.go:4508-4511`); it is not in §4, and it means a binding can never be capitalized. Arms accept
both `->` and `=>` (`parser/parser.go:4388`); head's comment calls `=>` canonical, and the repository's tests
use both.

### F17. Several failures in this area surface as C compiler errors
**medium · CONFIRMED · head: reproduces**

A false `static_assert` is `'oak_static_assert_0' declared as an array with a negative size` in `program.c`
(`r5b`). Together with F5–F9, F12 and F13, a user sees a temporary C file path instead of an Oak position.
PR #826 may wrap these; not verified.

### F18. Diagnostic defects
**low · CONFIRMED · head: reproduces (build/vet checked at head)**

- `oak build` prints no warnings; `OAK-T0202` and `OAK-T0203` appear only under `oak vet` (`e08`: 0 and 2).
- Redundancy warnings on literal arms carry no position (`e08`).
- T0201 is printed twice for a function that is also inlined, the second as `inline:f:1:5:33` (`e02`).
- File parse errors contain `unknown REPL command: XY (valid: exit, quit, ...)` (`q2`, `q1`).
- A refused conversion adds a second error, `undefined variable: u64` (`q3`).
- Pattern literal fit, unknown record field and tag errors all use `OAK-T0000`.
- Negative literal patterns fail with `expected next token to be 'IDENTITY', received INT` (`e22`).

### F19. A catch-all after complete finite coverage is not reported
**low · CONFIRMED · fixed by draft PR #745**
`e07`: `.Some(n)`, `.None`, `_` and `true`, `false`, `_` produce no warning.

### F20. Constructors leave inactive payload bytes and padding uninitialized
**low · SUSPECTED**
The emitted constructor is `oak_Wrap res; res.tag = ...; return res;` (`out/u1.c`), and a `zeroInit` switch
exists (`codegen/codegen.go:1050`, `:1073`). Safe Oak cannot read those bytes (`view_as` requires one scalar
type, `50-borrowing.md` §8d), but a C consumer of an exported union can. Confirm by dumping an exported
union's bytes from C after a payload-free constructor.

### Status of the four issues

| Issue | Snapshot | Head | Notes |
|---|---|---|---|
| #91 | reproduces | reproduces | high; minimal form is F4 (`f1`), no derive needed |
| #80 | not reproducible | not reproducible | span and local-copy variants pass (`i80`, `i80b`); no test names the issue |
| #174 | not reproducible | not reproducible | all three shapes pass (`i174`, `i174b`); no test names the issue |
| #50 | original example works (`i50`) | same | brace-less `c ? x = u32(1) \| x = u32(2)` is a parse error by design (`i50b`); the statement-arm use case is hit by F2 |

## 4. Freeze risks

1. **STABILITY.md marks match expressions, sum types and records "frozen"** while F1–F9 hold. Recommendation:
   no freeze label on these rows until the P0 items below land.
2. **ADT layout.** `92-ffi.md` §2.6 says a declared union "has exactly one C representation";
   `30-adts-patterns.md` §10 says the ADT "does not prescribe one fixed ABI" and a pass may pick a smaller
   one. Layout builtins make the layout observable for every ADT, so users can and will rely on it.
   Recommendation: freeze the single representation, state that variant declaration order is the tag and
   therefore ABI, delete §10's latitude, and add explicit discriminants later as a compatible extension.
3. **Record versus shape.** As implemented, `{ ... }` is a storable type with natural layout and structural
   identity. Recommendation: for 1.0 admit named shapes only in constraint positions; storing one is an error.
   That can be relaxed later; the reverse cannot.
4. **Pattern grammar.** Decide `=>` versus `->`, and whether bare capitalized patterns exist. Recommendation:
   `=>` only and `.Case` only, with `oak fmt` rewriting the others before the freeze.
5. **Arms are expressions, a block is an expression** (#50). Recommendation: freeze exactly that, document that
   an assignment arm needs braces, improve the parse error, close #50.
6. **Variant declaration forms** `Name: literal`, `Name: T = default`, `Name := literal` (F15).
   Recommendation: reject all three in 1.0.
7. **Open integer domains.** Listing every `u8` value is non-exhaustive by spec. Keeping this is safe:
   accepting finite integer coverage later only admits more programs.
8. **`Name: type = Primitive`** (F14). Recommendation: reject in 1.0 unless a newtype with an explicit
   constructor is implemented; either later meaning stays compatible with rejection.
9. **Zero value of every type**, opaque types included (F11). This is a language-wide default that cannot be
   withdrawn after 1.0.
10. **Derive.** Hash values, the `derive.format` text and the `Ordering` lookup by name become observable.
    Recommendation: specify the format grammar, declare hash values unstable across releases, export
    `Ordering` from the standard library and resolve it by identity.
11. **`OAK-T0000`** on stable-looking errors: codes are part of the diagnostics surface.
12. **The 1024-node pattern type budget** in PR #745.

## 5. Gaps against a 1.0 user's expectations

| Gap | Evidence | Addable after 1.0? |
|---|---|---|
| Or-patterns, guards, ranges, as-bindings | `e23`–`e26` parse errors | yes |
| Negative integer literal patterns | `e22` | yes, but signed matches are crippled without them; P1 |
| Record or tuple destructuring in patterns and declarations | `e27`, `v2`, `v3` | yes |
| Float and char literal patterns | parser has INT, STRING, Bool only | yes |
| Field defaults | `r6` parse error; §9 says "if supported" | yes |
| Record update syntax | `r7` | yes |
| Recursive data types | F7 | yes, once an indirection type exists; the diagnostic is needed now |
| Variant attributes, `@` syntax, backtick tags | `m4`, `m5` parse errors | yes |
| Representation polymorphism (chapter 45) | `RepresentationRegistry` is referenced only in `semir/representations.go` and its test; no surface syntax; no STABILITY row | yes; mark the chapter direction |
| `derive` over floats, strings, `u128`, arrays | F10 | yes |
| Oak-level `static_assert` evaluation | F17 | yes |

Metadata (question 7): typed field tags are implemented and checked, on record fields only. Phantom parameters
work on generic records and ADTs. Everything else in chapter 80 is unimplemented. Keep §1 (phantom parameters)
and `40-records.md` §12 (typed tags); mark the rest of chapter 80 direction.

## 6. Debt and maintainability

- Four C match emitters with different rules (`emitMatchReturn`, `emitMatchStatement`,
  `emitMatchExpressionInline`, `emitBoolMatchReturn`), plus the hoist in `lowering/`. `emitMatchExpression`,
  `emitADTMatch` and `emitScalarMatch` (`codegen/codegen.go:3767-3899`) have no callers.
- Two payload-type authorities in the checker: the stored spelling string (`object.ADTVariantDef.Payload`) and
  `adtPayloadTypes`. F3 is the two disagreeing.
- `checkPattern`'s literal-tag narrowing (`typechecker.go:4177-4189`) is dead: nothing in the checker assigns
  `ADTVariantDef.Literal`.
- Records are parsed as an ADT with one variant holding a record literal (`typechecker.go:5288-5317`);
  composition and empty structs fall through the cracks of that encoding (F8, F12).
- No test compares arm selection across the interpreter, the C lane and the native lane; the nested patterns in
  executed tests only cover single-variant payloads.
- STATUS gives "Pattern redundancy / reachable-state analysis" a refinement mark. The refinement
  (`Oak.PatternAnalysisRefinement`) relates two Lean models; the Go analyzer has F3.
- Legacy `ADT_AND_PATTERN_MATCHING.md`, `TAGGING_AND_LABELING.md`, `tags_and_phantoms.md`,
  `INTRUSIVE_STRUCTURES.md` were last touched 2025-12 and describe syntax the parser now rejects (backtick
  tags, `= -1` defaults).
- Tracked Mach-O executables at the repository root: `variants`, `main`, `repro`, `repro2`, `repro3`.
- `40-records.md` §3 shows `fn length2[T: XY](value: T): f32`, which does not parse (`q2`); §7 says packed structs are
  frozen while STABILITY says stabilizing.

### What a native replacement for the Lean models needs here

The Lean models in this area (`Exhaustiveness`, `PatternAnalysis`, `PatternAnalysisRefinement`, `ADTSemantics`,
`Monomorphization`, `RecordLayout`, `LayoutSpec`, `RecordShape`, `RepresentationPolymorphism`,
`PhantomRepresentation`, `FieldTags`) already have Oak restatements for patterns, ADTs, monomorphization,
shapes, sums and layout under `spec/oak/`, and they decide quickly. None of them would have caught F1–F3: they
state laws over a flat universe of eight cases, and the bugs sit between the model and the Go code.

1. Extend `spec/oak/patterns.oak` from flat bitsets to nested constructor patterns over a small closed
   universe, with a reference `first_match` and usefulness written in Oak and decided by `oak prove`. That
   replaces `PatternAnalysisRefinement`.
2. Bind the implementation to it by checking, not by proving Go: the checker emits a per-match coverage
   certificate (decision tree, one witness per useful arm, the missing witnesses) and an independent checker
   validates it, the way native verdicts are validated.
3. Lower matches once, to a decision tree in the shared IR, so the native lane's per-body validation covers
   nested patterns and the C lane consumes the same form. Today a nested pattern sends the function to the
   unvalidated lane, which is the lane that is wrong.
4. Evaluate `static_assert` and the layout builtins in Oak from `semir` layouts. `40-records.md` §6b makes the
   C compiler "the authority on the numbers"; a native toolchain (`--link oak`) has no such authority.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
|---|---|---|---|---|---|---|
| APR-1 | Chain arms in `emitMatchReturn` for unit functions | F2 | `w1`, `w2`, `w5`, `w6` exit 14, 1, 5, 42 on the C lane; new `TestE2EUnitFunctionMatchArms` runs them on C and native | S | P0 | |
| APR-2 | Lower nested variant and literal payload patterns, nested bindings, top-level bindings and string literals in the C lane | F1, F6 | `n2`–`n5`, `b1`–`b4`, `e21` give 210, 128, 2, 41, 5, 7, 3, 123, 5; no emitted C contains `/* match expression */` | M | P0 | APR-7 for `n5` |
| APR-3 | Until APR-2 lands, refuse unsupported pattern shapes with an Oak diagnostic | F1 is silent | every probe in APR-2 either runs correctly or fails with an `OAK-` code and source position; none reaches cc | S | P0 | |
| APR-4 | Land the payload-type fix from #745 alone, and fail closed when coverage is unreliable without a reported error | F3 | `u4`, `u5` report T0201 with `.Wrap(.Put(false))`; a checker assertion turns "unreliable and no error" into an error | S | P0 | |
| APR-5 | Match differential test: random closed ADT universes and arm lists, all values enumerated | F1–F3 had no test | analyzer verdict equals brute force via `evaluator.matchesPattern`; C, native and interpreter select the same arm; 10k cases under 60 s | M | P0 | APR-1, APR-2 |
| APR-6 | Resolve type declarations in two passes; an undeclared payload or field type is an error | F4, #91 | `f1`, `f2`, `f4`, `i91/a`, `i91/c` build and run; a misspelled payload type is `OAK-T1002` | M | P0 | decision (b) |
| APR-7 | Order union emission by payload dependency and substitute parameters in nested applications | F5 | `o1`, `o4`, `o5`, `f3`, `u1`, `u2` build and run | S | P0 | |
| APR-8 | Diagnose by-value recursive types in the checker; fix the `captureTypes` recursion | F7 | `r8`, `r8b`, `r8c` fail with one Oak diagnostic naming the cycle; no crash, no C error | S | P0 | |
| APR-9 | Record composition: implement for structs or reject in the checker | F8 | `r3` exits 6, or fails with an Oak diagnostic; `examples/record_composition.oak` builds or is removed | M | P0 | maintainer decision |
| APR-10 | `==`: emit array equality helpers at file scope; refuse or implement generic instantiations | F9 | `d5b` exits 42; `d6` exits 42 or reports `OAK-T0601` | S | P0 | |
| APR-11 | Close the opaque-type holes | F11 | `mods/eq`, `mods/zero`, `mods/layout`, `mods/compose` each report `OAK-M0110` | M | P0 | maintainer decision on zero values |
| APR-12 | Settle and enforce pattern and variant grammar | F15, F16 | one arrow, one variant-pattern spelling, the three variant forms rejected; `oak fmt` migrates; spec §4 lists exactly what parses | S | P0 | maintainer decision |
| APR-13 | Empty structs: nominal identity and emission | F12 | `r11` reports T1101 for `take(b)`; with `take(a)` it exits 3 | S | P0 | |
| APR-14 | Shapes as value types: reject storage, or define conversion | F13 | `s1`, `s2` fail in the checker, or run and exit 42 | S | P0 | maintainer decision |
| APR-15 | Reconcile `30` §10 with `92-ffi` §2.6; correct STABILITY and STATUS rows; mark chapter 45 and most of chapter 80 direction | freeze risks 1, 2 | the two chapters agree; `compiler/status_inventory_test.go` updated | S | P0 | |
| APR-16 | `derive.hash` for signed members; `Ordering` in std; hash stability statement; format grammar | F10 | `d3` builds and hashes equal records equally; §6.6 specifies the grammar and says hash values are not stable | S | P1 | |
| APR-17 | `Name: type = Primitive`: reject or implement newtype construction | F14 | `m9` either builds with a documented constructor or the declaration is an error | S | P1 | maintainer decision |
| APR-18 | Evaluate `static_assert` in Oak | F17, native builds | `r5b` fails with an Oak diagnostic showing both values; passes without invoking cc | M | P1 | |
| APR-19 | Diagnostics: warnings in `oak build`, positions on literal arms, duplicate T0201, REPL text, coded errors, negative-literal message | F18 | `e08` shows two positioned warnings under `oak build`; `e02` shows one T0201 | S | P1 | |
| APR-20 | Negative integer literal patterns | gap | `e22` exits 1 | S | P1 | |
| APR-21 | Close #80 and #174 with named regression tests; close #50 with the spec sentence; delete dead emitters and the literal-tag path; remove tracked binaries; retire the four legacy documents | debt | tests `TestIssue80...`, `TestIssue174...` exist; `git ls-files` shows no Mach-O at the root | S | P1 | |
| APR-22 | Native nested-pattern model and coverage certificates | verification direction | `oak prove spec/oak/patterns.oak` decides nested-pattern laws; `oak vet` validates a certificate per match | L | P1 | APR-5 |
| APR-23 | One shared match lowering in the IR; native lane accepts nested patterns | verification direction | `--verified` builds `n2`; C emitters for matches reduced to one | L | P1 | APR-2 |
| APR-24 | Zero-initialize ADT constructors | F20 | bytes of an exported payload-free variant are zero from C | S | P2 | |
| APR-25 | Or-patterns, guards, ranges, destructuring, field defaults, record update | gaps | per-feature spec and tests | L | P2 | |

## 8. Open questions for the maintainer

1. Do nested patterns stay in 1.0? Recommended: yes; they are in the core algebra and the standard library's
   tests already use them. Fix the lowering (APR-2).
2. #50: is "an arm is an expression, a block is an expression" the final design? Recommended: yes; close it.
3. Is the ADT layout frozen as `92-ffi.md` §2.6 for all ADTs, with declaration order as ABI? Recommended: yes.
4. Are named shapes storable? Recommended: no in 1.0.
5. May code outside a package create the zero value of an opaque type? Recommended: no; an uninitialized
   declaration of a foreign opaque type is an error. If the answer is yes, say so in §6.2, as Go does.
6. Record composition in 1.0? Recommended: reject it in the checker and keep the chapter as direction, unless
   intrusive structures need it now, in which case implement it for structs only.
7. Payload defaults and literal tags? Recommended: remove from the parser.
8. `Name: type = u32`? Recommended: reject in 1.0; phantom identifiers use a one-field generic struct.
9. Should `oak build` print warnings? Recommended: yes.
10. Take the soundness fix out of PR #745 and land it now? Recommended: yes (APR-4).

## Outside my scope

- `OAK-B0104` prints an internal name with a Go pointer: `view "$argument:1:0x461a02ec5380" cannot be created
  while "out" has writable access`. Diagnostics are not reproducible byte for byte.
- In `oak repl`, a global `[1]i32` written inside a function reads back 0 afterwards (`bump(u32(0))` then
  `acc[0]`). Not investigated.
- A refused `i32(u32_value)` reports `undefined variable: i32` as a second error.
