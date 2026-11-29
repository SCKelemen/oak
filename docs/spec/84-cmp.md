# Ordering and comparison

Status: normative. The core `Ordering` type, the qualified `cmp` package, and
their reference implementation are stabilizing. Branch-free realization in the
native backend is future work (section 8).

## 1. Scope and API

`Ordering` is the one outcome of a three-way comparison. It is declared in the
core prelude (`75-standard-library.md` section 5), so every package and every
derived comparison share one nominal type:

```oak
pub Ordering: type = Less | Equal | Greater
```

`cmp` is the freestanding pure-foundation package of operations over it. It
depends on the core only: no allocator, storage, operating system, runtime,
global state, or target feature.

```oak
import("cmp")

// The Ordering algebra.
pub reverse: (o: Ordering): Ordering
pub then: (first: Ordering, second: Ordering): Ordering
pub sign: (o: Ordering): i32
pub is_less: (o: Ordering): Bool
pub is_equal: (o: Ordering): Bool
pub is_greater: (o: Ordering): Bool
pub is_less_or_equal: (o: Ordering): Bool
pub is_greater_or_equal: (o: Ordering): Bool
pub is_not_equal: (o: Ordering): Bool

// Machine integers of one type.
pub compare[T]: (a: T, b: T): Ordering
pub min[T]: (a: T, b: T): T
pub max[T]: (a: T, b: T): T
pub clamp[T]: (x: T, low: T, high: T): T

// Floating point: the total order, by explicit name.
pub total_f32: (a: f32, b: f32): Ordering
pub total_f64: (a: f64, b: f64): Ordering
pub total_bits_u32: (a: u32, b: u32): Ordering
pub total_bits_u64: (a: u64, b: u64): Ordering
pub total_key_f32: (x: f32): i32
pub total_key_f64: (x: f64): i64
pub total_key_bits_u32: (pattern: u32): i32
pub total_key_bits_u64: (pattern: u64): i64

// Floating point: the IEEE partial order, with unordered operands visible.
pub partial_f32: (a: f32, b: f32): Option[Ordering]
pub partial_f64: (a: f64, b: f64): Option[Ordering]
```

`Option` is the current implementation spelling of the v1 `Optional` type; the
package migrates when the canonical type does.

## 2. The Ordering algebra

`reverse` exchanges `Less` and `Greater` and fixes `Equal`. It is an
involution.

`then(first, second)` is lexicographic composition: it is `second` when
`first` is `Equal`, and `first` otherwise. It is associative, `Equal` is its
two-sided identity, and `Less` and `Greater` absorb on the left. Comparing
records field by field is a `then` chain; `derive.compare`
(`83-modules.md` section 6.6) produces the same `Ordering`.

`sign` is -1, 0, or 1 for `Less`, `Equal`, or `Greater`, for boundaries that
carry the C-shaped integer. `sign(reverse(o))` is `-sign(o)`.

The six predicates are the six relations an outcome can assert. `is_less`,
`is_equal`, and `is_greater` are mutually exclusive and exhaustive;
`is_less_or_equal`, `is_greater_or_equal`, and `is_not_equal` are their
negations of `is_greater`, `is_less`, and `is_equal`. A caller that needs more
than one fact matches the `Ordering` instead of testing predicates in
sequence (`10-syntax.md` section 3a.1).

## 3. Machine integers

`compare(a, b)` is `Less` when `a < b`, `Equal` when `a == b`, and `Greater`
otherwise, for two values of one machine integer type. The comparison is the
type's own: unsigned for `u8`..`u64` and `u128`, two's-complement signed for
`i8`..`i64` (`20-types.md` section 11). Mixed signedness is rejected by the
operand rule of `<`, as it is everywhere.

`min(a, b)` and `max(a, b)` return the lesser and the greater operand.
Equal machine integers are indistinguishable, so there is no tie rule to
state. Both are commutative, associative, and idempotent, `min <= max`,
and each absorbs the other: `max(a, min(a, b)) == a` and
`min(a, max(a, b)) == a`.

`clamp(x, low, high)` is `min(max(x, low), high)` for every argument.
When `low <= high` the result lies in `[low, high]` and an `x` already in range
is returned unchanged. When `low > high` the bounds are inverted and the
result is `high`; this is a defined value, not a trap, because the package is
total and a clamp with caller-computed bounds must not be a new failure.

### 3.1 Generic templates, restricted to integers

These four operations are unconstrained generic templates
(`20-types.md` section 11.2): written once, instantiated per call at the
argument type, and emitted as one ordinary function per type. A call names
no width, `cmp.compare(a, b)`, or names it explicitly, `cmp.compare[u32](1, 2)`.

Templates are chosen over explicit-width names (`compare_u32`, ...) because
the operation is the same at every width, the language already resolves the
width from the operands, and each instantiation specializes to the same
straight-line code a hand-written width would (section 7). Thirty-six
near-identical exported names would add no fact a call does not already
carry in its operand types.

An unconstrained template accepts any type its body type-checks at, and `<`
type-checks at `f32` and `f64`. There `a < b ? .Less | (a == b ? .Equal |
.Greater)` would answer `Greater` for every comparison involving a NaN, in
both directions: a result that is not an order. Each integer template
therefore begins with `zero: T = 0`. An integer literal is admitted by every
machine integer type and by no floating-point type, so an instantiation at a
float is rejected when it is checked, at compile time, with a diagnostic
located in `cmp.oak`. The binding is unused and costs nothing at run time.
This is the smallest restriction the current language expresses; when Oak
has a named integer constraint the binding is replaced by it without changing
any accepted call.

### 3.2 Names

The integer extrema are `cmp.min` and `cmp.max`. The bare names `min`, `max`,
and `abs` are the floating-point intrinsics of `20-types.md` section 11.3.5
(IEEE 754-2019 `minimum`/`maximum`, NaN-propagating, `-0.0` below `+0.0`), and
a program keeps using them beside this package: `import("cmp")` binds only the
name `cmp` (`83-modules.md` section 3.4), and `cmp` is not part of the flat
`import(std)` view, so no bare `min` or `max` names a member of this package.
The two families do not overlap: the intrinsics accept only floats, and
`cmp.min`/`cmp.max` accept only integers.

## 4. Floating point

`<` on floats is a partial order: it is false whenever an operand is NaN, and
`==` does not distinguish `-0.0` from `+0.0`. No `Ordering` is a truthful
answer for a NaN operand under that order, so `cmp` never produces one
silently. A caller chooses, by name, between two orders.

### 4.1 `total_*`: IEEE 754-2019 totalOrder

`total_f32` and `total_f64` order every bit pattern:

```text
-NaN < -inf < negative finite < -0.0 < +0.0 < positive finite < +inf < +NaN
```

NaNs are ordered by payload within each sign, so a signaling NaN and a quiet
NaN are distinct and comparable. The result is `Equal` exactly when the two
operands have identical bit patterns. Consequently `total_f64(-0.0, 0.0)` is
`Less`, although `-0.0 == 0.0`; and `total_f64(x, x)` is `Equal` for a NaN
`x`, although `x == x` is false. The total order is consistent with bit
equality, not with IEEE `==`. It refines `<`: whenever `a < b`, the total
order is `Less`.

The package promises the order of patterns, not which pattern a
computation produces. A NaN that was copied — bound, passed, stored,
loaded, or made by a `bits` conversion — has the pattern it was given, and
sorts there on every target. A NaN that an operation produced (`0.0 / 0.0`,
`x * 1.0` over a NaN `x`, a widening, a library function) is *some* NaN
(`20-types.md` section 11.3.3): its sign, quiet bit, and payload are the
implementation's, so it sorts below every number or above every number,
which of the two and where among the NaNs there unspecified, and possibly
differently in the interpreter, at another optimization level, or on
another target. Two results that are both NaN need not be `Equal`. A caller
that sorts, deduplicates, or keys on computed floats and wants one place
for NaN substitutes the pattern it means first:
`is_nan(x) ? f64_bits_u64(u64(0x7FF8000000000000)) | x`. `partial_*` never
observes the difference: it answers `None` for every NaN.

The order is computed by a key. `total_key_bits_u32` and `total_key_bits_u64`
map a pattern to a signed integer by complementing the magnitude bits of
negative patterns; the map is a bijection, and the signed integer order of
keys is the total order. `total_bits_u32` and `total_bits_u64` compare stored
patterns without forming a float, and `total_key_f32`/`total_key_f64` expose
the key so a caller can sort floats as integers. `total_f64(a, b)` is exactly
`compare(total_key_f64(a), total_key_f64(b))`, and its non-`Greater` outcomes
are exactly the `total_order(a, b)` intrinsic.

### 4.2 `partial_*`: the IEEE order with absence

`partial_f32` and `partial_f64` return `Some(Less)`, `Some(Equal)`, or
`Some(Greater)` according to `<`, `==`, and `>`, and `None` exactly when an
operand is NaN. `-0.0` and `+0.0` are `Some(Equal)`. `None` is ordinary
absence (`75-standard-library.md` section 8): the operands are unordered, and
nothing failed.

There is no float `min`, `max`, or `clamp` in this package. The
intrinsics `min`, `max`, `min_num`, and `max_num` already fix the two IEEE
policies for a NaN operand, and a caller wanting the total-order extremum
selects by `total_*`.

## 5. Bytes

`bytes.order(left, right)` (`76-bytes.md` section 5) is the lexicographic
comparison of two byte sequences as an `Ordering`. `bytes.compare` remains as
its `sign`. `bytes` does not import `cmp`; both depend on the core type only.

## 6. Common contract

| Dimension | Statement |
| --- | --- |
| Meaning | Sections 2 through 4. Every operation is a function of its argument values alone |
| Failure | None. Every operation is total: no recoverable cause, no trap, for any argument, including inverted `clamp` bounds and every NaN |
| Storage | None. Arguments and results are scalars or the `Ordering` tag, passed by value; nothing is borrowed, retained, or initialized |
| Effects | None, transitively: no allocation, I/O, global state, or callback |
| Cost | O(1) work and O(1) storage per call: one or two machine comparisons, and for `total_*` one conditional complement per operand. No loop, no allocation, no copy |
| Determinism | Fully determined by the arguments on every target. The total order is defined over bit patterns and canonicalizes nothing, so it observes exactly the pattern it is given, and every lane gives it the same pattern for a copied value, a signaling NaN in an `f32` included (section 9). The pattern of a NaN an operation produced is not determined (section 4.1), so neither is its place in the order |
| Concurrency | Pure; any number of concurrent callers, no synchronization |
| Security | No input limits and no authority. No constant-time claim: comparison of secrets uses a separately specified operation (`75-standard-library.md` section 15) |
| Evidence | Section 9 |

`Ordering` is a payload-free sum. Its representation is the tag alone: in the
C lowering a four-byte record holding one enumerator, passed and returned in
a register. It is never boxed and never carries a dispatch table.

## 7. Portability and optimization

The definitions use only comparison, selection, exclusive-or with a constant,
and the same-width `bits` conversions. They are valid on 32- and 64-bit
targets of either byte order, with or without floating-point hardware for the
integer and pattern-level operations; `total_f32`, `total_f64`, and
`partial_*` take float operands and so require the target to carry the type.
`compare[u128]` requires a C compiler with a 128-bit integer, as `u128`
itself does.

Through the C backend with clang at `-O2` on AArch64, each operation is
straight-line and branch-free, and consuming an `Ordering` immediately after producing it
leaves no `Ordering` value behind:

| Source | Instructions |
| --- | --- |
| `cmp.compare(a, b)` | `cmp; mov; cinc; csel` |
| `cmp.sign(cmp.compare(a, b))` | `cmp; cset; csinv` |
| `cmp.is_less(cmp.compare(a, b))` | `cmp; cset` |
| `cmp.min(a, b)`, `cmp.max(a, b)` | `cmp; csel` |
| `cmp.clamp(x, low, high)` | `cmp; csel; cmp; csel` |
| `cmp.compare(a, b) ?` with three constant arms | `cmp; csel; csel`, after loading the constants |
| `cmp.is_less(cmp.total_f64(a, b))` | two `fmov; eor; cmp; csel` keys, then `cmp; cset` |

`compiler/e2e_stdlib_cmp_codegen_test.go` holds the shape: on an AArch64 host
with clang, each row must contain a conditional select or set and no branch
or call. Other compilers and targets are not measured.

A target-specific realization must return the same values for every input.
None is needed for the present operations.

## 8. Native backend

The native backend lowers every function of the package and proves each
lowering equal to its Oak body. `min`, `max`, and `clamp` lower to
`cmp; csel`. `compare` and the `Ordering` matches do not yet: the backend
materializes the `Ordering` through a frame slot, selects its tag by
conditional branches, and does not inline `compare` into a consuming match.
That lane is correct and not yet fast for three-way comparison; closing it is
backend work, not a change to this contract.

## 9. Evidence and remaining work

- **Specified:** this document.
- **Implemented:** `Ordering` in `stdlib/std.oak`; `stdlib/cmp.oak`, depending
  on the core only. `cmp` is a qualified package and is not spliced into
  `import(std)`.
- **Tested:** `compiler/e2e_stdlib_cmp_package_test.go` executes one generated
  program through the interpreter and the C backend. Go computes every
  expectation: `cmp.Compare`, `min`, and `max` over all 65,536 pairs of `u8`
  and of `i8` (with `clamp` against five upper bounds) and over the boundary
  values of every width and both signednesses; `bytes.Compare` over a byte
  corpus; and, for 28 patterns per float width covering both zeros, subnormal
  and normal extremes, infinities, and quiet and signaling NaNs of both signs,
  a sign-magnitude statement of totalOrder, the `total_order` intrinsic, IEEE
  comparison, and transitivity over every triple. The interpreted and the
  compiled run carry every pattern, the signaling NaNs included
  (`TestE2EStdlibCmpInterpreterKeepsSignalingF32`). The
  algebra is checked over all 3, 9, and 27 cases. Further tests fix the single nominal identity of
  `Ordering` across `derive.compare`, the flat prelude, `bytes`, and `cmp`;
  the compile-time rejection of float operands; and the absence of allocator
  calls and unrelated packages in the emitted C.
- **Modeled:** `spec/lean/Oak/Stdlib/CmpExtracted.lean` is generated from the
  checked package, with the integer templates instantiated at `u8`, `u16`,
  `u32`, `u64`, `i8`, `i16`, `i32`, and `i64`, and held by the extraction
  drift test.
- **Proved:** `spec/lean/Oak/Stdlib/CmpLaws.lean` proves, for every value and
  every fuel: `reverse` is an involution; `then` is associative with `Equal`
  as two-sided identity; for each of the eight integer types, `compare` is
  reflexive, `Equal` exactly at equality, `Less` exactly at `<`, the reverse
  of the swapped comparison, antisymmetric, transitive, and total; `min`
  and `max` are commutative, associative, idempotent, bounds that are
  operands, ordered, and mutually absorbing; `clamp` is the minimum of the
  maximum, lies in ordered bounds, fixes values in range, is idempotent, and
  returns `high` for inverted bounds. For the float total order over 32- and
  64-bit patterns it proves the key injective, the order equal to the integer
  order of keys, reflexive, `Equal` exactly at identical patterns,
  antisymmetric, transitive, and total, and lifts these to `total_f32` and
  `total_f64` through `toBits`; for binary32 it proves agreement with the
  `Oak.FloatBits` model of totalOrder and refinement of IEEE `<`.
  The integer and total-order theorems decided over bit vectors use
  `bv_decide` and so rest on its native-evaluation axiom; the `Ordering`
  algebra and the closed forms of `min` and `max` use only Lean's standard
  axioms.
  `spec/oak/stdlib_cmp/main.oak` states 56 of these laws as Oak theorems over
  the library itself, decided for every operand by the compiler's decider,
  including the 64-bit float order, its agreement with the `total_order`
  intrinsic, and its refinement of `<`.
- **Refined:** not yet. The extractor/compiler correspondence remains the
  project-wide boundary of `95-extraction.md` and `126-verification-chain.md`.
  The native backend's per-function proof that each lowering equals its Oak
  body is translation validation of that lane, not a refinement of the
  extraction.

Not proved: any law of `partial_f32` and `partial_f64` (Lean's float
comparison is opaque, and the Oak decider does not take a payload-carrying
`Option[Ordering]`; they are tested only); refinement of IEEE `<` at binary64
in Lean (`Oak.FloatBits` models binary32; the Oak decider does decide it at
64 bits); and any law at `u128`, which has no Lean carrier and is tested only.

`benchmarks/stdlib` times a heapsort ordered through `cmp.compare`, the same
heapsort ordered by `<`, a heapsort of `f64` by `total_f64`, and `clamp` over
a span, against Go and C.
