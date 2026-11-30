# 03. Quantifiers, Laws, and Refinements

Beyond plain parameter-quantified theorems, Oak provides four compact language
mechanisms that integrate directly with `oak prove` and compile-time checking:
bounded quantifiers, declared algebraic `laws`, `where` refinement types,
`static_assert`, and immutable constant tables.

## Bounded quantifiers (`forall` and `exists`)

Inside any `Bool` expression — including theorem bodies and regular executable
code — you can write bounded quantifiers over finite domains (`Bool`, `u8`,
`i8`, `u16`, `i16`, and payload-free sum types):

```oak prove
// Existential witness inside a wide u32 theorem
low_byte_exists: theorem (y: u32) { exists (x: u8) { u32(x) == (y & u32(255)) } }

// Alternating nested quantifiers: for every u8 a, some u8 b sums to y mod 256
modular_add_inverse: theorem (y: u32) {
  forall (a: u8) { exists (b: u8) { ((u32(a) + u32(b)) & u32(255)) == (y & u32(255)) } }
}

// Multiple binders and guarded array access (trap-freedom proved before elimination)
guarded_array_or: theorem (a: [4]u32) {
  forall (i: u8, j: u8) { !(i < j && j < u8(4)) || (a[u32(i)] | a[u32(j)]) >= a[u32(j)] }
}
```

### Why nested quantifiers decide in milliseconds

Naively enumerating `forall (a: u16) { exists (b: u16) { ... } }` inside a
witness loop would run \(65{,}536 \times 65{,}536 > 4 \times 10^9\) body
evaluations per witness input. Oak avoids this in two steps:

1. **Bounded witness pass**: the witness fast-path enforces a hard deterministic
   cap of **8,192 quantifier body iterations** across the pass. Shallow
   refutations (such as a violation at `a = 5`) still return immediately; deeper
   nested quantifiers abort the witness pass cleanly without hanging and proceed
   straight to the symbolic ROBDD decider.
2. **Symbolic Shannon-cofactor elimination**: at the bit level, each binder
   becomes a fresh leaf and is eliminated bit-by-bit directly from the ROBDD
   (`forall` = conjunction of high/low cofactors, `exists` = disjunction of
   high/low cofactors). Both the Go decider and the self-hosted Oak solver
   perform cofactor elimination directly on the diagram, so alternating `u8` and
   `u16` quantifiers over `u32` parameters close in milliseconds.

Before eliminating a binder, the bit-level decider proves that **no** binder
assignment can trigger a trap inside the quantifier body (under the body's own
guards). Counterexamples always report only the theorem's top-level parameters,
never internal binder variables:

```oak prove expect=quant_shallow_false:refuted,quant_deep_false:refuted
// Refuted rapidly in the witness pass
quant_shallow_false: theorem (y: u32) { forall (a: u8) { (u32(a) + y) != u32(5) } }

// Witness pass hits its 8,192-step cap; ROBDD elimination refutes at y = 12345
quant_deep_false: theorem (y: u32) {
  forall (a: u16) { exists (b: u16) { ((u32(a) + u32(b)) & u32(65535)) == (y & u32(65535)) } } && y != u32(12345)
}
```

Note two limits: sum-type binders are decided by exhaustive enumeration (the
bit-level ROBDD takes `Bool` and integer binders), and the `--solver sat`
clause engine has no cofactor operation, so quantified theorems stay on the
ROBDD and exhaustive rungs.

## Declared algebraic `laws`

Any binary function or operator over a decidable scalar (`u8`..`u64`,
`i8`..`i64`, `Bool`) or a declared record of decidable scalar fields can attach
a `laws { ... }` clause naming any subset of `associative`, `commutative`,
`idempotent`, and `identity(e)`.

Under `oak prove`, `prove.Obligations` expands every declared law into explicit
theorems before type-checking and discharges them on the same ladder as
hand-written theorems:

| Law clause | Generated theorem name(s) | Statement |
| --- | --- | --- |
| `associative` | `law_<fn>_associative` | `fn(fn(a, b), c) == fn(a, fn(b, c))` |
| `commutative` | `law_<fn>_commutative` | `fn(a, b) == fn(b, a)` |
| `idempotent` | `law_<fn>_idempotent` | `fn(a, a) == a` |
| `identity(e)` | `law_<fn>_identity_left`, `law_<fn>_identity_right` | `fn(e, a) == a` and `fn(a, e) == a` |

Both **record operators** and **plain scalar functions** are checked — and false
claims are refuted with counterexamples rather than trusted:

```oak prove expect=law_either_associative:decided,law_either_commutative:decided,law_either_identity_left:decided,law_either_identity_right:decided,law_either_idempotent:decided,law_differ_commutative:decided,law_differ_idempotent:refuted,law_join_associative:decided,law_join_commutative:decided,law_join_idempotent:decided,law_join_identity_left:decided,law_join_identity_right:decided,law_minus_associative:refuted,law_minus_commutative:refuted,law_minus_identity_left:refuted,law_minus_identity_right:decided
// Declared laws on a record of decidable scalars
Flag: type = struct { on: Bool }
flag_off: (): Flag = Flag { on: false }

operator(+) either: (a: Flag, b: Flag): Flag
  laws { associative, commutative, identity(flag_off()), idempotent } =
  Flag { on: a.on || b.on }

operator(*) differ: (a: Flag, b: Flag): Flag
  laws { commutative, idempotent } =
  Flag { on: a.on != b.on }

// Declared laws on plain scalar functions (u8..u64, i8..i64, Bool)
join: (a: u32, b: u32): u32
  laws { associative, commutative, idempotent, identity(u32(0)) } =
  a | b

minus: (a: u32, b: u32): u32
  laws { associative, commutative, identity(u32(0)) } =
  a - b
```

Floating-point operands (`f32`, `f64`) and records containing floats or views do
**not** generate equality theorems: IEEE `==` is not reflexive on NaN, so a
float `laws` clause records an explicit regrouping permission rather than a
bit-exact identity.

## Refinement types (`where`) and checked construction

A refinement type `Name: type = Base where pred` restricts a machine integer
type to values satisfying a `Bool` predicate over `value`. Refinements can also
be parameterized by integer constants:

```oak prove expect=slot_table_safe:decided,irq_in_half:decided,unchecked_build_traps:refuted
Slot: type = u16 where value < u16(8)
IrqId[N: u32]: type = u16 where value < N

WEIGHTS: [8]u8 = [8]u8{ 1, 2, 4, 8, 16, 32, 64, 128 }

// Refined parameters carry their predicate as a hypothesis (8 and 4 cases)
slot_table_safe: theorem (s: Slot) { WEIGHTS[s] > u8(0) }
irq_in_half: theorem (id: IrqId[4]) { u32(WEIGHTS[id]) < u32(16) }

// Constructing Slot(v) creates a trap obligation: unguarded v >= 8 refutes!
unchecked_build_traps: theorem (v: u16) {
  s: Slot = Slot(v)
  u16(s) < u16(8)
}
```

How refinements interact with both compilation and proving:

- **As parameters**: refined values flow freely to their base type and inject
  their predicate into the checker's extent facts (so `WEIGHTS[s]` needs no
  runtime bounds check) and into every theorem rung (enumerating only admitted
  values in the exhaustive rung, or conjoining `!pred || body` at the bit level).
- **At construction**: converting a base value via `Slot(v)` checks `pred` and
  traps on failure (elided statically when extent facts already prove `pred`,
  such as a literal `5` or a guarded loop counter). Inside a theorem, an
  unguarded `Slot(v)` records a trap obligation that refutes unless guarded.
- **Refined fields and payloads**: refinements inside record fields, fixed
  arrays, or sum-type payloads automatically contribute their hypotheses too.

## Compile-time layout and arithmetic checks (`static_assert`)

`static_assert(cond)` checks a compile-time constant `Bool` expression before
any backend runs (`OAK-R0302` on failure). Unlike a theorem, `static_assert`
runs during every `oak build` and `oak vet`, uses Oak's exact total wrapping
arithmetic, and can query Oak's layout model (`size_of[T]()`, `align_of[T]()`,
`offset_of[T](field)`):

```oak
Header: type = struct {
  tag: u16
  flags: u16
  length: u32
}

static_assert(size_of[Header]() == u32(8))
static_assert(align_of[Header]() == u32(4))
static_assert(offset_of[Header](length) == u32(4))
static_assert(u8(255) + u8(1) == u8(0))

main: (): i32 {
  h: Header = Header { tag: u16(1), flags: u16(0), length: u32(64) }
  h.length == u32(64) ? i32(0) | i32(1)
}
```

Use `static_assert` for fixed binary layouts, ABI struct offsets, and constant
configuration invariants; use `theorem` for universally quantified properties
over runtime inputs.

## Constant tables read by value

Top-level fixed-width integer arrays with literal initializers that no statement
mutates — up to **4,096 elements** — are read directly by value in bit-level
theorems and their callees. Indexing `T[i]` merges the table elements under the
symbolic index `i` and records `i < len(T)` as a trap obligation.

A table that any function writes to, or a table with more than 4,096 elements,
is **not** read by value and leaves bit-level theorems naming it `open`:

```oak prove expect=table_monotonic:decided,table_out_of_bounds:refuted,mutable_table_open:open
POW2: [8]u32 = [8]u32{ 1, 2, 4, 8, 16, 32, 64, 128 }
MUT: [2]u32 = [2]u32{ 1, 2 }

touch_mut: (): u32 { MUT[0] = u32(9); MUT[1] }

table_monotonic: theorem (i: u32) { i >= u32(7) || POW2[i] < POW2[i + u32(1)] }
table_out_of_bounds: theorem (i: u32) { POW2[i] >= u32(1) }      // traps at i = 8
mutable_table_open: theorem (i: u32) { i >= u32(2) || MUT[i] >= u32(1) }
```
