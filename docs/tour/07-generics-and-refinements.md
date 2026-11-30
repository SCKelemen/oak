# 7. Generics and Refinements

Oak compiles generics by **monomorphization** (no boxing, no runtime type
descriptors) and lets you attach compile-time invariants directly to integer
types through **refinement types**.

## Generic functions, structs, and const parameters

Generic parameters follow the declaration name in `[...]` (never `fn name[T]`).
Type arguments can be inferred from call arguments or passed explicitly.
Generic structs may also take fixed-width integer **const parameters**
(`N: u32`) that participate directly in field layout:

```oak
max[T]: (a: T, b: T): T = a < b ? b | a

Pair[A, B]: type = struct {
  first: A
  second: B
}

Ring[T, N: u32]: type = struct {
  items: [N]T
  count: u32
}

static_assert(size_of[Ring[u16, 4]]() == u32(12))

main: (): i32 {
  wide: u64 = max(u64(40), u64(2))
  narrow: u32 = max[u32](2, 40)

  pair: Pair[u32, Bool] = Pair { first: narrow, second: true }
  ring: Ring[u16, 4]
  ring.items[0] = u16(7)
  ring.count = u32(1)

  ok: Bool = wide == u64(40) && pair.first == u32(40) && pair.second && ring.items[0] == u16(7)
  ok ? 0 | 1
}
```

Every specialization (`max_u64`, `max_u32`, `Pair_u32_Bool`, `Ring_u16_4`) is
typechecked, borrow-checked, and discipline-checked as concrete code.

## Shape constraints

Semantic record types (`{ x: f32, y: f32 }`) act as compile-time structural
constraints on type parameters (`[T: XY]`, joined with `&` for multiple
requirements). The compiler checks the generic body once against the constraint
at declaration time and monomorphizes each call site for the concrete `struct`
with zero vtable overhead:

```oak
XY: type = { x: f32, y: f32 }
Tagged: type = { tag: u32 }

length2[T: XY]: (v: T): f32 = v.x * v.x + v.y * v.y
tag_of[T: XY & Tagged]: (v: T): u32 = v.tag

Vertex: type = struct {
  tag: u32
  y: f32
  x: f32
}

main: (): i32 {
  v: Vertex = Vertex { tag: u32(9), y: 4.0, x: 3.0 }
  sq: f32 = length2(v)
  t: u32 = tag_of(v)
  (sq == 25.0 && t == u32(9)) ? 0 | 1
}
```

Notice that `Vertex` declares `y` before `x` and adds `tag`: shape constraints
match field names and types, not byte offsets.

## Refinement types and bounds-check elision

A refinement type narrows a machine integer with a `Bool` predicate over
`value`:

- `Slot: type = u16 where value < u16(8)` — a nominal `u16` guaranteed to stay
  below `8`.
- `IrqId[N: u32]: type = u16 where value < N` — a generic refinement template
  specialized per constant bound.

Rules:

- A refined value widens freely to its base integer (`u16`), dropping the
  refinement on arithmetic.
- Constructing a refined value uses `Slot(expr)`, which guards the predicate at
  run time (trapping on failure) — or elides the guard completely when facts in
  scope already prove it (such as `x & u16(7)` or an integer literal like `5`).
- Indexing a fixed array with a refined index (`TABLE[i]` for `i: Slot` and
  `TABLE: [8]u8`) discharges the array bounds check statically.
- Canonical loops `while i < len(xs) { ... xs[i] ... i = i + u32(1) }` also
  carry extent facts that statically discharge the bounds check on `xs[i]`.

```oak
Slot: type = u16 where value < u16(8)
IrqId[N: u32]: type = u16 where value < N

POWERS: [8]u8 = [8]u8{ 1, 2, 4, 8, 16, 32, 64, 128 }

lookup: (i: Slot): u8 = POWERS[i]
low_slot: (raw: u16): Slot = Slot(raw & u16(7))

sum_view: (xs: []u8): u32 {
  total: u32 = u32(0)
  i: u32 = u32(0)
  while i < len(xs) {
    // Bounds check on xs[i] is statically discharged by i < len(xs).
    total = total + u32(xs[i])
    i = i + u32(1)
  }
  total
}

main: (): i32 {
  fixed: Slot = 3
  masked: Slot = low_slot(u16(13))
  irq: IrqId[4] = IrqId[4](u16(2))
  total: u32 = sum_view(view(&POWERS))

  ok: Bool = lookup(fixed) == u8(8) && lookup(masked) == u8(32)
    && POWERS[irq] == u8(4) && total == u32(255)
  ok ? 0 | 1
}
```

Run `oak vet` to inspect how many refinement constructions were statically
discharged vs runtime-guarded, and use `oak test --sanitize=elision` to audit
every elided bounds check.

## Refinement rejections

Refinements only apply to machine integer types with a `Bool` predicate. Using
a non-integer base (or omitting an initializer on a refinement that excludes
zero) fails with `OAK-T0602`:

```oak reject=OAK-T0602
PositiveFloat: type = f32 where value > 0.0
```

An integer literal in a refined position is checked at compile time — an
out-of-range literal fails with `OAK-T0603`:

```oak reject=OAK-T0603
Slot: type = u16 where value < u16(8)

bad_literal: (): Slot = 14
```

---

Previous: [Chapter 6: Arrays, Views, Spans, and Borrowing](06-arrays-views-spans-and-borrowing.md) ·
Next: [Chapter 8: Effects and Discipline](08-effects-and-discipline.md)
