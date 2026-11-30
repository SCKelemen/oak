# 4. Records and Structs

Oak separates **semantic record shapes** from **concrete struct storage**.

- A **record** (`XY: type = { x: f32, y: f32 }`) describes named fields with no
  promise about byte offsets, alignment, or padding. It is used as a
  compile-time shape constraint ([Chapter 7](07-generics-and-refinements.md))
  and as a module signature ([Chapter 9](09-modules-and-packages.md)).
- A **struct** (`Point: type = struct { x: f32, y: f32 }`) commits to concrete
  ordered storage and carries **nominal identity**: two distinct `struct`
  declarations with identical fields are distinct types.

## Natural structs, zero initialization, and equality

Plain `struct` uses natural ordered layout: fields are placed in declaration
order at their natural alignments, struct alignment is the maximum field
alignment, and total size is tail-padded to struct alignment.

A typed local binding without an initializer is recursively zero-initialized
whenever its type admits zero. Declared structs also support structural `==`
and `!=` when all fields have defined equality:

```oak
Point: type = struct {
  x: i32
  y: i32
}

Counter: type = struct {
  ticks: u32
  active: Bool
}

static_assert(size_of[Point]() == u32(8))
static_assert(align_of[Point]() == u32(4))
static_assert(offset_of[Point](x) == u32(0))
static_assert(offset_of[Point](y) == u32(4))

main: (): i32 {
  a: Point = Point { x: 3, y: 4 }
  b: Point = Point { y: 4, x: 3 }
  c: Counter
  c.ticks = u32(7)
  c.active = true
  (a == b && c.ticks == u32(7) && c.active) ? 0 | 1
}
```

Field order in a struct literal (`Point { y: 4, x: 3 }`) does not change
storage layout; declaration order does.

## Layout specifications: `packed`, `align: N`, and `no_padding`

When memory layout is part of a wire protocol, hardware interface, or
cache-line contract, declare the layout policy directly on `struct(...)`:

| Clause | Effect |
| --- | --- |
| `struct(packed)` | Places fields densely at the running sum of sizes; alignment is `1` unless raised with `align: N`. Cannot contain `Atomic[T]`. |
| `struct(align: N)` | Keeps natural field offsets and raises total alignment (and tail-padded size) to power-of-two `N`. |
| `struct(no_padding)` | Keeps natural field alignment and **proves** zero inter-field and tail padding at compile time (`OAK-R0301` otherwise). |
| `field(align: N): T` | Raises one field's alignment to `N` (cannot be combined with `struct(packed)`). |

Layout builtins (`size_of[T]()`, `align_of[T]()`, `offset_of[T](field)`) return
`u32` computed by Oak's layout model. `static_assert` evaluates claims during
type checking before any backend runs, and the C backend also emits matching
compile-time C assertions so the C compiler ratifies every number:

```oak
WireHeader: type = struct(packed) {
  magic: u32
  kind: u8
  length: u16
}

DenseFrame: type = struct(no_padding) {
  checksum: u64
  length: u32
  flags: u16
  kind: u8
  reserved: u8
}

CacheLine: type = struct(align: 64) {
  seq: u64
  tag: u32
}

SplitQueue: type = struct {
  head(align: 64): u32
  tail(align: 64): u32
}

static_assert(size_of[WireHeader]() == u32(7))
static_assert(offset_of[WireHeader](kind) == u32(4))
static_assert(offset_of[WireHeader](length) == u32(5))

static_assert(size_of[DenseFrame]() == u32(16))
static_assert(align_of[DenseFrame]() == u32(8))

static_assert(align_of[CacheLine]() == u32(64))
static_assert(size_of[CacheLine]() == u32(64))

static_assert(offset_of[SplitQueue](tail) == u32(64))
static_assert(size_of[SplitQueue]() == u32(128))

main: (): i32 {
  hdr: WireHeader = WireHeader { magic: u32(0x4F414B31), kind: u8(1), length: u16(64) }
  frame: DenseFrame = DenseFrame { checksum: u64(99), length: u32(64), flags: u16(0), kind: u8(1), reserved: u8(0) }
  (hdr.length == u16(64) && frame.checksum == u64(99)) ? 0 | 1
}
```

## Catching layout bugs at compile time

If a `struct(no_padding)` declaration leaves hidden padding — either between
fields or at the tail — the compiler rejects it with `OAK-R0301` and reports
the exact padding bytes:

```oak reject=OAK-R0301
Padded: type = struct(no_padding) {
  tag: u8
  value: u32
}
```

A false `static_assert` fails at check time with `OAK-R0302`, naming both sides
of the comparison:

```oak reject=OAK-R0302
Pair: type = struct {
  a: u8
  b: u32
}

static_assert(size_of[Pair]() == u32(5))
```

---

Previous: [Chapter 3: Functions and Control](03-functions-and-control.md) ·
Next: [Chapter 5: ADTs and Pattern Matching](05-adts-and-matching.md)
