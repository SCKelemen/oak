# Records and Structs

Oak deliberately separates **semantic record/product meaning** from **runtime struct representation**.

This distinction is foundational: a type should be usable for checking, constraints, proofs, schemas and tooling without accidentally committing to byte layout, while systems code must still be able to state and verify exact storage representation when needed.

## 1. Records are semantic products

A record describes a finite named product:

```oak
XY: type = {
  x: f32
  y: f32
}
```

A value satisfying this record meaning has an `x` value of type `f32` and a `y` value of type `f32`.

The abstract semantic shape is about **member identity and member types**. It does not imply byte offsets, padding, packing, total size, ABI classification, or field alignment.

Nominal identity rides on the `struct` keyword (§5, `20-types.md` §5.1): two named structs do not become interchangeable merely because they have the same semantic members. A named semantic record like `XY` is a structural, order-free shape.

## 2. Source order is preserved, but is not shape identity

The compiler preserves declaration order exactly:

```oak
HeaderShape: type = {
  kind: u8
  len:  u16
  flags: u8
}
```

Preserved source order is useful to:

- formatting and source fidelity;
- generated documentation;
- debugger/UI display;
- schema projections;
- deterministic representation derivation when a representation policy chooses declaration order.

However, source order is **not itself structural shape compatibility**. A field-shape constraint asks whether the required named members/types exist, not whether another type happened to spell them in the same order.

The compiler may never reconstruct source order from an unordered map.

## 3. Record shapes can describe compile-time interfaces

A semantic record can be used as a structural field requirement in a constraint position once shape constraints are implemented (the satisfaction laws of `Oak.RecordShape` are restated in Oak over field bitsets and decided by `oak prove`: `spec/oak/shapes.oak`, `125-verification.md` §6.3):

```oak
XY: type = {
  x: f32
  y: f32
}

length2[T: XY]: (value: T): f32 =
  value.x * value.x + value.y * value.y
```

This means that `T` must provide fields compatible with `x: f32` and `y: f32`.

It does **not** mean:

- `T` has the same runtime offsets as `XY`;
- a `T` value is boxed into an `XY` object;
- a vtable exists;
- all record types participate in global width subtyping.

Shape satisfaction belongs to the constraint/type axis and should be erased by specialization just like ordinary static interface constraints.

Method constraints and field-shape constraints should share one compile-time constraint framework where possible; Oak should not invent a separate runtime object model merely to express interfaces.

## 4. Structs select concrete storage representation

`struct` is the representation-bearing product form:

```oak
Point: type = struct {
  x: f32
  y: f32
}
```

`Point` has record/product semantics **plus** a selected runtime representation policy.

Plain `struct` selects Oak's **natural ordered** representation profile:

- declaration order is layout-significant;
- each field is placed at an aligned non-overlapping offset;
- field storage uses the field's already-established machine size/alignment;
- record alignment is the maximum field alignment (1 for an empty struct);
- total size is tail-padded to record alignment.

Selecting `struct` does not mean all numeric layout facts are immediately known. Primitive/field representations may still depend on the target. The compiler therefore distinguishes:

```text
semantic record known
representation policy selected
representation fully resolved
```

These are three different states.

## 5. Record and struct are not synonyms

These declarations intentionally mean different things:

```oak
Shape: type = {
  x: u8
  y: u32
}

Stored: type = struct {
  x: u8
  y: u32
}
```

`Shape` states semantic members only. It is a structural, order-free
*shape*: any record with those fields satisfies it, in any field order.

`Stored` additionally states that runtime storage follows the ordinary
struct representation policy — and that commitment brings **nominal
identity** (`20-types.md` §5.1): two named structs are the same type only
when they are the same declaration, even with identical fields. So

```oak
u8_ab: type = { a, b: u8 }             // shape (grouped names: a and b, both u8)

AB: type = struct { a: u8, b: u8 }
BA: type = struct { b: u8, a: u8 }     // different layout, different type
```

`AB` and `BA` are distinct nominal types with distinct layouts, and both
satisfy `u8_ab`. The representation choice is never part of `Shape`.

Whether a struct may also flow to a position whose type is the shape, a
parameter declared `v: u8_ab`, is undecided (`20-types.md` §5.1). The
interpreter runs that flow and the C backend does not lower it, so a
compilation that lowers for the code generator refuses it until the
decision is made (`90-backend.md` §5b). What every lane runs is the shape
as a constraint, `sum[T: u8_ab]: (v: T): u8`, which is specialized for each
struct.

This is the earlier Oak distinction between the **type layer** and the **layout layer**, made explicit in the modern Semantic IR.

## 6. Natural ordered representation

Oak defines a target-independent natural ordered record-layout primitive for a representation policy that has already selected ordinary non-packed struct storage.

Its inputs are:

- the authoritative ordered field sequence;
- an already-established machine size for each field;
- a non-zero power-of-two alignment for each field.

For the fixed-width scalars both are the width: `u8`..`u64` and
`i8`..`i64` are 1, 2, 4, 8 bytes at their own size, and `u128` is 16 bytes
at 16 (`unsigned __int128` on every LP64 ABI Oak targets), so a record
holding a `u128` checksum is 16-aligned and a header of two `u128` fields
and a `u32` is 48 bytes; the emitted layout assertions (§6a) and
`static_assert(size_of[T]())` (§6b) both see the same numbers
(`compiler/e2e_u128_test.go`).

A field's type is placed as the name it is written with is read where a
type stands (`20-types.md` §11.0c): the name of a builtin type is placed
as that type, whatever the program declares under the name, by the model
and by the C backend alike, so that the member and the numbers of the
layout agreement (§6a) are of one type.

The following is **specification pseudocode, not Oak source syntax**. It does not introduce `for`, `place`, `align_up`, or mutable assignment as Oak language constructs.

```text
cursor = 0
record_alignment = 1

for field in source_order:
    offset = align_up(cursor, field.alignment)
    place field at offset
    cursor = offset + field.size
    record_alignment = max(record_alignment, field.alignment)

record_size = align_up(cursor, record_alignment)
```

Required laws:

- field order is unchanged;
- each field offset is divisible by that field's alignment;
- ordinary fields do not overlap;
- zero-sized fields consume no bytes but may still carry alignment;
- record alignment is the maximum field alignment, or 1 for an empty struct;
- final size is rounded up to record alignment;
- narrowing into fixed-width representation metadata is checked for overflow.

A field without an established placement leaves the record without a
layout: a `string`, a machine-sized integer (`int`, `uptr`), a foreign `c`
type, an owned array of no elements, an owned array of more bytes than a
`u32` counts, a tagged union one of whose payloads is any of these. So does
a field aligned below its type (§6a). A record with no fields has no layout
either, and it is not a struct: declared alone it is not refused here, and
as the type of a field it is refused before this rule (§11).

The layout model counts a size in a `u32`, and that is the bound of a
field. It is not the largest type a compiled lane lays out, which is the
target's and has its own rule and code for every type, a field among them
(`OAK-R0306`, `90-backend.md` §6b). A field, or a record as a whole, over
that limit is reported by that rule and not by this one. For a target with
32-bit pointers the two bounds are the same number, 4294967295 bytes. For
one with 64-bit pointers the limit is 2^60 - 1 bytes, and a field between
the two has no placement here: `cells: [65536][65536]u8` is
`the array [65536][65536]u8 is larger than a u32 can count`.

Code is generated for every record of a program, used or not, and a record
is a struct there. A record without a layout is therefore refused where
code is generated, after type checking and before any backend runs
(`compiler/record_layouts.go`):

| Code | Rule |
| --- | --- |
| `OAK-R0305` | Every declared record, and every instantiation of a record template, has a layout. The error is at the field and gives the record, the field and the reason: `record Person has no layout: field name: the type string has no established placement`. |

A compilation that lowers for the code generator applies the rule
(emitted C, a native build, an object, an executable: `oak build`, `oak
run`, `oak test`), and `oak vet` applies it too (`115-tooling.md` §2), so
a program vet accepts is not one a build then cannot lay out. The
WebAssembly emission (`oak build --target core/wasm32`) does not lower for
that generator and does not apply it. An instantiation is reported as the
source applies its template (`Ring[u8, 0]`, `15-diagnostics.md` §4), at
the template's field. A record that only
holds such a record by value, in a field or in the payload of a tagged
union field, is not reported beside it: the cause is the inner record. A
tagged union with an unplaced payload is not refused. It is a value inside
Oak, has no proven shape at the boundary (`92-ffi.md` §2.6), and leaves a
record that holds it by value without a layout.

A check that generates no code does not apply the rule:
`Compilation.Check`, the interpreter and `oak prove` hold a record as its
fields and need no layout, so a theorem may build and read a record that
no backend can lay out.

Behind the rule the C backend still fails closed: it guesses nothing, and
C emitted for such a record stops the C compiler on a negative-size array
whose name carries the record (`oak_record_oak_Person_has_no_supported_C_layout`).
The array works under every C99 compiler and C library, where a
`_Static_assert` message can be lost. No build reaches it. It is the
backstop should the rule and the emitter ever disagree, and
`TestRecordLayoutVerdictIsTheEmittersMarker` holds them to one verdict.

This algorithm is not a claim that every target ABI uses this layout. Packed records, explicit offsets, overlays/unions, vector ABI rules, platform-specific aggregate classification, wire layouts, and FFI layouts are separate representation policies.

The Semantic IR implementation is `NaturalRecordLayout` in `semir/layout.go`.
The primitive placements it consumes — the size and alignment of every
scalar and vector a field may hold on the recorded LP64 target model — are
one table, `semir.FieldRepresentations`, read by both the C emitter (whose
emitted assertions make the C compiler ratify each number) and the native
lane (which must address the C emitter's structs): a representation fact
kept beside the placement policies, not inside any record type.

A fixed 128-bit vector field (`simd.F32x4`, `simd.U8x16`, …; `93-simd.md`
§1.1, §1.2a) is placed as its lane array — the `struct { T lanes[N]; }`
the C backend emits for every realization (portable loop, NEON, RVV):
sixteen bytes at the lane type's alignment, so a record holding one has
the same shape everywhere and the emitted `sizeof`/`offsetof` assertions
ratify it. The native lane loads and stores such a field whole (`ldr`/`str
qN`) and keeps a record holding one out of by-value signatures (AAPCS64
flattens the lane array into the composite's members — a lone `F32x4`
field is a homogeneous floating-point aggregate); such a function stays
with the C backend, reported. Arrays of vectors and the RV64 lane's
records of vectors stay with the C backend as before.

## 6a. Declared layout specs: `struct(packed)`, `struct(align: N)`, `struct(no_padding)`

A struct declaration may carry an explicit layout spec as a parenthesized
clause — no attribute syntax, no annotation line:

```oak
Wire: type = struct(packed) {
  magic: u32
  kind: u8
  length: u16
}

Line: type = struct(align: 64) {
  cell: Atomic[u32]
}
```

The clause vocabulary is closed: `packed`, `align: N` (a nonzero
power-of-two `u32` literal), `no_padding`, comma-separated; `packed` and
`no_padding` exclude each other.

Semantics (`semir.RecordLayoutWithSpec`, the transliteration of
`Oak.LayoutSpec`):

- **`packed`** places every field at the running sum of the preceding
  sizes — dense, no inter-field padding, record alignment 1 unless raised
  by an explicit `align`. Packed placement is order- and
  identity-preserving and contiguous (each field ends exactly where the
  next begins), so the pre-alignment size is exactly the sum of the field
  sizes (proven: `Oak.LayoutSpec.placePacked_dense`,
  `packed_cursor_exact`).
- **`align: N`** raises the record's alignment to `N` without moving any
  field: placement stays the natural placement by definition
  (`raise_keeps_offsets`), and only the final size changes, rounded up to
  `N` (`raisedSize_aligned`). `N` below the natural alignment is
  rejected — under-alignment has no coherent meaning; packing, not
  under-alignment, removes padding.
- A **packed record cannot contain atomic storage**: dense placement can
  land an `Atomic[T]` cell unaligned, and misaligned C11 `_Atomic` access
  is undefined behavior. The checker rejects the declaration and the
  backend independently fails closed.
- An **owned array in a packed record is borrowed only where it is
  aligned**: `view(&p.field)`, `span(&p.field)` and the slice
  `p.field[a:b]` make a pointer to the array's element type, which every
  access through the view dereferences as an aligned one. The borrow is
  admitted when the record's alignment and the array's offset are
  multiples of the element's alignment — a byte array anywhere, a
  `[4]u64` at offset eight of a `struct(packed, align: 8)` — and refused
  otherwise (`OAK-R0304`), in the record itself, in an array or view of
  such records, and through any nesting of records around or inside it
  (`50-borrowing.md` §2a). Reading or writing the field through the record
  (`p.field[i]`, `p.field[i] = x`, copying it into a local) is always
  legal: the emitted C accesses the member of the packed struct. Where a
  store holds its destination's address while its later operands run
  (`90-backend.md` §15), and the destination is inside a packed record,
  the pointer's target is the destination's type at alignment 1
  (`codegen/packed_places.go`), so the store is defined wherever the
  record put the field.
- The spec is part of a record template and carries to every
  instantiation (`Slot[T]: type = struct(align: 16) { value: T }`).
- Nesting composes through the ordinary representation registry: a packed
  record used as a field contributes its dense size and alignment 1, so
  a `crc` field after a 7-byte packed header sits at offset 7.
- **`no_padding`** arranges nothing — the placement is the natural one,
  every field at its own alignment — and *claims* that placement is
  already dense: each offset is the sum of the preceding sizes and the
  size is the sum of all of them, so every byte of the record is a field
  byte (`Oak.LayoutSpec.NoPadding`). This is the wire-record idiom
  (TigerBeetle's `extern struct` with `stdx.no_padding`,
  `docs/notes/tigerbeetle-2026-09.md`): a header ordered by descending
  alignment reads and writes as bytes with nothing hidden between fields,
  while `packed` would give the same bytes at the cost of misaligned
  members. The compiler measures the claim in the Check stage
  (`compiler/layout_claims.go`, `OAK-R0301`): a false one names the
  padded field and the bytes — `3 bytes of padding before field "b" at
  offset 4`, or `3 bytes of tail padding after field "b"` — and the fix is
  to reorder by descending alignment or pad explicitly with a `reserved`
  field, which then reads and writes as zero like any other, and whose
  zero `derive.reserved_zero` checks on both sides of the device
  (`83-modules.md` §6.6). The emitted
  C repeats the identity as a compile-time assertion, `sizeof(T)` equal
  to the sum of `sizeof` over its members, so the C compiler ratifies it.
  A `no_padding` record holds only what a wire record can carry:
  fixed-width scalars (`u128` included), `Bool`, owned arrays of those,
  and nested records that themselves declare `no_padding` or `packed`;
  views, spans, strings, buffers, atomic cells, function pointers, and
  the platform-width integers are rejected by shape. `align: N` may
  accompany it (the raised size must still equal the sum: a
  `no_padding, align: 16` record of twelve bytes is refused for its tail
  padding); `packed` may not (packing is dense by construction).
  Templates cannot carry it — the claim is about one placement.
  **Proven**: a dense natural placement is the packed placement
  (`dense_placeFrom_eq_packed`, `noPadding_placement`): `no_padding` buys
  exactly packed's bytes with every field naturally aligned
  (`compiler/e2e_no_padding_test.go`).

### 6a.1 Per-field alignment

A field may raise its own alignment; the spec mirrors the struct clause,
attached to the name it modifies:

```oak
Queue: type = struct {
  head(align: 64): Atomic[u32]
  tail(align: 64): Atomic[u32]     // its own cache line; offset 64, asserted
  buffer: [8]u8                    // offset 68
}
```

Rules:

- Only `align` — packing is a property of placement *between* fields, so
  it belongs to the container; a dense region inside a natural record is
  a nested `struct(packed)`.
- The declared alignment must be at or above the field's natural
  alignment; under-alignment fails closed (it is packing semantics).
- Per-field `align` inside a packed container is rejected: dense
  placement and raised member alignment contradict.
- Record alignment remains the maximum field alignment, raised fields
  included (so `Queue` above is 64-aligned and 128 bytes, both asserted).

No new proof obligations: `Oak.RecordLayout` quantifies over arbitrary
valid per-field alignments — `placeFrom` places each field at *its*
alignment, so `AllAligned`, non-overlap, and the size laws transfer to
raised fields verbatim.

The emitted C carries the layout on the typedef
(`__attribute__((packed))`, `__attribute__((aligned(N)))` — GCC/Clang,
the recorded C targets), per-field alignment on the member declarator,
and extends the layout assertions with
`_Alignof`: the C compiler ratifies size, every offset, **and** alignment
of every declared-layout record in every generated artifact.

All spec arithmetic remains uint32-overflow-checked: an oversized packed
or aligned record fails, never truncates.

## 6b. Layout introspection and `static_assert`

The compiler's layout assertions (§6a) ratify the compiler's own claims.
The author's claims — the ring ABI a stage-2 mapping expects, a grant
window's exact size — are pinned with the layout builtins and a
compile-time assertion:

```oak
static_assert(size_of[Ring]() == u32(16))
static_assert(offset_of[Ring](tail) == u32(4))
static_assert(align_of[Line]() == u32(64))
```

- `size_of[T]()`, `align_of[T]()`, `offset_of[T](field)` type as `u32`.
  The bracket holds a type, and `T` is any type the layout model places
  (next item): a primitive or `Bool`; a declared record or tagged union;
  an instance of a generic record or sum, at any nesting (`Option[u8]`,
  `Box[Option[Pair[u8, u64]]]`); a refinement, which is its base; an
  alias, which is the one-variant sum it declares; an atomic cell; and an
  array, a view or a span of these (`[4]Option[u8]`, `[]Point`), written
  as in a declaration. `offset_of` takes a record or a tagged union,
  declared or an instance: `field` is a declared field name, and a tagged
  union's fields are `tag` and `payload` (`92-ffi.md` §2.6).
- **The numbers are Oak's.** The layout model of §6 and §6a answers every
  query once the program is checked (`compiler/layout_queries.go`): the
  primitive table `semir.FieldRepresentations`, the placement of
  `semir.RecordLayoutWithSpec` under the record's layout spec, and
  `semir.TaggedUnionLayout` for a tagged union. A machine-sized primitive
  (`int`, `uint`, `ptr`, `uptr`) has the width the target's data model
  gives it (`20-types.md` §11), and the C backend writes a builtin over
  one through the fixed-width type of that width, as it writes a
  declaration of one: C has no type `uint`, `ptr` or `uptr`, and its
  `int` is not Oak's by any rule. An array is its elements, a view and a
  span are a pointer and a `u32`, and an atomic cell is its carrier. A
  type the model cannot place (§6: a `string`, a record or a tagged union
  that holds one, an array of either; a machine-sized primitive inside an
  array; a function value, a `Buffer`, an anonymous record shape) has no
  answer, and a builtin that asks about it is refused: `OAK-R0303` at the
  call, with the model's reason (`size_of[Msg]() has no value in Oak's
  layout model: tagged union Msg has no layout: variant Text: the type
  string has no established placement`), and in a `static_assert` the
  claim's own error (below). A type larger than the compiled lanes lay
  out for the target has no answer either, and the reason is its size
  (`90-backend.md` §6b), counted without a bound: a product of lengths
  that wrapped in a machine word was once an answer. The refusal, a claim
  and the model's reason
  name a type as the source writes it, an instance as the application of
  its template (`size_of[Option[string]]()`, `tagged union Option[string]
  has no layout`), never by the symbol of its specialization
  (`15-diagnostics.md` §4). No builtin is left to the C compiler's
  `sizeof`. The answer is what a
  `static_assert` is decided with on every lane, what the C backend holds
  the C compiler to (below), and what the interpreter evaluates the
  builtin to, so `oak prove` and the REPL load a package that asks a
  layout question and a theorem may read a size. The native and
  WebAssembly lanes do not lower a builtin that runs: a function that
  calls one stays with the C backend (`94-assembler.md` §9), and the
  WebAssembly profile refuses it.
- `static_assert(cond)` requires `cond` to be a compile-time constant over
  those builtins, literals, primitive constructors, and operators (a
  runtime condition is an error: use `assert`). Legal inside functions and
  at the top level of a file, where it is the one call a file may hold
  (`83-modules.md` §2).
- **Oak decides the claim**, in the Check stage, after type checking and
  before any backend runs (`compiler/static_assert.go`). The claim is
  evaluated as the program would evaluate it: each operator wraps at its
  checked width (`20-types.md` §11.1), and a layout builtin is the layout
  model's number. So `static_assert(u8(255) + u8(1) == u8(0))` holds, and
  `static_assert(u8(200) + u8(100) > u8(250))` does not: the sum is 44.
  A false claim fails the build with `OAK-R0302` at the claim, which says
  what each side of the comparison is. `oak vet`, every build lane (the C
  backend, `--native`, `--link oak`, `--verified`, WebAssembly),
  `oak test` and `oak prove` report that one diagnostic.
- A claim Oak cannot evaluate is the same error, and says why: an
  operation in it traps (a division by zero), or it reads the layout of a
  type the model cannot place. No claim is handed to the C compiler to
  decide.
- A claim in a template is decided once for each instantiation, with that
  instantiation's own layout numbers, as a layout builtin in a template
  is answered for each: `size_of[T]()` is 1 in `f1[u8]` and 8 in
  `f1[u64]` on every lane. A claim that is false at one instantiation is
  one diagnostic, which names it: `static_assert in f1[u64] failed: …`.
  A builtin the model refuses at one instantiation names it the same way:
  `size_of[string]() in size[string] has no value in Oak's layout
  model: …`.
- **One arithmetic decides a claim, or none does.** Untyped literals take
  their type from where they stand (`25-type-inference.md` §3a), and an
  operator between them is computed at that type on every lane: the C
  backend folds it with the interpreter. So
  `static_assert(u32(16) == 4 * 4)` holds, and so does
  `static_assert(i64(2147483647 + 1) == i64(2147483648))`; `255 + 1`
  beside a `u8` is 0. A negated literal in a constructor,
  `i64(-5000000000)`, is one constant of the constructor's type. Three
  operations on literals alone are not decided in a claim. When the rule
  was made they did not have one value: the C backend emitted them as
  they were written, and the C compiler computed them in C's types. A
  claim decided with one value could be contradicted by a program that
  computed the other, so the claim cannot be decided, and the diagnostic
  says which operation it is and what to write, a type on one literal:
  - A negation whose result does not fit its type. `-(-128)` and
    `-(127 + 1)` beside an `i8`: -128 in Oak, 128 in the emitted C. A
    negation of anything but zero at an unsigned type, as the checker
    already rejects `u8(-1)`: `-(1 - 127)` beside a `u8` is 126 in Oak
    and was -130 in the emitted C. A negated literal that nothing gives a
    type, `-4294967295 < 0`, was the first of these (an `int`, 32 bits in
    a build, it wrapped to 1 where the emitted C computed -4294967295);
    the checker refuses it since 2026-12-03, as a literal that does not
    fit `int` (`25-type-inference.md` §3a).
  - A complement at `u32` in a claim that writes a literal above
    2147483647, outside a constructor and outside arithmetic. The literal
    made the emitted C compute in a `long`, where the complement is a
    negative number: `u32(0) == ^4294967295` is 0 == 0 in Oak and was
    0 == -4294967296 in the emitted C. `u32(4294967295) == ^0` is decided.
  - Arithmetic, a shift, a sign or a complement on literals alone at
    `u128`, which the interpreter computes in 64 bits.

  Each was a difference between lanes rather than a rule about claims:
  the same expression in a function had one value in the interpreter and
  another in the program the C backend emitted. The C backend computes
  the first two as the interpreter does since 2026-12-03 (`90-backend.md`
  §7), so a function has one value for them on every lane. The claims are
  refused as before; whether a claim over them is decided now is not
  settled, and refusing decides nothing wrongly.
- A claim that holds is not part of the program. Its statement is removed
  once it is decided, so no lane has to know the form: the native lanes
  lower a function that states a claim, and the WebAssembly profile
  admits a module that states one (`91-wasm.md` §2.1). One position keeps
  the statement. A claim that ends a block yields that block's unit
  value, so it is removed only where the block plainly stays unit without
  it: after an assignment or a loop, or as a function's whole body.
  Elsewhere at the end of a block, and in an expression position, the
  claim stays with the literal `true` as its argument, and a lane that
  never lowered the form leaves that function to the C backend, or
  refuses it, as before.
- **The C compiler agrees, or the C build stops.** On the C lane a layout
  builtin still lowers to `sizeof`/`_Alignof`/`offsetof` over the emitted
  type. The emitted C asserts that each equals the number the layout
  model gave, once per distinct query, whether a claim or other code
  asked it (`codegen/layout_agreement.go`):

  ```c
  typedef char oak_layout_models_disagree_size_of_Ring[ (((u32)sizeof(oak_Ring)) == 16u) ? 1 : -1 ];
  ```

  A negative array size there is never a false claim, since the claim was
  decided against Oak's number. It says that the layout model and the C
  compiler disagree about the type on this target, and the name of the
  typedef, which is what a C compiler prints, says which number.

## 7. Explicit representation variants

Future representation forms should extend the representation axis rather than changing record semantics.

Examples of policies we may need:

```text
natural struct
packed struct
extern/C struct
explicit offsets
bit fields
wire/network layout
persistent/on-disk layout
vector/SIMD layout
```

Packed structs and raised alignment are frozen and implemented (§6a). Exact surface syntax for the remaining policies is intentionally not frozen yet. The important semantic rule is that a representation choice is explicit and independently checkable.

A future separate representation declaration may allow one semantic type to be related to a specialized physical form. Such a feature must define and verify the conversion/refinement relation rather than assuming semantic fields and physical fields are identical.

## 8. Construction

Named construction uses the semantic type:

```oak
p := Point { x: 1, y: 2 }
```

Construction braces do not choose layout. The type's representation policy does.

Field order in a literal need not match declaration order if every field is named and the compiler proves an unambiguous mapping. Runtime storage follows the resolved representation of `Point`, not literal spelling order.

Duplicate fields are errors. Missing required fields are errors unless a separately specified construction-default rule supplies them.

## 9. Defaults

A field default, if supported, means only a construction default:

```oak
Config: type = {
  retries: u8 = 3
}
```

It does not affect field offset, wire encoding, database schema, or UI metadata unless a separate projection explicitly consumes it.

The same rule applies to struct-backed types: default construction semantics and representation semantics are separate axes.

## 10. Record composition

Definition-time composition forms a new semantic record from existing components:

```oak
Point3: type = Point2 & { z: i32 }
```

This means “compose these semantic members into the definition of `Point3`.”

It does not imply:

```text
Point3 <= Point2
```

and does not introduce general width subtyping.

Duplicate field names are accepted only if their semantic types and correctness-critical semantic attributes agree exactly. Otherwise composition fails.

Representation does not automatically compose with semantic record composition. If the resulting type needs concrete storage, its representation must be selected/resolved independently.

No form selects one yet. A composed record constrains a type parameter,
`[T: Point3]`, as any shape does, on every lane. As a value it has a
meaning, which the interpreter runs, and no compiled representation: the C
backend emitted a struct with a tag and none of the members. So, as a
restriction of the compiled lanes (`90-backend.md` §5b), a compilation that
lowers for the code generator refuses a composed record written as the type
of a binding, a parameter, a result, a field, an element or a payload, or
constructed as `Point3 { ... }`. The diagnostic is `OAK-T0901`, and it
gives the `struct` declaration that stores those members:
`Point3: type = struct { x: i32, y: i32, z: i32 }`. `oak prove` and the
REPL still carry the value. Which representation a composition has is
undecided.

## 11. Empty records, empty structs, and Unit

An empty semantic record has one value and zero members. It has the same semantic cardinality as Unit, but named types remain nominally distinct.

An empty natural struct has zero data bytes and alignment 1 in the natural representation profile.

The canonical procedure-like return spelling is `()`.

Named empty marker types are useful as phantom tags even when a selected runtime representation is zero-sized.

No compiled lane represents a zero-sized value on its own yet. The
interpreter and the prover carry one, and a build stopped in the C
compiler. So, as a restriction of the compiled lanes (`90-backend.md` §5b),
a compilation that lowers for the code generator refuses a record with no
fields as the type of a binding, a parameter, a result, a field, an element
or a payload, and refuses its construction (`OAK-T0901`). `oak prove` and
the REPL still carry the value. Whether an empty struct may be a value, and
how a compiled lane carries one, is undecided. A layout builtin has no
number for it on any lane: the layout model places no record without
fields, so `size_of[Fresh]()` is refused with the model's reason
(`OAK-R0303`, §6b).

As a phantom type argument it is what this section says, on every lane:
with `Fresh: type = struct { }` and `Sealed: type = struct { }`,
`Segment[Fresh]` and `Segment[Sealed]` are distinct types with the layout of
`Segment`'s own fields, and no backend emits anything for the two markers.

A field whose type is a record with no fields is the zero-sized field of
§6: it holds no data and takes no bytes. The interpreter and the prover
carry a record that has one. No compiled lane places the field: the layout
model gives the record no layout, so a layout builtin over it is
`OAK-R0303`, and the C backend failed the record closed in the C compiler,
as §6 says of every field it cannot place, whether or not the program used
the record. The field is therefore one of the positions of the restriction
above.

## 12. Metadata: typed field tags

Field metadata is not part of the runtime record/struct value unless a projection explicitly requests it.

Oak has Go's per-field tag ergonomics with the checking Go never had.
A tag namespace is a **declared schema**; uses typecheck against it:

```oak
json: tag = { name: string, omit: Bool }
pb: tag = { field: u32 }

User: type = struct {
  id(align: 8, json: "user_id", pb: 1): u64
  score(json: { name: "score", omit: true }): u32
}
```

Rules (`typechecker/tags.go`, transliterating `Oak.FieldTags`, which
proves the conformance checker sound and complete):

- **Closed namespace.** A tag key that is not a declared schema is a
  compile error — `jsn: "user_id"` can never become silent metadata, the
  Go failure mode this design exists to close (proven:
  `Oak.FieldTags.unknown_field_rejected`). `align` remains the reserved
  representation key (§6a.1) and is enforced, not metadata.
- **Typed values.** Schema fields are compile-time data: `string`,
  fixed-width integers, `Bool`. A bare value (`json: "user_id"`) binds to
  the schema's first declared field — the F# positional-argument
  precedent; the record form provides any subset (tags are sparse), each
  value checked against its declared type.
- **Metadata axis only.** Tags never affect layout, representation, or
  the emitted C — byte-identical artifacts with or without them
  (execution-verified). Consumers are compile-time projections
  (serializers, schema generators, debuggers) reading the checker's
  schema and tag records — the OCaml `deriving` doctrine, never runtime
  reflection (the Elm rule).

Prior art, briefly: F#/.NET and Scala check attribute types (the model
followed here); OCaml ppx attributes place well but check nothing —
payloads are raw AST a plugin may or may not read; Go tags are unchecked
strings; Elm refuses metadata and writes decoders as ordinary functions.
Oak takes F#'s checkedness, Go's placement, OCaml's compile-time-consumer
doctrine, and Elm's no-reflection rule.

Correctness-critical representation properties must use typed representation constructs rather than arbitrary string-valued tags — which is why `packed`/`align` are syntax (§6a), not tags.

**Open syntax question (recorded, not decided):** a Go-style backtick
trailer at the end of the field line may read better than the
parenthesized clause —

```oak
User: type = struct {
  id(align: 8): u64 `json: "user_id", pb: 1`
}
```

This would be spelling only: the semantics are frozen regardless —
namespaces are declared schemas, values typecheck, unknown keys are
errors, metadata never touches representation (`Oak.FieldTags` holds
either way). The trailer form separates metadata visually from the
representation clause (`align` stays in the parentheses, tags move to
the end of the line), which is arguably the axis split made typographic.
Revisit when the first projection consumer lands; migrating the spelling
is mechanical.

## 13. Borrowing and fields

Borrowing a field preserves ownership/aliasing facts about the containing storage.

A view/span of a field or subrange cannot manufacture an independent owner. Derived borrows retain provenance to the owning object/region.

A view/span of a field is a pointer to the field's elements, so the field must be aligned for them. Every field of a natural record is. A field of a packed record (§6a) is borrowed only where its layout shows it aligned, and refused otherwise with `OAK-R0304` (`50-borrowing.md` §2a).

For a semantic shape constraint, field access is resolved against the concrete specialized type before executable lowering; the constraint itself does not contain runtime storage.

The exact borrow rules are specified in `50-borrowing.md`.

## 13a. A field that names a record it does not store

A field's type may name a record without storing one: behind a view, a
span or a `Buffer`, which hold a pointer to their element, and in a
function type, which names its operands. The record named this way may be
declared before the field's record, after it, or be that record:

```oak
Node: type = struct { value: u8, kids: []Node }
Step: type = struct { value: u8, next: (Step) -> u8 }
Ping: type = struct { value: u8, pongs: []Pong }
Pong: type = struct { value: u8, pings: []Ping }
```

The name means that record wherever the field is read: `n.kids[0]` is a
`Node`, with its fields, `n.kids[0].kids` is a view of `Node`, and a
literal's `kids` takes a view of `Node`. The same holds for an instance of
a generic record (`20-types.md` §11.2) and for a sum's payload that names
a record declared after the sum. A record that stores itself, directly or
through the types it stores, has no finite size and is refused
(`OAK-T0902`, `recursive value type List has infinite size`). So is a
type declared as another that is declared as the first. One declaration
is left: a type declared as its own name, `X: type = X`, is one variant
that holds an `X`. The checker lets it through, no lane can write a value
of it, and the compiled lanes refuse it as the type that stores itself
(`90-backend.md` §5). What the form is, is not settled; the type whose
one value is `X` is written with a bar, `X: type = | X`.

What may be done with a value that holds a view or a span is the borrow
checker's rule (`50-borrowing.md` §8b, §8c), and it does not depend on what
the view's elements are: a `Node` cannot cross a call any more than another
record with a view field can. A record that names itself in a function
type, or through a typed index (`20-types.md` §11.2), holds no borrow.

Nor does that rule depend on the order of the declarations. A type that
stores a record holds what the record holds, whichever of the two the
source declares first: with `Forest: type = struct { trees: []Tree, n: u32
}` and `Tree: type = Leaf: u8 | Fork: Forest`, a `Tree` holds a view in
either order.

## 14. Formal verification targets

Semantic-record proof targets:

- field-name uniqueness;
- structural shape satisfaction depends on required names/types, not layout offsets;
- record composition is deterministic;
- incompatible duplicate fields are rejected;
- field lookup returns the member associated with that name.

Struct-representation proof targets:

- selected natural representation preserves declaration order;
- every placed field satisfies its alignment;
- ordinary placed fields do not overlap;
- final size satisfies struct alignment;
- overflow is rejected rather than wrapped;
- a resolved representation corresponds to the selected representation policy.

`spec/lean/Oak/RecordLayout.lean` models the unbounded arithmetic core of natural ordered struct layout. Fixed-width overflow checks remain executable implementation obligations until an explicit refinement connects Go representation widths to the Lean model.

The semantic record proof must not assume a specific ABI. ABI-specific theorems belong to representation/backend models.


## 15. Extensible record types

An extensible record type writes a row variable before `|`: `{ r | name: string, age: u8 }`. It denotes every record or struct containing at least the listed fields at the listed types. The row name is diagnostic metadata: it creates no runtime field, does not affect field order, and does not participate in representation.

An extensible record is a structural constraint, never a concrete storage layout. A concrete value still has a record or struct type. Every function with an extensible-record parameter is a representation template: calls are monomorphized for the concrete argument struct, the call is rewritten to that specialization, and only closed-layout functions reach borrowing, discipline analysis, lowering, and code generation. Two structs with the same required fields but different order therefore produce distinct native specializations without copying, boxing, or runtime field-offset dispatch.

Closed record types continue to use exact shape matching where exact identity is requested. Extensible syntax in value position is ill-formed; it is not record-update syntax.

## 16. Equality

`==` and `!=` on values of a declared record type compare field by field
in declaration order, each field by its type's own equality
(`30-adts-patterns.md` §14 lists the admitted types). An anonymous record
shape has no equality: declare the shape as a struct to compare it. An
instantiation of a generic record has none either. The
comparison is refused (`OAK-T0601`) when any field's type has none, rather
than compared by identity or by bytes; padding never takes part. A float
field compares as a float does alone (IEEE), so a record that holds a NaN
differs from every record, its own copy included.

