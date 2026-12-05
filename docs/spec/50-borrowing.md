# Ownership and Borrowing

Oak's borrowing model is intentionally small: make common contiguous-memory ownership safe without requiring explicit lifetime syntax in ordinary code.

## 1. Core storage shapes

```text
[N]T   // owned fixed-size array
[]T    // read-only borrowed view
[*]T   // writable borrowed span
*T     // raw pointer; unsafe authority (direction; not yet parsed)
```

A view/span is non-owning. It identifies a contiguous region of another owner.

A conventional runtime representation for views/spans is pointer + length, but the semantic borrow rules do not depend on a particular field spelling.

## 2. Owner provenance

Every safe view/span has an owner/provenance relation established by construction.

Derived slicing does not create a new independent owner:

```text
OwnerOf(subslice(v)) = OwnerOf(v)
```

The compiler must not forget this relation merely because the derived value has its own pointer/length representation.

For a named span `s: [*]T`, `view(s): []T` lends the same element window
for reading. The projection preserves the owner, base, element count and
alignment, including for a span that already starts partway through an array.
Several such readers can overlap. A writable sibling must be disjoint from
every live reader. Direct use of the source span resumes when the last
reader ends. An argument such as `f(view(s))` lends for the call, and a
region-indexed result can retain that loan under the rules of section 8c.

A record that holds an owned array owns that storage: `span(&record.field)`
and `view(&record.field)` borrow the record, the way a record holding a
`Buffer` carries its custody (`92-ffi.md` §2.8.6), and the record is
written or moved only once the borrow ends. This is how a program names
aligned storage — `store: IoSectorRegion[N]` is a `struct(align: 4096)`
around `[N]u8`, and `span(&store.bytes)` is the sector-aligned region the
I/O port registers (`120-io.md` §3). The borrow is of the whole record;
two fields of one record cannot be spanned at once. Returned by value,
such a record is owned data like any other: a region-indexed function
returning it (a derived decoder's `Event[R]` with view fields beside an
owned array, §8c) carries only what its borrow fields carry, and the
record itself is not a borrow of a local owner.

The same through an element: `view(&s[i].field)` and `span(&s[i].field)`
name an owned-array field of the `i`th record of `s` (any chain of fields
below the element — `&s[i].f.g` — resolves the same way). When `s` is an
owned array of records the borrow is of `s`, whole, as `&record.field`
borrows the record. When `s` is a span or view binding — a `[*]Stage`
parameter — the borrow is a reborrow of `s`, exactly as `subslice(s, …)`
is: `OwnerOf(view(&s[i].field)) = OwnerOf(s)`, a writable field span
needs `s` to be a span (a read-only view yields only views), and two live
writable field spans of one span are checked for overlap like sibling
subslices (their regions are not known, so they conflict outside
`unsafe`). Passed straight to a callee (`total(view(&stages[k].coeffs))`)
the borrow lives for the call. The native lane lowers it as the element's
address plus the field's offset in the view's own base register with the
field's constant length; the verifier trusts a body that passes such a
derived view to a callee (`94-assembler.md` §5).

A store to a field or owned element inside a view element requires write
access through that view and is rejected. A span element supplies write
access subject to its live reborrows. The index expression of a store is
itself a read. Its field labels select fields without reading variables of
the same spelling.

A local view or span chosen between owners keeps each possible source
borrowed through the binding's scope. A writable choice reserves every
candidate exclusively. Direct use of a source span resumes when the
choice leaves scope. At entry to an ordinary call the
callee's writable arguments must be simultaneously available. The same
span cannot fill two writable parameters. A scalar argument may first
be computed using that span. A callee's access to global storage also
respects the loans held by its caller, including argument temporaries.
An atomic operation is such an access only of the owner its cell operand
names, and of none where it reaches the cell through a span
(`65-machine-memory.md` §1).

What a callee accesses is decided by what its names denote, and a name is
resolved as scope resolves it, per package (`83-modules.md` §7). A name in
a function body is a global only where no binding of the body is in scope
under that spelling: a receiver or a parameter, a local from its
declaration to the end of its block, the binder of a match arm, a
quantifier's binders, the parameters of a function literal. So a function
whose parameter `dst` is spelled like a global `dst` of the package that
imports it does not touch that global, and the global may be lent to it as
a span. A global of another package with the same spelling is another
owner. A call whose callee is a value in scope, a function value or a
function the body declares, is a call the checker cannot see into even
where a function of the program has that name, and it may reach every
global. The loans a call must respect are those of the global itself: a
function's own local with the global's spelling is not that owner, and a
function that never names a global holds no loan of it
(`borrowchecker/global_effects.go`,
`compiler/e2e_global_effects_shadowing_test.go`,
`compiler/e2e_global_binding_effects_test.go`).

What a call is a call of is the type checker's to say
(`83-modules.md` §3.4), and the summary reads it there: a builtin reaches
what the builtin reaches, a function of the program what its body does,
a value in scope every global. The checked construction of a refinement,
`Slot(v)` (`20-types.md` §12), is none of those. It runs its predicate
and nothing else, so it reaches the globals the predicate names and calls
what the predicate calls, and the summary reads the predicate
(`borrowchecker/refinement_reach.go`): a builtin there that reaches
nothing and the construction of another refinement are followed, and any
other form leaves the construction a call of something unknown. The
summary looked the callee's name up instead, among the functions of the
program and then in a table of builtins that reach nothing, and a
refinement is in neither: `y: u16 = u16(Slot(x))` while a view of a
package array was live was refused, "owner table cannot be written while
read-only views are active" (`OAK-B0103`), for a statement that writes
nothing, and the same refinement declared under the name of a builtin was
accepted, because the table took its construction for the builtin.

A call of an instance of a generic function is a call of that function,
and reaches what its body does. The checker recorded the call of an
instance of a constrained function declared in a body as a call through
a value (`83-modules.md` §3.4), which reaches every global and has no
region contract: a call of such an instance that only reads an array of
the package was refused while a view of the array is live
(`OAK-B0103`), and a view the instance returns from the view it is
handed had no owner (`OAK-B0109`), where the same function without the
constraint, or at the package, is accepted.

## 2a. Alignment facts on views and spans

**The base of a view or span is aligned for its elements.** A view or span
is a pointer to its element type and a length (§1), and an element is read
and written through it as an aligned access, in the function that took the
borrow and in every function the view is passed to. The emitted C
dereferences a `u64 *`, and an access through one whose address is not a
multiple of eight is undefined behavior in C: a fault on a target that
requires alignment, and a license for aligned vector moves on one that does
not. A view's type does not say where its storage came from, so no later
access can tell such a base from an aligned one. The rule is therefore kept
where the borrow is taken, and it holds of every view and span a borrow
yields, whatever fact its type carries.

Storage is aligned for its type everywhere but inside a `struct(packed)`
record (`40-records.md` §6a): a binding sits at its type's alignment, a
natural record places each field at that field's alignment, an owned array
places its elements at multiples of their size, `subslice` moves a base by
whole elements, and `view_as` and `span_as` require the alignment of their
target (§8d). A packed record places its fields back to back, so a
`[4]u64` after a `u8` begins at offset one. A borrow of an owned array
whose place goes through a packed record — `span(&p.words)`,
`view(&rows[i].header.ids)`, the slice `p.words[a:b]` — is admitted only
where the layout shows the array aligned for its elements: the alignment
of the outermost packed record on the place, and every field offset and
element size from that record down to the array, are multiples of the
element's alignment.

So a `[5]u8` field of a packed record is borrowed like any other field, as
is a field holding an array of packed records, and so is `words: [4]u64`
at offset eight of a `struct(packed, align: 8)`. The `[4]u64` at offset
one is refused where the borrow is written (`OAK-R0304`). The diagnostic
states the alignment the record leaves the array and the alignment its
elements need, and names the two ways to write the program: copy the field
into a local and borrow the local (a local that was spanned is assigned
back), or declare the record without `packed`. It names the record, the
array and its elements as the source writes them, an instance of a packed
template as the application (`the packed record Wire[u32]`,
`local: [2]Box[u32] = w.words`; `15-diagnostics.md` §4). The layout model
decides (`compiler/packed_borrows.go`, over the placements of
`40-records.md` §6a), so the offsets are the ones the emitted C asserts.
Reading and writing the field itself — `p.words[i]`, `p.words[i] = x`,
`w: [4]u64 = p.words` — is not a borrow: the access goes through the
record, whose packing the C compiler knows, and it stays legal
(`compiler/packed_borrows_test.go`). A base that foreign code supplies
(`92-ffi.md` §2.7, §2.8) is that code's to align.

A view or span type may also carry an **alignment fact**: `[* align 4096]u8` is
a span whose base address is a multiple of 4096, `[align 64]f32` a view
whose base is a multiple of 64 (a nonzero power-of-two `u32`). The fact is
a property of the type, not of the representation — the `{base, len}`
struct, the interpreter's window, and the Lean `Array` are unchanged — and
the checker owns it end to end:

- **Derived at the borrow.** `span(&owner)` and `view(&owner)` carry the
  element's natural alignment on the recorded target model (`u8` 1, `u64`
  8, `u128` 16, a record its declared alignment), raised to the owning
  record's declared `struct(align: N)` when the borrowed array is the
  record's first field (offset zero), or to the field's own declared
  `(align: N)`. So `store: IoSectorRegion[N]` gives `span(&store.bytes)`
  the type `[* align 4096]u8`, and `Line { head: u32, cells(align: 64):
  [16]u8 }` gives `span(&line.cells)` the type `[* align 64]u8`. A second
  field without its own alignment carries only the element's. A
  `struct(packed)` record gives its fields no element fact — they sit back
  to back, and the checker reads no offsets — so a borrow there that the
  rule above admits has only the record's own declared alignment, at
  offset zero.
- **Weakened freely, strengthened never.** A span with a fact stands where
  a weaker or absent fact is required — `region: [*]u8 = aligned` and
  every existing `[*]u8` parameter accept it — and the plain `[*]u8` is
  rejected where `[* align 4096]u8` is required, with both types named:
  `expected [* align 4096]u8, got [*]u8`. A declaration may not claim more
  than the borrow gives, in every position that compares types: a
  declaration, a call argument, a **return** (`claim: (x: [*]u8): [* align
  4096]u8 = x` is refused — the declared fact is a claim the body must
  meet), a **function value** (`needs_sector`, requiring `[* align
  4096]u8`, does not stand where `([*]u8) -> u32` is expected: parameters
  are contravariant, results covariant), and a **join** (a `?` or match
  whose arms carry different facts has the weakest, so `flag ? { aligned }
  | { plain }` is a plain span whatever the arm order). `align 1` is the
  plain type: declared or derived, it says nothing and prints as `[*]u8`.
- **Through `subslice`.** The fact survives a start that is a literal
  multiple of the alignment (`subslice(region, u32(4096), n)`, the second
  sector) and is dropped for any other start. The rule is on the element
  index, so for elements wider than a byte it is conservative: a start of
  512 `u64` elements is 4096 bytes but drops the fact.
- **Through templates.** A declared fact on a template signature survives
  instantiation: `g[T]: (x: [* align 4096]T)` sees `[* align 4096]u8` at
  `g[u8]`, and a plain span is refused at the call. A generic body is
  checked at instantiation, as every generic body is, so a body that
  forwards `[*]T` into an aligned parameter is refused when first
  instantiated.

This is the proposition-axis form of the sector rule the I/O port checks
at run time (`120-io.md` §3): `io_open_region_aligned(ring, region: [*
align 4096]u8, files)` registers a region whose alignment the checker
proved, so the native realization asks the host nothing, and a program
that hands it an unaligned byte array does not compile
(`compiler/e2e_span_alignment_test.go`; TigerBeetle's `*align(4096)`
pointer types, `docs/notes/tigerbeetle-2026-09.md` finding 2). The fact
is not represented: an uninitialized `[* align N]u8` is the zero span
(length zero, vacuously aligned), the C signature of an exported function
carries the plain span (`92-ffi.md` §2.5), and neither realization checks
the base at run time — the checker is the whole proof
(`docs/notes/language-features-2026-09.md`).

**Lean** (`Oak.AlignmentFact`): a fact is divisibility of the base;
weakening is transitivity (`weaken`), `align 1` holds of every base
(`trivial`), a start that is a multiple keeps the fact (`subslice`, and the
element-index rule `subslice_index`), a value from either arm carries the
weaker fact (`join`), and a packed record's offset one carries no fact
(`packed_offset_one`).

`Oak.AlignmentFactRefinement` connects that proposition to the checker's
numeric representation: `0` is the canonical `align 1` sentinel, stronger
power-of-two facts flow to weaker ones by numeric comparison, and a value-flow
join takes the minimum. It proves accepted flows sound as divisibility
weakening and the selected join the strongest common weakening. Production
normalization, all alignment-flow consumers, and the value-flow join share the
corresponding Go helpers; bounded executable examples pin those decisions to
Lean. This refinement begins after view/span shape equality has been
established and does not claim refinement of shape identity or whole type
assignability.

## 3. Borrow states

For one owner, the core abstract states are:

```text
Free
SharedRead(n), n > 0
UniqueWrite
```

Allowed creation transitions:

```text
Free          --view--> SharedRead(1)
SharedRead(n) --view--> SharedRead(n+1)
Free          --span--> UniqueWrite
```

Disallowed:

```text
SharedRead(_) --span--> error
UniqueWrite   --view--> error
UniqueWrite   --span--> error
```

Releasing the last shared reader returns to `Free`; releasing the unique writer returns to `Free`.

Temporary writable exclusivity is not consumption. A `UniqueWrite` borrow suspends other access and eventually returns authority to the owner. Consumption permanently invalidates the consumed resource value and the aliases whose authority depends on it.

## 4. Lexical v1 lifetimes

The first safe implementation may conservatively keep a borrow live until the end of its lexical block.

This is intentionally simpler than general lifetime inference and is sound when borrows cannot escape their owner scope.

The compiler may later shorten borrows using liveness/NLL-style analysis without changing program meaning, because that is an acceptance optimization over the same ownership rules.

## 5. Escape

A borrowed value may not outlive its owner.

Initially, returning/storing a borrow beyond the lexical region that proves the owner lifetime is rejected. The compiler enforces this conservatively by rejecting any function signature whose return type is a view or span (`OAK-B0109`), except the region-indexed signatures of section 8c, whose returned view is proven to borrow a parameter's owner. `Oak.Escape` proves the discipline: dropping scope-local borrows on exit preserves owner liveness, an escaping borrow of a scope-local owner dangles, and an escape of a strictly longer-lived owner would be safe — the headroom the region-indexed forms below can claim without changing the ownership model.

A block that stands where an expression does, an arm of a conditional or of a match, is such a lexical region: it has a value, and its locals end with it. That value may not borrow what the block declares (`OAK-B0109`): a view, a span, a string, or a record or sum that holds one, of an array local to the block, of the array a local record owns, of the array behind a literal written in the block, or of a foreign buffer lent until the block ends. The rule is decided where the block ends, so it does not depend on what is then done with the value: `(flag ? { a: [4]u8 = ...; view(&a) } | { ... })[0]` is refused as the same value bound to a name is, and so is the value read through a field, stored through, measured, passed, or matched. A value that borrows what was declared before the block is not affected, a value that is a copy carries no borrow, and a value nothing uses is not looked at. The value of a function's body is the function's result: the signature rule above and section 8c decide it.

A borrow passed to a call lives for the call, because the caller's frame outlives the callee. A tail call that the backend runs in the caller's frame has no such frame under it, so a call that is handed a borrow of the calling function's own storage is never lowered that way: it stays a call (`85-discipline.md` §2). The borrow checker records the fact on the call, by the owner each argument's loan traces to.

Future region-indexed forms can make escape explicit:

```oak
Arena[R]
View[T, R]
Span[T, R]
```

or equivalent compiler-internal regions, but ordinary code should not require manual lifetime punctuation when the relation is inferable.

## 6. Disjoint mutable regions

The conservative rule treats two writable regions of one owner as conflicting.

Oak may admit simultaneous mutable subspans when the compiler proves their byte/element ranges are disjoint.

The proof obligation is semantic range disjointness, not programmer assertion. If disjointness cannot be established, the operation is rejected in safe code or requires an explicit unsafe boundary. Inside an unsafe boundary the admission is recorded as an auditable assumption (`OAK-B0110`, warning severity) rather than silently dropped; every unrelated borrow invariant remains checked (`Oak.Unsafe`).

## 7. Slicing

Slicing preserves access mode:

```text
owned array slice -> read-only view by default
view slice        -> read-only view
span slice        -> writable span
```

Obtaining writable access from owned storage is explicit (`span`, an equivalent borrow operation, or a mutable binding rule later specified).

A derived writable span is a **reborrow**. While any child span is live, direct use of its parent span is suspended. When the last live child leaves its lexical scope, the parent becomes usable again. This preserves usable writable authority along a parent/child chain without requiring lifetime syntax in ordinary Oak code.

Sibling writable reborrows of one parent span may coexist when the compiler statically proves their regions pairwise disjoint (the disjoint-mutable-regions rule of section 6 applied to derived spans). This admits splitting one span into independent writable halves without an unsafe boundary. A reborrow whose region cannot be established, or that cannot be proven disjoint from every live sibling, is rejected; an unknown-region reborrow therefore admits no siblings in either direction.

Known slice/subslice bounds are translated into the same absolute owner coordinate space as their parent region. If the compiler cannot establish a precise derived region, it keeps the region unknown and fails closed for alias-disjointness decisions rather than inventing precision.

Bounds must be proved statically or checked dynamically in safe code. Out-of-range access is never undefined behavior. This is enforced in the C backend: view/span indexing lowers to trapping bounds-checked helpers, owned-array indexing to a static-length guard, and unknown containers fail closed at compile time. Stores are symmetric: `s[i] = value` writes through spans and owners via bounds-checked trapping stores, and writing through a read-only view is rejected by the type checker.

Bracket indices and slice endpoints, and the start and count in `subslice`, accept integer operands. Bounds checks use the full mathematical value of the operand, including both words of a `u128`. A negative signed operand is out of range. Bracket slices accept `0 <= lo <= hi <= len`, including an empty slice at the end. The named form accepts `0 <= start <= len` and `0 <= count <= len - start`.

## 8. Symbolic extents

A view/span already carries a runtime length. Oak may additionally attach a compile-time **extent proposition** to that value without changing its runtime representation.

Conceptually:

```text
Extent(xs) = N
```

where `N` may be a constant, a compile-time value parameter, or a fresh symbolic extent inferred from program structure.

This is deliberately different from `[N]T`. An owned `[N]T` has representation-bearing fixed size and `N` participates in layout. A borrowed `[]T` or `[*]T` remains pointer + length (subject to target representation); its symbolic extent is a proposition about that value, not a new allocation shape.

Extent propositions may be introduced and propagated by operations whose semantics establish them. Examples include:

```text
Extent(view(array[N])) = N
Extent(slice(xs, a, b)) = b - a        when the bounds are established
Extent(left) + Extent(right) = Extent(parent)  for a proved split
```

A function may require relationships between extents without requiring dependent runtime representation. Surface syntax is not yet frozen; conceptually a same-length operation can require:

```oak
dot[N: u32]: (a: []f32 where len = N, b: []f32 where len = N): f32
```

When an operation returns a length that cannot be expressed using caller-visible symbols, the semantic result may introduce a fresh existential extent:

```text
exists N. []T where Extent(result) = N
```

The compiler may keep such existential extents internal until Oak has surface syntax that improves ordinary code.

The initial extent theory should remain intentionally small and decidable. Equality, constants, addition/subtraction, inequalities, and multiplication by known constants are sufficient starting points. Oak does not require general dependent typing to obtain useful size facts.

Extent facts may discharge bounds checks, establish same-shape preconditions, and strengthen disjoint-region proofs. Failure to prove an extent relationship must fail closed; the compiler must not guess from runtime coincidence.

## 8b. Borrows inside aggregates (implemented subset)

A record whose fields hold views or spans is itself a borrow. The first
increment admits exactly the lexical case the escape rule can already prove:

- A **local binding** of such a record type, initialized from a record
  literal whose borrow-carrying fields are each `view(&owner)` or
  `span(&owner)` of an owner in scope, a tracked read-only view binding (a
  local view or a view parameter), or a nested record literal of the same
  shape — or initialized as a copy of a binding admitted this way.
- The binding then **borrows every such owner**, one borrow per field path
  (`cursor.data`), with the same kind, region, and block depth a direct
  `view`/`span` binding would have: the owner cannot be written while a view
  field lives, a span field is exclusive, and the borrows end with the block.
- Every escape rule keeps the record in place: it is not returned, stored
  into an aggregate or global, reassigned, or passed to a function, and its
  borrow fields are not reassigned (`OAK-B0109` in each case). Its fields may
  be read and indexed (with the ordinary bounds check), and a view field may
  itself be passed on as a view.
- A span field taken from an existing span *binding* is not admitted (it
  would be a second exclusive path); take it from the owner directly.

A value of a sum type is a borrow where a payload stores one, and a
payload that names a type parameter stores what the instance's argument
is: `Plain[[]u8, u32]` with `Hold: A` holds a view. The parameter is read
by its declaration's scope and not by its spelling (`20-types.md` §11.0b):
under `Plain[u8, B]` with `Hold: u8` the payload of `Plain[[]u8, u32]` is
the view as well, and the escape rules above hold for it (`OAK-B0109`).
Which argument a payload takes where a constructor's result moves a
parameter is `30-adts-patterns.md` §9.4.

In the C backend a view or span field is the `{base, len}` struct the views
already lower to, placed by the natural layout with the emitted `offsetof`
and `sizeof` assertions. The interpreter stores the view object in the
record. Views in records that cross a call, are returned, or live in
storage remain the field-sensitive provenance work of
`roadmap-authority-resources.md` milestone 4 (e).

## 8c. Region-indexed borrowed returns (implemented)

Section 5's conservative rule rejects every function whose return type is
a view or span (`OAK-B0109`). Section 8b lets a record hold views, but only
inside the function that built it. Together they mean a zero-copy cursor
over a frame can exist but cannot be *handed back*: a decoder that finds a
record inside a buffer must copy it out or return indices for the caller
to re-index. The storage-engine evaluation named this first among the
features it needs, and the codecs spec lists borrowed decoded views as its
own pending relaxation of the same rule. This section is the normative text; the
"Increments" list at its end records what is implemented.

### What the proof already allows

`Oak.Escape` models scopes by lexical depth and proves two things about an
escaping borrow: `escape_local_owner_dangles` — a borrow whose owner lives
in the exiting scope cannot survive it — and
`escape_outer_owner_preserves_wf` — a borrow of a strictly longer-lived
owner may leave the scope rebound at the enclosing depth, and every
invariant holds. A function's parameters are exactly the owners that
outlive its body. A returned borrow whose provenance is a parameter is the
second theorem; a returned borrow of a local is the first. The rule below
is that distinction made syntactic, and nothing else changes in the
ownership model.

### Signatures

A borrowed return names the parameter region it borrows from. The
region is a type parameter written where type parameters go, and views and
spans take it as a second argument. Regions are **erased** before type
checking (`typechecker/regions.go`): a type parameter that occurs only in
region positions leaves the declaration, `View[T, R]` becomes `[]T`,
`Span[T, R]` becomes `[*]T`, and a region argument to a region-carrying
record is dropped; the structure is kept for the borrow checker. Nothing
at run time depends on a region, and a region-parameterized function is not
a template — it has one body and one C definition. `View` and `Span` are
the only types with a region parameter of the language's own. This section
gives a region to a function, and to a record below; whether a sum type
may carry one is not settled, and `Msg[R]: type = | Data: View[u8, R] |
End` is not erased. An application of `View` or `Span` whose second
argument is a type or a constant names no type: `View[u8, u32]` is an
error where it is written (`OAK-T1004`, `20-types.md` §11.0a). The
instance `View[u8, u8]` that `Msg[u8]` makes of that payload is the
compiled lanes' to refuse (`90-backend.md` §5b): the interpreter runs the
other variant.

```oak
frame[R]: (buf: View[u8, R], at: u32): View[u8, R]
tail[R]: (buf: Span[u8, R], from: u32): Span[u8, R]
```

`[]T` and `[*]T` stay the ordinary spellings and mean "a fresh region no
one else names". A signature that returns a view or span **elides** the
region when exactly one parameter is a view, span, or record carrying a
region of a matching element type: the return borrows from it.

```oak
frame: (buf: []u8, at: u32): []u8          // elided: borrows buf
split: (a: []u8, b: []u8): []u8            // rejected: name the region
```

Two or more candidate parameters, or none, require the explicit form.
The same elision holds for spans: a `[*]T` return with exactly one `[*]T`
parameter of that element type. Nothing is inferred from the body; the
signature is the contract the caller sees, and the body is checked against
it. A region names exactly one parameter; a span result cannot come from
a view region. A view result may come from a span region (increment 5):
at the caller it suspends the span while it lives, so no read-only borrow
ever stands beside a usable writable one on one owner.

A function declared inside a body (`10-syntax.md` §3) has a region as a
function of the package has, written or elided: its region parameters are
erased the same way, its body is held to the contract, and the result of
a call is a reborrow of the argument. Only the functions of the package
had their regions erased and their contracts read, each by its name. So a
region parameter of a function in a body stayed a type parameter that no
argument determines (`cannot infer type parameter R`), and the same
function without the parameter was refused where it is declared
(`OAK-B0109`), since its name gave the checker no signature; where the
package had a function of that name, the body's function was read with
the package's parameter types.

### The callee's obligation

The returned expression must be a borrow whose provenance is the named
region: the parameter itself, a `subslice`/`v[lo:hi]` of it, a view field
of a record parameter carrying `R`, or a view of the same provenance
threaded through a local binding. Returning a borrow of a local owner, a
borrow of a different parameter, or a borrow of unknown provenance is a
new diagnostic, `OAK-B0113` (returned borrow escapes its declared region),
with the provenance chain in the message as the other borrow diagnostics
do. `OAK-B0109` remains for signatures with no region at all — a view
return in a function with no candidate parameter has nothing to borrow
from and is rejected as today.

A span return is exclusive: while the result is live at the caller, the
argument's owner is suspended as by a reborrow (section 7). A view return
keeps the owner readable and unwritable.

### The caller's obligation

At a call whose return is region-indexed, the result is a **reborrow of
the argument** passed in that region's position: same owner, same kind
(view or span), and the argument's region when the callee's return is the
whole parameter or a subslice with folded bounds; otherwise the region is
unknown and fails closed for disjointness decisions (section 7). It is
bound at the caller's block depth and ends with the block, like any local
borrow. Storing it in a global, returning it from a function without a
matching region, or letting it outlive the argument's owner are the
existing rules applied to a borrow the checker already knows how to
track.

A result that is not bound is still a borrow. When the call is the value
a match inspects (`parse(buf) ? | .Ok(f) => ...`, which is also what
`f: Frame = try parse(buf)` lowers to, `10-syntax.md` §2d), the match
holds the result until its last arm ends, exactly as a binding declared
just before the match would (increment 7).

### Records carrying regions

A record type may take a region parameter and use it in its view and span
fields:

```oak
Cursor[R]: type = struct { data: View[u8, R], pos: u32 }
open: (buf: []u8): Cursor[R]               // elided: R is buf's region
advance: (c: Cursor[R], n: u32): Cursor[R]
```

Such a record is a borrow of `R`'s owner (section 8b) and now may be
passed to and returned from functions whose signatures carry the same
region, with the caller-side rule above applied per view field. `Cursor`
without a region argument is the section 8b local form: it cannot cross a
call. Storing a region-carrying record into a global or into a record
without the region stays rejected: there is no static region.

### Interpreter and backend

Nothing changes at run time. A view or span is the `{base, len}` pair it
is today, and a region is erased like a phantom type parameter. The
interpreter's view object already carries its owner; the backend's
`oak_view_T` already carries the base. The work is entirely in the borrow
checker's provenance tracking across the call boundary and in the
signature grammar.

### Proof obligations

`Oak.Escape` gains region labels: a live borrow records the region it was
drawn from, a function boundary is a scope whose parameters are the
outer-depth owners, and the theorem the rule instantiates is
`escape_outer_owner_preserves_wf` applied to a borrow whose region is a
parameter's. The new lemma is that the caller-side reborrow is
well-formed whenever the argument's borrow was: the result is bound no
deeper than the caller's scope and its owner is the argument's owner.
Subslices carry the region-coordinate translation of section 7 unchanged.

A region signature must account for every view or span that its parameter
or result can store. Type arguments are resolved in the scope of each
application. For example, a payload of type `Box[Box[T]]` carries the
descriptor stored in `T` through both boxes. An array of views inside a
generic payload still needs a destination lifetime. A separate tracked
view in the same record cannot satisfy that obligation.

Sealing an imported sum as an abstract type hides its constructors. Its
checked payloads still determine whether it stores a borrow, so sealing
cannot remove a lifetime obligation.

For borrow presence, a generic payload can store a descriptor of its own
or one supplied by an argument. If a combination of arguments introduces
a borrow, at least one of those arguments does so on its own.
`Oak.BorrowSources.solve_exact` proves this finite-graph decision agrees
with a finite unfolding under the full argument binding. The Go checker
uses this rule to examine at most one all-owned binding and one binding
per parameter in each nominal definition. The executable Go–Lean bridge
compares the two implementations on mutually recursive type definitions.

The current checker represents each borrow by a finite field path. It
declines recursive shapes with unbounded borrowed paths and stops after
65,536 visits in a single path enumeration. An incomplete enumeration
cannot authorize a region signature. `Oak.BorrowPathCoverage.paths_exact`
establishes completeness for successful enumerations in the finite shape
model. `paths_substitute` proves that looking up an argument in its
application environment agrees with substituting it throughout the payload.

### Increments

All the increments below are implemented; the list records the order
they landed and the shape each admits.

1. Elided single-candidate view returns: a `[]T` return
   with exactly one `[]T` parameter of the same element type (variadic
   functions excluded — the bundled view is call-lifetime storage). The
   callee's result must trace to that parameter — the parameter, a local
   bound from it, `subslice`/`view_as` of one, a slice expression over one,
   a conditional whose arms all trace to it, or another region-indexed call
   through its region argument — or `OAK-B0113` names what it borrows
   instead. At the caller, a binding initialized from such a call is a
   read-only reborrow of the region argument (a tracked view binding,
   `view(&owner)`, a subslice or slice of one, or a nested region-indexed
   call; a span argument or an untraceable one is `OAK-B0113`), bound at
   the caller's block depth with an unknown region. Signatures with two
   candidates or none keep `OAK-B0109`. `Oak.Escape.return_param_borrow_wf`
   is the callee's theorem and `Oak.Escape.reborrow_wf` the caller's.
   Executed in both realizations (`compiler/e2e_borrowed_returns_test.go`).
2. Explicit `[R]` regions on functions with the `View[T, R]`/`Span[T, R]`
   spellings, choosing among several candidate parameters
   (`pick[R]: (a: View[u8, R], b: []u8): View[u8, R]`); span returns, elided
   or explicit, whose result at the caller is a reborrow of the argument
   span — the argument is suspended while the result lives (`OAK-B0107`)
   and usable again when it leaves scope. Signature validation is
   `OAK-B0113`: a return region naming no parameter, or two, or a view
   result from a span region. Executed: `compiler/e2e_region_returns_test.go`.
3. Region-carrying records (`Cursor[R]: type = struct { data: View[u8, R],
   pos: u32 }`, initially one region per record): a function whose signature
   gives a record parameter a region receives its borrow fields as borrows
   (`c.data`) and may pass them on, subslice them, or build and return a
   record in the same region; a returned record's borrow fields are traced
   like any result, and at the caller each field of the bound result is a
   reborrow of the region argument's sources of that field's kind. A
   section 8b local record whose borrows are tracked may be passed to a
   region-declared parameter; a record parameter without a region keeps
   `OAK-B0109`. Executed: a cursor opened, advanced through nested calls,
   and read, with the owner write while it lives rejected.
4. ADT payloads and match bindings. A region may be carried by an ADT
   whose payloads hold borrows — `Result[Frame[R], E]`,
   `Option[View[u8, R]]` — in parameters and returns alike. Borrowed
   storage is named by **path**: record fields by name, a variant's payload
   as `$Variant` (`r.$Ok.payload`), so the bound result of a call reborrows
   the region argument once per path, and a match arm's payload binding
   (`r ? | .Ok(f) => ...`) reborrows the scrutinee's paths under that
   variant for the arm only — `f.payload` is a borrow inside the arm, and
   the arm releases that reborrow on exit. Any other live loans still
   protect the owner. A returned variant traces its payload; a bare
   variant carries nothing. Provenance is traced statically when the
   lexical borrows have already dropped: a value assembled inside nested
   conditionals is followed through the locals' declarations, record
   literals, and payload bindings back to the region's owners, always as
   a superset of what the value can hold. Separate match arms may reuse
   a payload name. Each use traces to the scrutinee and variant of its
   own arm. A payload may also bind the name of the scrutinee or an
   enclosing descriptor. Within the arm that name denotes the payload.
   The enclosing loan still protects its owner and is visible under its
   original name after the arm ends. A slice of an inline array copied
   into a payload binding borrows the local copy and cannot escape. A slice of an array field
   reached by indexing a caller's view or span borrows the caller's
   storage. Strings and unions of borrows are outside the path form and fail
   closed. The derived decoder returns views through named records in
   both realizations (`71-codecs.md` §13a). The C backend currently lacks
   specialization for direct view type arguments such as `Boxed[View[u8,R]]`.

5. A view result from a span region, including an array field of one of
   the span's elements (2026-10-05). `run[R]: (s: Span[Ring, R], dom:
   u32): View[u64, R]` may return `view(&s[dom].slots)[lo:hi]`: the
   callee's result traces through the element field to the span
   parameter (`elementFieldBase`), and at the caller the bound result is
   a reborrow of the span argument — the subslice reborrow of section 7 —
   that suspends the span while it lives (`OAK-B0107` on any use of it),
   its view type making it read-only (a store through it is a type
   error). A ring buffer's consumer reads its visible run in place and
   releases it after the view's block ends, with no copy: the returned
   view's base is the slots' own storage. The OS pilot's ring
   (OAK-REQUEST #15) is the case; field-disjoint borrows (holding the view
   while writing another field of the same element) are not part of this
   increment. Executed in both realizations and the interpreter
   (`compiler/e2e_region_view_from_span_test.go`), with the span written
   while the view lives, a write through the view, and views of a local or
   another parameter rejected. The proof is `Oak.Escape.reborrow_wf` for
   the caller's reborrow, unchanged: the derived borrow is the existing
   subslice reborrow, read-only by its type.

6. Multiple-region read-only records (2026-10-06). Independent fields
   retain independent region contracts through construction, projection,
   nested records, calls, returns, ordinary type specialization, and qualified
   package calls:

   ```oak
   Parts[A, B]: type = struct {
     header: View[u8, A],
     payload: View[u8, B]
   }
   parts[A, B]: (a: View[u8, A], b: View[u8, B]): Parts[A, B] =
     Parts { header: a, payload: b }
   payload[A, B]: (p: Parts[A, B]): View[u8, B] = p.payload
   ```

   The type checker preserves a map from each borrowed field path to its
   instantiated region before erasure. Each returned field must trace to
   exactly one parameter borrow path bearing that region. Swapped fields,
   local owners hidden behind bindings or calls, missing provenance, and
   ambiguous source regions fail with `OAK-B0113`. Every conditional result
   arm is checked. The caller binds one existing read-only borrow per result
   field; projecting only `payload` retains only its owner, including when
   the aggregate is a temporary. The aggregate binding itself keeps all its
   fields borrowed until its lexical scope ends.

   This increment requires explicit regions and read-only view sources.
   Mutable fields or sources, multiple source paths sharing one return
   region, ADT wrappers around multiple-region records, and untraceable
   derived expressions fail closed. Region arguments remain erased: records
   contain their ordinary view descriptors, with no runtime region state.
   Tests execute emitted C and the interpreter and cover nested records,
   reordered region arguments, forwarding packages, both owners' write
   protection, and unrelated-owner release
   (`compiler/e2e_multiple_regions_test.go`). The existing owner/reborrow
   rules apply field by field; no new implementation-refinement proof is
   claimed for the field-path traversal.

7. The value a match inspects (2026-11-29). A match evaluates its
   scrutinee once (`30-adts-patterns.md` §5) and keeps the value until
   its last arm ends. An arm's binder is a copy of the whole value or of
   one payload, and a view or span in the copy still addresses the owner
   the scrutinee borrowed. A scrutinee that is a binding, or a field of
   one, is held by that binding for the binding's own block (increment
   4). A scrutinee that is a temporary carrying borrows is held by the
   match:

   ```oak
   parse(view(&data)) ? | .Ok(f) => {
     data[1] = 99            // OAK-B0103: f.payload views data
     u32(f.payload[0])
   } | .Err(e) => u32(0)
   ```

   The temporary's borrows are taken as a declaration of the same value
   would take them: a region-indexed call reborrows its region argument
   path by path, a view or span expression borrows what it denotes, and a
   record literal of the section 8b form borrows field by field. They are
   live in every arm, whether or not the arm binds anything, and they end
   with the match. While any arm runs, the owner cannot be written
   (`OAK-B0103`) or spanned (`OAK-B0105`), no view can be taken beside a
   span the value carries (`OAK-B0104`), and a span passed as the region
   argument stays suspended (`OAK-B0107`). After the match the owner is
   free again. A temporary of a type that carries no view or span holds
   nothing: the arguments of the call that produced it were released when
   it returned. A string temporary is outside this rule: the conversions
   that give a string an owner are admitted only as the initializer of a
   named binding (section 12), and that binding holds the loan.

   `try` nests the rest of its block into the `Ok` arm (`10-syntax.md`
   §2d), so `f: Frame = try parse(view(&data))` keeps `data` borrowed to
   the end of that block, as the binding `f` would if it were declared
   from the call directly. `_ = try parse(view(&data))` holds it as long:
   the lifetime is lexical (section 4), not a liveness analysis.

   A temporary whose borrows no rule traces is rejected at the scrutinee
   with `OAK-B0109`: a conditional or a block that builds an aggregate
   (`(c ? parse(a) | parse(b)) ? ...`), a variant literal, a field of a
   call's result. Match a region-indexed call or a binding made from one,
   or move the conditional outside the match. A conditional between views
   or spans is traced as a declaration traces it (section 2), one loan
   per alternative.

   Every binder reborrows the part of the scrutinee it names, for its arm
   only: a variant's payload (increment 4), the payload below nested
   variants (`.Some(.Ok(f))` takes the paths under `$Some.$Ok`), and the
   whole value for a catch-all (`| other => ...`). A binder's views can
   therefore be sliced, bound, and passed on inside the arm, and a
   writable path of the scrutinee is suspended while a binder that copies
   it is live. Returned-borrow provenance is unchanged: only a direct
   variant payload traces statically to its scrutinee.

   The rejected forms, including the two programs of the review that
   read a write through a read-only view, and the accepted ones executed
   in emitted C and in the interpreter with equal results:
   `compiler/scrutinee_borrow_test.go`, `borrowchecker/scrutinee_test.go`.
   No Lean statement is claimed for this increment: it places the
   existing reborrow (`Oak.Escape.reborrow_wf`) at a scope the checker
   did not open before, and changes no decision procedure.

What stays rejected: borrows in globals and statics, borrows in records
without a region crossing a call, a returned borrow whose provenance the
checker cannot establish, a temporary carrying borrows that a match
inspects and no rule traces, an ambiguous region source, mutable
multiple-region records, and any borrow outliving its owner. Qualified
package calls are elaborated to the declaration identity before region
erasure. Ordinary imports preserve explicit and elided return contracts,
including forwarding through another package; the module regression covers
region records, owner-write rejection, span suspension, and local-owner
escape (`compiler/e2e_module_regions_test.go`). Abstract sealed signatures
and indirect region-polymorphic callable values are outside that coverage.

## 8d. Scalar views of record views (implemented)

A record whose fields are all one scalar type is, by its natural layout,
a run of that scalar: `Row: type = struct { q: [2]f32, k: [2]f32, v: [2]f32 }`
is six `f32` in declaration order, with no padding. `view_as[U](rows)`
names that fact:

```oak
cache: [3]Row = [ ... ]
flat: []f32 = view_as[f32](view(&cache))          // 18 f32, the same storage
ks: Tensor2 = tensor_strided(flat, 3, 2, 6, 1, 2)   // k across positions, no copy
```

- **Rule.** The source is a view `[]R` of a declared record. Each
  field must be a scalar of type `U` or a nonempty fixed array `[N]U`,
  where `U` is a fixed-width integer or floating-point scalar supported
  by the cast. In declaration order, the fields must occupy a contiguous
  sequence of `K` scalars including across adjacent records. The checker
  applies the record and field layout attributes and rejects interior or
  tail padding. The record alignment or the source view's explicit
  alignment must guarantee the natural alignment of `U`. For example,
  two `u32` fields in `struct(align: 8)` are dense and aligned. Raising
  that record to alignment 16 introduces eight bytes of tail padding.
  A packed record of two `u32` fields needs an alignment guarantee of
  at least four bytes.
- **Access and refinements.** The record's fields must be visible to
  the package performing the cast. The target `U` must be a base scalar
  type. A refined target is rejected even when every field holds that
  refinement (`OAK-T0604`, `20-types.md` §12). A read-only view can
  expose a refined field or fixed-array element at its base type.
  A writable span requires every field element to have exactly the base
  type `U`. A record's own span can write refined fields through their
  declared types.
- **Length and evaluation.** The source expression runs once. The cast
  yields a `[]U` over the same storage when `len(rows) * K` fits in a
  `u32`. A larger length traps at the cast. A zero-length view stays
  empty. A nonempty view with a misaligned base traps before any scalar
  access. No borrow the checker admits has one: an owned array that an
  outer packed record embeds at an unaligned offset is not borrowed (§2a).
  The check stands for a base from outside the checker's reach, such as a
  descriptor foreign code built. The writable form `span_as[U](s)` applies
  the same rules to a span `[*]R` and yields `[*]U`. A direct
  `span_as[U](span(&owner))` holds the exclusive loan of `owner` until
  the scalar span leaves scope. The interpreter rejects this writable
  form because it does not represent its aliased storage.
- **Borrowing.** The scalar view is a view of the same owner — of the
  named view's owner, or of `owner` in `view_as[U](view(&owner))` — with
  the same rules as `view(&owner)`: the owner cannot be written while it
  lives, and it ends with its block. Region records take it as any view
  (`tensor_strided`, `tensor_of`).
- **Lowering.** The generated C passes the descriptor by value, checks
  `rows.len <= UINT32_MAX / K` and the base alignment, casts the base to
  the scalar pointer and multiplies its length by `K`. An empty descriptor
  with an unaligned base uses a null scalar pointer. The layout assertions in
  `40-records.md` check the chosen C layout. The interpreter reads the
  fields in declaration order. The Lean extraction checks the maximum
  source length before flattening the fields into an array. The interpreter
  and the extraction represent arrays as values and model aligned storage
  (`95-extraction.md`). `Oak.ViewRefinement.scalar_flat_fits` and
  `scalar_flat_get` prove the length guard and the row/lane indexing rule
  for a fixed number of scalars per row.

This is the ml pilot's F6 — the `[q | k | v]` cache row as a record, `k`
across positions as a column view of a field — with the stride arithmetic
in the type rather than in an emitter.

## 8e. Live instances behind a span (implemented)

Several live instances of a stateful record — three regimes of one ported
machine, each with a large pool — are an owned array of the record and one
span over it, mutated and read **in place** through the span's elements:

```oak
Stage2: type = struct { pool: [65536]u32, count: u32 }

step: (s: [*]Stage2, dom: u32, v: u32): () {
  s[dom].pool[s[dom].count] = v          // a store through the element
  s[dom].count = s[dom].count + u32(1)   // a field write in place
}

main: (): i32 {
  doms: [3]Stage2
  true ? {
    s: [*]Stage2 = span(&doms)           // the span lives for this block
    step(s, 0, 7)
    step(s, 2, 9)
  }
  i32_bits_u32(doms[2].count)            // the owner is readable again
}
```

Nothing is copied: an element store is a checked store through the
span's base, a field write is an lvalue path, and a field **read** through
a span or view element (`s[dom].count`, `v[i].count`) selects the element
in place — the backend never returns a record element by value from a
checked helper (`90-backend.md` §8). Binding a whole element to a local
(`st: Stage2 = s[dom]`) is the explicit copy the value semantics of §9
name, and the one to avoid for a large record. The span is a writable
borrow of the whole array under the rules above: it ends with its block,
the owner is not read while it lives, and a function that takes `[*]T`
mutates the caller's instances for the span's duration. This is the
"mutable reference to N instances" of a ported module; no new construct is
needed for it (the OS pilot's R1).

## 9. Move/consume and resource flow

Owned aggregates (`[N]T` and resolved records) retain explicit value semantics in v1: binding or passing one is an explicit-cost copy, never a hidden allocation and never an ownership transfer.

Resource types — handles with unique custody, arenas, files, device submissions, or other non-duplicable values — add a distinct **consumption** operation. Consumption is a semantic flow fact, not a spelling of ordinary mutable borrowing and not necessarily a distinct nominal type constructor.

Conceptually, a parameter or operation may consume a resource:

```oak
fn close(file: consume File): ()
fn submit(buffer: consume Buffer[CpuOwned]): Buffer[DeviceOwned]
```

Exact surface syntax is not frozen. The normative semantics are:

- after a value is consumed, that value cannot be used again;
- any alias whose authority depends on the consumed value is also invalid for later resource access;
- a resource cannot be consumed while an incompatible live borrow depends on it;
- consuming an input and proving that an output is alias-free are separate facts;
- consumption does not imply allocation, copying, or destruction unless the operation separately specifies those effects;
- safe control flow must establish that every reachable use occurs before consumption or on a path where consumption did not occur.

Resource callable metadata may additionally classify parameters as shared-borrowed,
mutable-borrowed, or consumed without freezing source syntax. These modes impose a
call-local alias compatibility rule over explicitly mode-marked resource arguments:

- two shared-borrowed arguments may identify the same resource authority class;
- if either marked argument is mutable-borrowed or consumed, those two arguments
  must identify distinct resource authority classes;
- mutable-borrowed exclusivity ends when the call ends and does not consume the
  caller's resource authority;
- a consuming parameter invalidates its authority class only after the call has
  passed all call-local authority checks;
- a call rejected because marked arguments alias has not occurred semantically,
  so it must not consume any argument or cause derivative use-after-consume errors.

This rule is defined over resource provenance/alias classes rather than variable
spelling: passing two different names for one authority is still an alias conflict.
Unmarked resource parameters retain their ordinary semantics until a semantic or
ABI contract explicitly assigns an authority mode. `OAK-B0112` reports violations
of this call-local exclusivity rule.

The executable model normalizes consumed modes and legacy consumption metadata to
one contract. Conflicting metadata is rejected. A successfully checked call whose
contract establishes fresh result authority may be passed directly as a resource
argument; naming that result first does not change its exclusivity semantics.
Rejected calls do not establish fresh results. Valid nested-call effects are not
rolled back when a surrounding call is rejected.

**Reassignment** of a resource binding is tracked by provenance rather than
rejected: `alias = h` makes `alias` denote `h`'s authority from that point,
so a later exclusive pairing of the two names is an alias conflict and
consuming through either consumes both; `h = open(..)` from an operation
that returns fresh authority gives `h` a new live class and revives no old
alias of the class it left; any other resource-valued right-hand side gives
the name unknown provenance, and later exclusive or consuming use of it
fails closed. The class a name leaves keeps its state and its other
aliases. A rebound parameter's entry authority governed its old value, not
the new one. Shadowing an outer resource binding in an inner block is rejected
by the no-shadowing rule (`83-modules.md` §7), so an inner binding can never
touch an outer authority. Across a control-flow join, a name whose
provenance differs between paths is unknown afterwards, so branches cannot
manufacture disjointness.

**Projections and aggregate writes.** A record built from a literal gives
each resource-typed field the provenance of its initializer: `b: Box = Box
{ inner: h }` makes the path `b.inner` an alias of `h`, so consuming
through either consumes both and pairing them exclusively conflicts; a field
initialized from a fresh-return call is its own authority; any other
initializer leaves the field with unknown provenance. A `Buffer` field
(`92-ffi.md` §2.8.6) is the strict form of this rule: the literal takes
the buffer binding by name and consumes it, and consuming through the
path consumes the record. Paths extend through
nested records (`p.left.inner`) and through a record copied from a named
record. A projection in use, argument, or consuming position is a use of
that field's authority, not of the whole record. An aggregate write
`b.inner = g` rebinds the path exactly as a binding is rebound, and a
whole-record reassignment `b = c` rebinds every path to `c`'s. The fields
of a record without provenance — a parameter, a call result — stay
untracked: exclusive or consuming use of them fails closed, because
distinct fields are never assumed to be distinct resources without
provenance saying so. Array elements are never tracked (indices are not
static). Unknown provenance and known consumed authority are distinct
diagnostic causes. A conflict
involving an unknown argument must identify that argument, including when it is a
shared participant paired with a tracked exclusive participant.

**Callee-entry authority.** A function's own resource contract also governs
its body. Each mode-marked resource parameter enters with exactly the
authority its mode grants: a `borrowed` parameter enters with shared
authority and may be read and forwarded to shared-borrowed positions, but
may neither be passed to a mutable-borrowed position nor consumed; a
`borrowed-mut` parameter may be forwarded to shared and mutable positions but
never consumed; a `consumed` parameter enters with full authority, usable
until its own consumption. An alias of a parameter carries the parameter's
entry authority, so renaming does not launder it. A call that forwards a
parameter beyond its entry authority is rejected with `OAK-B0114`, has not
occurred semantically (it consumes nothing and establishes no fresh
result), and the diagnostic names the parameter declaration and the
offending argument. A borrowed or borrowed-mut parameter is also never
**retained**: returning it (or an alias of it) as the function's result,
directly or through a block or match arm, or storing it in a record or
array literal, is rejected with the same code — the caller keeps custody
of a lent resource, and only consumption transfers it, so a consumed
parameter may be returned. Unmarked parameters keep their ordinary meaning
until a migration rule is chosen. These are the forwarding and retention
increments of the authority roadmap's milestone 1
(`docs/notes/roadmap-authority-resources.md`); escape of storage borrows
(views and spans) remains `OAK-B0109`.

**Contracts across callable boundaries.** A contract belongs to a function's
semantic identity, not to the spelling of a call. A function value
initialized from a global function (`shutdown: (Handle) -> () = close`)
carries that function's contract: calling through the value consumes or
borrows exactly as the direct call would, and invalidates the caller's
aliases the same way. A function value of unknown provenance — a
function-typed parameter, a closure literal, a value that was reassigned —
has an **unknown** contract, and an unknown contract is not an empty one:
passing a resource through such a value is rejected with `OAK-B0115`
rather than treated as harmless. A value initialized from a function with
no contract keeps the ordinary (unmarked) meaning. A contract declared for
a generic template holds for every specialization: the specialized call
sites and the specialized bodies are checked under the template's modes,
so monomorphization cannot lose a mode. **Receiver authority is its own slot.** A method's receiver carries a mode
of its own — `borrowed`, `borrowed-mut`, or `consumed` — declared beside
the explicit parameter modes and never shifting their indices: argument 0
of `fn (h: Handle) merge(other: Handle)` is `other` whether or not the
receiver is marked. At a call `h.merge(g)` the receiver participates in
call-local exclusivity like any argument (a mutable receiver and a borrowed
argument naming one resource is `OAK-B0112`, labeled "receiver"), a
consuming receiver invalidates the caller's handle after the call, and the
method body is checked under the receiver's entry authority (a borrowed
receiver cannot be consumed or retained inside the method). In SemIR the
receiver mode is the `resource.borrow`/`borrow-mut`/`consume` effect with
the parameter `receiver`. A receiver mode is valid only on a method whose
receiver type is a resource type.

**Contracts on function types.** A function-typed parameter may carry a
**callable contract**: the resource modes (and fresh-return fact) required
of any function value passed for it, declared beside the parameter modes of
the enclosing callable. At a call, the function value passed must carry
that contract by **exact normalized agreement** — a consuming function does
not satisfy a borrowed requirement, a function with no contract does not
satisfy a requirement with any mode, and a value of unknown provenance
satisfies none; mismatches are `OAK-B0116`, and the rejected call has not
occurred. Inside the callee, a call through the contracted parameter uses
the declared contract: `op(h)` borrows or consumes exactly as declared, and
forwarding `op` to another contracted position compares the two contracts.
In SemIR the requirement is the `resource.callable-borrow`,
`callable-borrow-mut`, `callable-consume` (`arg:N`, `param:M`) and
`callable-return-fresh` (`arg:N`) effects. Nested callable contracts
(functions of functions) and ownership variance are not admitted until
their substitutability laws are specified.

**Result identity.** A resource-returning operation's contract also states
what its result *is*: **fresh** authority (a class no caller name shares,
the existing fact), an **alias** of exactly one argument (the same
authority class, no wider permission), or unstated (unknown, which fails
closed as today). The two facts are exclusive; an alias declaration names a
resource-typed parameter of a resource-returning callable, and anything
else is a declaration error. Both sides are held to the claim. The
callee's body is validated against its own result contract: a fresh-return
body may not return a parameter or an alias of one on any path, and an
alias-return body must return the declared parameter's authority on every
path, directly or through a local alias or a nested alias-returning call;
a violation is `OAK-B0117`, which names the function, the declared
identity, and the offending returned name. Because an alias result hands
the caller a second name for an authority it already holds, returning the
aliased parameter is not retention even when it is borrowed, so
`peek: (borrowed h) -> alias of h` is accepted where the same body without
the declaration is `OAK-B0114`. At the call site an alias result carries
the argument's provenance: binding it, rebinding a name to it, storing it
in a record field, or passing it directly as a nested argument gives that
position the argument's class, so an exclusive pairing of the result with
its source is `OAK-B0112` and consuming either consumes both. When the
operation also consumes the aliased argument, every prior name of the
class is dead and the result is its only surviving name; the caller tracks
it as a new class, which is indistinguishable from fresh authority. An
alias of an argument without tracked provenance has unknown provenance.
In SemIR the fact is the `resource.return-alias` (`arg:N`) effect beside
`return-fresh`. Freshness and aliasing say nothing about the lifetime of
backing storage: a borrowed *view* result is governed by section 8c.

**Borrowed results.** The third result identity is a **shared borrow of
one or more arguments**: the result is its own authority (distinct from
the arguments for exclusivity, so all may be read side by side) that
*depends* on those arguments' owners for as long as the binding that
holds it is in scope. The declaration names a non-empty set of arguments
without repetition, each of which must be `borrowed` or `borrowed-mut` —
a borrow of consumed or unmarked input is not admitted — and is exclusive
with fresh and alias; in SemIR it is one `resource.return-borrow`
(`arg:N`) effect per argument. A borrow is the most conservative claim a
result can make, so the callee's body may return any declared parameter,
an alias or dependent of them, or a value with no provenance from any
other tracked resource (a fresh result, an independent local, a record
literal that mentions no other resource); it may not return authority
derived from an undeclared parameter, a borrowed result whose owners the
declaration does not cover, or a value of unknown provenance
(`OAK-B0117`). Declaring more origins than the body needs is admitted
(the caller is merely more restricted); declaring fewer is the lie the
rule exists to catch. At the call site the result depends on the union of
the declared arguments' root owners — a borrow of a borrowed result
depends on that result's owners, and a borrow of a record projection
depends on the field path, so writing the field or the whole record while
the dependent lives is rebinding an owner — and one declared argument
without tracked provenance leaves the whole result unknown, which fails
closed: a dependency cannot be partially proven. A temporary borrowed
result passed directly as an argument takes part in the call's
exclusivity check with its owner set: it is distinct from every other
argument except its owners and their aliases. While a dependent lives,
all of the following are rejected
with `OAK-B0118`, and the rejected call or statement has not occurred:
passing the owner, or an alias of it, to a borrowed-mut or consuming
position; rebinding the owner; passing the dependent, an alias of it, or a
temporary borrowed result to a borrowed-mut or consuming position;
storing a dependent or temporary borrowed result in a record or array
literal (borrowed values in aggregates await stage (e)); returning a
dependent or temporary borrowed result from a function whose own
contract does not declare its result a borrow of the parameter the value
depends on (a contracted wrapper preserves the dependency, and returning
the declared parameter itself is not retention); and rebinding a binding
to a borrowed result whose owner, or whose own binding, lives in an inner
scope, which would let the result outlive what it depends on. Rebinding a
dependent releases its old dependency. Control-flow joins keep every
dependency established on any path — a conservative set, never fresh
authority. Loops join successive backedges until both authority and the
tracked dependency/permission facts stabilize; a fixed number of probes
is not used as evidence of convergence. A rejected traversal stops early.
The condition contributes an exit state after its effects, including when
the body runs zero times. A path that leaves a
loop through `break` does not fall through to its branch's join; its
authority state joins the loop's exit, so a close placed before the break
(as `defer` places it) is seen on exactly the paths it runs on. Freshness never
proves backing-storage lifetime, and a borrowed result says nothing about
storage either: it is an authority dependency between opaque resources.
**Mutable reborrows.** A borrowed result whose every origin is
`borrowed-mut` may be declared a **mutable reborrow** (SemIR
`resource.return-borrow-mut` per origin; mixing shared and mutable origins
on one result is an error, and a mutable reborrow can never be minted
from a shared borrow — a shared dependent or temporary passed to the
borrowed-mut origin is `OAK-B0118`). The result carries mutable
authority: it may be passed to borrowed and borrowed-mut positions and
reborrowed again, shared or mutable, with the same owners. Everything else
a shared borrowed result may not do, a mutable one may not do either. The
difference is on the owner's side: while a mutable reborrow lives — the
lexical scope of its binding, or the call for a temporary passed directly
as an argument — its owners and their aliases are **suspended entirely**:
any use (a read, a projection, an argument in any position, rebinding,
return) is `OAK-B0119`, and they are usable again when the scope ends.
Aliases and rebinding carry the permission with the dependency. Body
checks admit narrowing and reject widening: a shared-borrow contract may
return a mutable reborrow, but a mutable-reborrow contract returning a
shared dependent or temporary of the declared origins is `OAK-B0117`.
Suspension is lexical, not use-based: the owner is not freed by the
reborrow's last use, only by its scope's end, so a body that needs the
owner back finishes with the reborrow in an inner scope.

**Borrowed values in aggregates.** A borrowed result — a dependent
binding, a dependent field path, or a temporary borrow-returning call —
may be stored in a record field when the record's binding does not
outlive any owner the value depends on: an owner bound in an inner scope
would be gone first, so that destination is `OAK-B0118`. The field path
then becomes a dependent with the same owners and permission (a mutable
reborrow in a field suspends its owners through the path), so projections
of the field are uses of the borrowed authority and the owner stays
protected while the record's scope lasts. Whole-record copies and writes
(`k = h`, `Outer { h: h }`, `k.h = h`) carry each borrowed field's
dependency to the new paths under the copy's own lifetime, and rebinding
a record or writing a field releases what it held. A record holding a
borrowed result cannot **escape** the function: passing it, or a record
literal mentioning a dependent, to any call — contracted or not — is
`OAK-B0118`, and so is returning it, because no contract yet describes a
dependency carried by a field. Array elements are never tracked, so a
borrowed result in an array literal stays rejected.

**Resources through aggregates.** A resource held inside an aggregate is
a **path**: a record field is `root.field`, an ADT payload is
`root.$Variant`, and paths compose through nested records and ADTs,
including generic instantiations such as `Option[Handle]` and
`Result[Handle, E]`. Paths are tracked like named resources. Construction
binds them: a variant expression gives the chosen variant's payload path
its payload's provenance (alias, fresh, borrow, dependent) and leaves the
other variants' paths absent, a record literal binds field by field, and a
contracted call's result fact applies to every path of an aggregate result
(fresh registers each as a new class, alias makes each an alias of the
argument, borrow makes each a dependent). **Matching** extracts without
copying: a variant pattern descends into `$Variant`, and a binding pattern
aliases its name to the path it stands for, so **inspection** (borrowed
use of the binding) leaves the source usable while **extraction**
(consuming the binding) consumes the location — matching the same value
again then reads a consumed location (`OAK-B0111`), which is the
whole-value move discipline: partial-field states are not modeled, and a
payload of unknown provenance cannot be consumed (fail closed). A
scrutinee that is a contracted call binds by its result fact; wildcards and
literals bind nothing; a payload binding lives for its arm. A resource
returned inside a variant (`.Ok(h)`) is returned, so retention and result
contracts see it. **Aggregate parameters** are governed by their
contracted mode path by path: every resource path below a `borrowed`,
`borrowed-mut`, or `consumed` aggregate parameter enters with that
authority as a tracked class, and two paths of one such parameter are
never assumed distinct — pairing them exclusively fails closed
(`OAK-B0112`) because field names alone prove nothing about the resources
they hold. An unmarked aggregate parameter keeps unknown paths. At call
sites an aggregate argument takes part once per path, consuming it moves
every path, and forwarding is checked per path. Contracts may therefore
name parameters and results whose types contain resource paths, not only
nominal resource types, and a contract declared on a generic template
governs every specialization's payloads. Not yet admitted: borrowing from
or aliasing an aggregate argument as a whole (the result is unknown, fail
closed), array element provenance, and partial-field states after a move.

**Terminal-state obligations.** A protocol may declare **terminal
states** (`112-protocols.md` §5). A resource of such a protocol that a
function **owns** — a fresh result, a local root, a fresh aggregate path,
or a `consumed` parameter of a function that is not itself a closer — must
reach a terminal state on every path before its last name leaves scope.
Custody passes on, and the obligation with it, when the resource is
returned (bare, inside a variant, or inside a returned aggregate), handed
to a consuming operation, or aliased to a name that outlives the scope;
whichever name survives carries the obligation. At the end of every
scope — a block, a match arm, the function itself — each owned name bound
in it whose class is still live and not transferred is `OAK-B0120`; a
class consumed on some paths only is `OAK-B0120` as well (closing on one
branch is not closing), and rebinding the only live name of an owned
resource loses its custody the same way. The closers are the transitions
into terminal states, and the diagnostic names them; a closer's own
consumed parameter owes nothing more, since the transition is the terminal
step. Borrowed parameters, borrowed results, and values of unknown
provenance carry no obligation (the caller, the owner, or nothing known
holds custody). Because consumption already forbids later use, there is
no double cleanup after a transfer and no cleanup of a moved field. In
SemIR the obligation is the protocol guarantee named `terminal`,
`eventually(S1 or S2 ...)`. A protocol without terminal states keeps
today's meaning: its values may be dropped in any state. `defer close(h)`
(`10-syntax.md` §4b) is the idiomatic way to discharge an obligation: the
close runs at the block's end on every exit, including `break`, and the
analysis sees it there. Not yet specified: what dropping does
(destructors), and cleanup made auditable in generated C.

With this, milestone 4 of the authority roadmap (stages (a)–(e)), the
first increment of milestone 5, and the first increment of milestone 6
are implemented for opaque resources. Open follow-ups: contracts on
record-typed parameters and results that
carry borrowed fields, and array element provenance.

**Source spelling.** Every fact above — parameter and receiver modes, the
three result identities, and callable contracts on function-typed
parameters — is written on the protocol's `via` line
(`112-protocols.md` §5.1): `via cursor_of(borrowed a): borrow a`,
`via mut_cursor(borrowed mut a): borrow mut a`, `via peek(borrowed h): alias h`,
`via open(): fresh`, `via with_each(op(borrowed), borrowed h)`, and
`via Handle.close(consumed receiver)` for a method. The clause elaborates to
the same SemIR effects this section names, so nothing here depends on
which path declared the contract.

**Trusted result claims.** A result identity marked `via unsafe` is an
assumption rather than a validated claim: the body is not held to it
(`OAK-B0117` is not raised for that callable), and the caller classifies
the result from the declared identity exactly as it would a validated one.
Nothing else changes — callee-entry authority and retention, call-local
exclusivity, dependency and suspension are all still checked — so the
marker admits exactly one thing: a body whose returned value the checker
cannot relate to the claim (a cursor built over an arena through raw
storage, an asm-backed accessor). It is the visible unsafe boundary for
result identities, recorded as `resource.return-trusted` in SemIR.
`Oak.ResourceResult` proves that the trusted judgment accepts every body,
that the untrusted one is exactly body admission, and that the caller's
classification is independent of the flag.

**Formal model.** `Oak.ResourceResult` (`spec/lean/Oak/ResourceResult.lean`)
states the body-admission rule of `OAK-B0117` over abstract return
provenance and proves the laws the checker relies on: freshness cannot be
manufactured from a parameter or a dependent; an alias claim is exact; a
borrow never admits unknown provenance; declaring more origins admits every
body the smaller set admitted (`borrow_monotone`), which is why declaring
more than the body needs is safe and declaring fewer is the lie; an
alias-admitted body and a tracked fresh-admitted body are borrow-admitted;
a mutable reborrow narrows to a shared borrow and a shared dependent never
widens into one. On the caller's side it proves, over `Oak.ResourceFlow`,
that an alias result is the argument under a second name (consuming either
consumes both) and that a fresh result's consumption leaves every other
name as usable as before. For callable contracts it proves that exactly
agreeing contracts commit the same caller state and that substituting a
consuming value for a borrowed requirement would not (`OAK-B0116` is not
vacuous). The model states the rule, not the walker that computes
provenance from the body; implementation correspondence is by the tests.

Imports and sealing cannot erase modes: a protocol declared in one package
(`112-protocols.md` §5, `via close(consumed h)`) is elaborated with the
program's internal names, so the same contract governs every importer's
calls — qualified, open, selective, or through a sealed signature — and the
diagnostics name the qualified spelling.

The callable-boundary audit and proposed result provenance/lifetime relationships
are recorded in [`../resource-contracts-and-results.md`](../resource-contracts-and-results.md).
These proposals do not relax the current borrowed-return restriction.

The checker should track alias classes or equivalent provenance so that consumption invalidates the relevant authority rather than merely one variable name. Copyable values remain outside this rule unless their type/protocol explicitly opts into resource semantics.

`OAK-B0111` is reserved for use after consumption. Its diagnostic must show the consume site, the later use, and any relevant alias/provenance chain that explains why the later name lost authority (`15-diagnostics` section 6).

## 10. Raw pointers

Raw pointers do not automatically participate in safe borrow tracking because arbitrary pointer arithmetic/aliasing can destroy provenance facts.

Creating/dereferencing/reinterpreting raw pointers therefore requires the relevant unsafe authority unless the compiler can prove a safe derived-pointer operation.

`unsafe` introduces assumptions; it does not disable unrelated typing/bounds/effect checks.

## 11. DMA and ownership states

**Status: realized** as `Buffer[T, S]` custody states and Buffer fields in
records (`92-ffi.md` §2.8.5, §2.8.6; `Oak.BufferCustody`): a transition
extern moves the buffer between `Host` and a device state, only a `Host`
buffer is borrowed or handed back, and a record holding a buffer is the
custody state with more than a name (a device identity beside the handle).
The text below is the design as it was written; the sections above are
normative where they differ.

The same ownership vocabulary should extend to machine/device custody without special pointer syntax.

Conceptually:

```text
Buffer[CpuOwned]
    --consume/submit--> Buffer[DeviceOwned]
    --consume/complete--> Buffer[CpuOwned]
```

CPU code cannot safely access a device-owned buffer because it lacks the corresponding authority/state, not because the pointer has disappeared.

Three steps toward this are implemented: an inbound buffer borrow
(`92-ffi.md` §2.7) lets an `unsafe` block view or write runtime-owned memory
for the block's extent; `Buffer[T]` (`92-ffi.md` §2.8) is an owner of
runtime length that holds a foreign allocation from `c.own` until
`c.disown` consumes it, borrowed like an owned array in between; and the
custody state itself (`92-ffi.md` §2.8.5): `Buffer[T]` is `Buffer[T, Host]`,
an extern binding `(b: Buffer[T, Host]): Buffer[T, Device]` is a
transition that consumes the host binding and returns the same buffer in
device custody, and only a `Host` buffer can be borrowed or handed back.
A buffer inside a record, and states carrying data, are the increment
after these.

These transitions combine protocol/typestate refinement with consumption: the previous state value is invalid after transfer, while the returned value carries the new custody state.

## 12. Strings and wrappers

A type containing a view/span inherits its borrow lifetime. Wrapping `[]u8` in `Str[Utf8]` does not sever provenance or extend lifetime.

No special string escape rule is needed if semantic wrappers preserve ownership facts.

A top-level owner (`TABLE: [4]u32 = [...]`) is visible to every function
of its file, above or below its declaration, like a function or a type
(ml F24).

The bootstrap return check recursively rejects views/spans stored in resolved
records, fixed arrays, unions, and intersections with `OAK-B0109`. Owning the
outer container does not give it ownership of storage referenced by an element.
The check also follows nominal and generic ADT payloads. Phantom type
parameters do not count as stored borrows; GADT variants are considered
conservatively even if index equations might make them unreachable. Recursive
ADTs are analyzed using finite borrow-presence states for their type arguments.

Until field-sensitive provenance and destination lifetimes are represented,
aggregate initializers, parameters, arguments, assignments, and field/element
writes containing borrowed storage are rejected with `OAK-B0109`. This is a
conservative restriction, not support for storing safe aggregate borrows. Direct
views/spans of borrow-free elements, owned records/ADTs, and direct literal strings
remain supported. String fields/payloads count as borrowed storage, even when an
individual initializer is a literal. Typechecking retains resolved local expression/declaration
types so this boundary cannot depend on a local scope remaining in the global
environment.

Scoped UTF-8 construction is available through `str_from_utf8`, with `str_bytes`
providing the inverse read-only view. Both propagate the source owner/region into
an explicit new binding. `str_bytes` may also stand directly in a call's argument
position (`text_parse_u64(str_bytes("42"), 10)`, `count(str_bytes(name))`): the
view is a temporary borrowing its literal or tracked string source for the
call's extent, dropped when the call returns, and it cannot outlive the callee
because no callee returns a view (`OAK-B0109`). Direct borrowed parameters receive caller-owned origins;
view/string aliases retain shared reads and span aliases suspend their parent.
Borrowed bindings cannot be reassigned, and string declarations require a tracked
initializer. Direct literal-string returns are allowed; borrowed returns and
general region-aware wrapper storage remain unavailable. Function literals in an
active borrow scope are conservatively rejected pending capture-lifetime analysis.

## 13. Formal verification targets

The core borrow/resource model must prove:

- no state contains simultaneous read and write authority;
- at most one unique writer exists;
- creating a span succeeds only from `Free`;
- creating a view never produces write authority;
- release cannot underflow a reader count;
- derived views/spans preserve owner provenance;
- safe borrow values cannot outlive owners;
- disjoint mutable borrowing, when enabled, relies on proved disjoint ranges;
- consumption permanently removes the consumed resource authority on that control-flow path;
- live aliases in the consumed alias class cannot retain resource authority;
- temporary `UniqueWrite` borrowing and permanent consumption remain distinct transitions;
- shared resource-call parameters are alias-compatible while mutable-borrowed and consumed parameters require exclusive authority classes;
- rejecting a resource-call alias conflict leaves permanent resource authority unchanged;
- extent propagation preserves the semantic length equations introduced by array views, slices, and proved splits.

`spec/lean/Oak/Borrowing.lean` models the local borrow-state laws. `Oak.ResourceFlow`
models consumption and alias classes, while `Oak.ResourceCall` models call-local
parameter-mode compatibility. `Oak.ViewRefinement` (`spec/lean/Oak/ViewRefinement.lean`)
refines the C backend's view and span helpers: the emitted index, store and
subslice guards are transliterated and proved to be exactly the bounds
conditions above (the two-part `subslice` test free of `u64` wrap), an
accepted read to land inside the backing array and agree with the
extraction's `getD`, and a subslice to stay inside its parent;
`codegen/view_refinement_test.go` pins the helper text to the
transliteration. Pointer indexing over the owner the checker vouches for is
the C meaning assumed, not proved. Symbolic-extent lemmas should extend that proof
surface as the checker representation lands. Temporal ownership transfer across
asynchronous actors may additionally use TLA+ when introduced.



## Extent facts and proof-based bounds-check elision (implemented subset)

A runtime check the program already performs establishes an **extent fact**
for exactly the scope it dominates, and an element access inside that scope
whose index the fact bounds is emitted without its bounds check. Every
access the checker cannot prove stays checked — elision is the reward for
a check that is already there, never a relaxation.

```oak
sum: (v: []u64): u64 {
  total: u64 = 0
  i: u32 = 0
  while i < len(v) {          // fact for the body: i < len(v)
    total = total + v[i]      // proven: direct element access
    i = i + u32(1)            // the canonical increment, last statement
  }
  total
}

len(a) == len(b) ? {          // fact: len(a) == len(b)
  while i < len(a) { acc = acc + a[i] * b[i] }   // b[i] proven by transfer
}

len(v) >= u32(4) ? v[u32(3)] | u64(0)            // proven: 3 < 4 <= len(v)
regs: [4]u64
regs[u32(1)] = u64(2)                            // proven: static extent
```

Facts (`typechecker/extents.go`, laws in `Oak.Extents`):

- **Min-length**: `len(v) >= K`, `len(v) > K`, `K <= len(v)`, `K < len(v)`
  with `K` a literal (bare or `u32(K)`) proves constant indices below `K`
  (`constant_under_min_length`).
- **Index bound**: `i < len(v)` (or `len(v) > i`) as a `?` condition or a
  `while` condition proves `v[i]`. For the loop, the body must change `i`
  only as its final statement — the canonical increment — so every access
  before it executes under the most recent evaluation of the condition
  (`loop_invariant`). The container may be a local binding or a
  **top-level owned array** (a state table), whose static extent no
  statement can change; the index stays local, since a callee may write a
  global.
- **Offset bound**: `i < len(v) - K` or `i <= len(v) - (K + 1)` (K a
  literal), with `len(v) >= K` established earlier in the same condition
  or block, proves `v[i + j]` for every literal `j <= K` and `v[i]` itself
  (`offset_under_bound`, `guard_without_wrap`) — the shape of pairwise and
  multi-byte scans: `len(b) >= u32(4) && o <= len(b) - u32(4)` proves
  `b[o]` through `b[o + 3]`. The addition form `o + 3 < len(b)` proves
  **nothing**, on purpose: fixed-width `o + 3` wraps (`20-types.md` §11.1),
  so the guard can hold for an `o` far past the end, and the typechecker
  reports that shape as `OAK-T0701` (`85-discipline.md` §6a).
- **Same length**: `len(a) == len(b)` transfers an index bound from one
  container to the other (`bound_transfers`).
- **Subslice extent**: `s: []T = subslice(v, start, n)` with a literal `n`
  establishes `len(s) == n`, and `s: []T = v[lo:hi]` with literal bounds
  `len(s) == hi - lo`, for the rest of the enclosing block (the
  construction is bounds-checked — `start + n <= len(v)`, compared without
  overflow — so once it succeeds the extent is exact), unless the block
  later reassigns `s` (`subslice_extent`, `subslice_check_iff`).
  `subslice` lowers to a per-element-type helper that traps past the end
  and otherwise returns `{base + start, n}` — zero copies, one check.
- **Static extent**: a constant index below an owned array's declared
  length needs no fact (`static_extent`).
- **Literal bound**: `i < K`, `i <= K`, `K > i`, `K >= i` with `K` a
  literal bounds `i` by a number rather than a length, and proves `v[i]`
  and `v[i + j]` against any container whose length is known to be at
  least `K + j` — an owned array's declared length or a min-length fact
  (`literal_bound_under_length`). This is the loop over a fixed table:
  `while i < u32(64) { ... SHA256_K[i] ... w[i] ... }`.
- **Scaled index**: under `i < U`, `v[i * K + j]` and `v[i * K]` (with
  `K` and `j` literals, either operand order) are proven when the length
  is known to be at least `(U - 1) * K + j + 1` (`scaled_under_bound`) —
  the word loads of a block, `block[i * 4 + 3]` under `i < 16`.
- **Two scaled indices**: under `i < U₁` and `j < U₂`, `v[i * K + j * M + c]`
  in any association — `i * K + j`, `i * K + (j * M + c)`, the shape a
  loop inside a loop produces over a flat buffer or the binary codec's
  arrays of records with array fields — is proven when
  `(U₁ - 1) * K + (U₂ - 1) * M + c < len(v)` (`scaled2_under_bound`;
  `compiler/e2e_scaled2_test.go`). An index the facts do not bound stays
  checked. Source inlining may bind this expression before the access, as in
  `cell: u32 = u32(i) * entries + j; v[cell]`. Such a binding inherits the
  computed exclusive bound only when the scales are exact unsigned globals
  that no statement can mutate, both source bindings have live literal
  bounds, value conversions are unsigned and non-narrowing, and the complete
  maximum fits the binding's word (`scaled2_binding_upper`). A mutable scale,
  missing source bound, narrowing conversion, or possible wrap keeps the
  element check.
- **Upper bound through a binding**: `n <= len(v)` or `n < len(v)` as a
  condition, or the declaration `n: u32 = len(v)`, makes `n` an upper bound
  for indices into `v`, so a later `i < n` proves `v[i]`
  (`bound_through_upper`) — the canonical strict loop shape, whose bound
  must be a binding (`85-discipline.md` §3). A declaration's fact holds
  until the write that changes `n` or `v`: a direct assignment, or the
  entry of a loop that writes either — unless the loop only lowers `n`
  (midpoint and decreasing bound, below).
- **Lower bound and subtraction**: a literal initializer `i: u32 = K`
  establishes `K <= i`; leaving `while i < K` (a bare comparison, no
  `break` in the body) establishes `K <= i` for the rest of the block
  (`loop_exit_lower_bound`); so does the guard `i >= K` for its true arm. Under `L <= i` with `K <= L` and an upper bound `i < U`,
  `v[i - K]` is proven when the length is at least `U - K`
  (`subtraction_under_bounds`; against `i < len(v)`,
  `subtraction_under_length`), and the subtraction cannot wrap. A lower
  bound survives a following loop whose only write to `i` is the trailing
  `i = i + c` (`c` a literal) under an upper bound on `i` from the loop's
  own condition (a literal bound or an index bound, above), provided the
  sum cannot wrap: one of the condition's comparisons must put `i` at or
  below a number `M` such that `M + c` is a value of `i`'s type. `M` is
  `K - 1` for `i < K` with a literal `K`; for `i < len(v)` it is the
  declared extent of an owned array less one, and `2^32 - 2` for a view
  or span, whose length is a `u32`; for `i < n` with `n` a binding of
  `i`'s signedness it is the largest value of `n`'s type less one. With
  `<=` in place of `<`, `M` is one larger, and `K > i` and `K >= i` read
  as `i < K` and `i <= K`. A value of `i`'s type is at most `2^w - 1` for
  an unsigned `w`-bit type and `2^(w-1) - 1` for a signed one
  (`increment_without_wrap`). The increment then only raises `i`
  (`increment_keeps_lower_bound`). So `i: u8 = 16` under
  `while i < u8(64)` keeps `16 <= i` through `i = i + u8(1)` and loses it
  through `i = i + u8(255)`, which takes `i` from 16 to 15; a `u32`
  counter under `i < len(v)` keeps its bound with a step of one and loses
  it with any larger step. Any other write to `i` kills the bound before
  the body — the SHA-256 schedule, `w[i - 16]` for `16 <= i < 64`
  (`typechecker/extents_increment_test.go`,
  `compiler/e2e_wrapping_increment_test.go`).
- **Midpoint and decreasing bound**: a guard `a < b` between two bindings
  is kept as a relation, and a declaration `m: u32 = a + (b - a) / K` (`K`
  a literal of at least 2) under it establishes `m < b`
  (`midpoint_under_bound`; the subtraction and the sum cannot wrap because
  `a < b`), so `m` inherits `b`'s upper bounds: `v[m]` is proven under
  `b <= len(v)` (`midpoint_under_length`), and `m < B - 1` under `b < B`.
  A loop whose body declares that midpoint first and whose only writes to
  `b` are `b = m` keeps `b`'s upper bounds through the loop, because the
  write only lowers `b` (`decreasing_keeps_upper_bound`,
  `decreasing_keeps_literal_bound`) — the binary search, `keys[mid]` under
  `hi = mid`, and the probe of a 512-element page under `b: u32 = 512`. A
  literal initializer `b: u32 = K` bounds `b` above as well as below
  (`b < K + 1`).
- **Quotient bound**: `pages: u32 = len(v) / K` (`K` a literal) makes
  `pages` at most `len(v) / K`, so a later `i < pages` proves
  `v[i * K + j]` for every literal `j < K` (`div_bound_scaled`) and
  `v[i + j]` likewise (`div_bound_under_length`) — the fence key of page
  `i` in a keyed view of 512-key pages, `keys[mid * 512]`. A declaration
  that copies a binding, `hi: u32 = pages`, inherits every live bound of
  the source (they are equal there; a later write to either kills only
  its own facts), and the midpoint rule carries quotient bounds like the
  others, so the fence search `hi = pages; while lo < hi { mid = lo +
  (hi - lo) / 2; keys[mid * 512] ... hi = mid }` reads without a check.
- **Literal bound through a binding**: `i < n` under a live `n <= K`
  (`n < K + 1`) is `i < K` (`bound_through_literal`), so a guard
  `count <= u32(8)` around loops `while i < count` proves every `segs[i]`
  of a `[8]Seg` — the fill and the two reads of a segment recovery
  (`compiler/e2e_recovery_bounds_test.go`). The fact dies when `count`
  is assigned.
- **Masked index**: `v[e & M]` with `M` a literal is proven, for any `e`,
  when the length is known to be at least `M + 1`
  (`masked_under_length`) — the byte table `CRC32C_TABLE[x & 255]`. The
  mask survives the conversions under which a value cannot grow: a
  widening `u64(e & M)`, an unsigned truncation `u32_trunc_u64(e & M)`
  (`masked_trunc_under_length`) and an unsigned saturation
  (`masked_saturating_under_length`) — the page-table walk
  `table[u32_trunc_u64((va >> 12) & 511)]` over a `[512]u64` reads
  without a check. A binding initialized to a masked value carries the
  bound, `idx: u32 = u32_trunc_u64((va >> 21) & 511)` is `idx < 512`
  until `idx` is written, so `table[idx]` is direct as well.
- **Element stores through a field**: a proven element index is direct in
  lvalue position too — `pool[i].next = v` under `i < len(pool)`, or the
  decoded record's `value.lanes[i].a = ...` under `i < 2` — the same
  proof a read of the element uses (the backend carries the element's
  source position through the store's lowering).
- **Field paths**: a container or an index in any of the above may be a
  record field path rooted at a local binding — `t.block[t.filled]` under
  `while t.filled < u32(64)`, `t.h[j]` under `j < 8`, the trailing
  increment `t.filled = t.filled + 1` — with the same laws. A fact about a
  path dies when the path itself or any prefix of it (the record) is
  assigned; an element write into a field never changes an owned array's
  length and kills nothing (`kill_is_conservative` applied per path).
- **Vector access**: `simd.load_E(v, i)` and `simd.store_E(s, i, x)` read
  or write `L` lanes, `v[i] .. v[i + L - 1]`, and are proven under the same
  facts widened by the lane count: a constant `c` needs a min-length of
  `c + L` (`vector_under_min_length`); `i + j` under an offset bound
  `i + K < len(v)` needs `j + L - 1 <= K` (`vector_under_offset_bound`);
  `i + j` under a literal bound `i < U` needs a length of at least
  `U - 1 + j + L` (`vector_under_literal_bound`). The stream idiom is the
  wrap-free guard `while len(v) >= u32(64) && off <= len(v) - u32(64)`
  with loads at `off`, `off + u32(16)`, `off + u32(32)`, `off + u32(48)`
  (`stdlib/utf8.oak`); a proven access is emitted as the `_proven` twin of
  the load or store helper, which carries no trap check.
- Conjunctions (`&&`) contribute every fact of both sides.

Facts are refused, not weakened, whenever soundness would need dataflow
the checker does not perform: a participating binding that is a global
*container*, a scope that reassigns a participating binding (except the
loop's trailing increment), a non-literal bound, or a condition of any
other shape. The true arm of the `?` sugar is the fall-through under the
check; the false arm receives nothing.

**One position, several copies.** Two lowerings copy a statement. A
deferred statement runs before every exit of its block and at the block's
end (`10-syntax.md` §4b), and the statements after a conditional whose arm
returns move into every arm that does not (`10-syntax.md` §2e). The copies
share one source position, and each is checked under the facts that
dominate it. The check of an access is removed only when every copy is
proven; when one copy is not, every copy keeps the check. So in

```oak
while n < u32(1) {
  defer s[i] = 9
  i < len(s) ? { break }      // this copy of the store is in range
  n = n + u32(1)
}                             // this copy is not: both keep the check
```

the store at the end of the body traps when `i` is out of range. The guard
of a refinement construction (`20-types.md` §12) follows the same rule, as
does a vector access (`typechecker/extents.go` indexStanding,
recordRefinementDischarge; `typechecker/extents_copies_test.go`,
`compiler/e2e_copied_access_test.go`).

A cursor that is a global (2026-09-21) — a top-level unsigned scalar
variable such as a builder's `struct_len` — may stand in a fact's *index*
position: `ok: Bool = struct_len <= struct_cap - u32(4)` proves
`structure[struct_len + u32(3)]` under `ok` as it would for a local. The
dataflow the rule needs is the one the checker already performs for
locals, plus one kill: a fact over a global dies at any assignment to the
global and at any call to a program function (a callee may write it) —
before the statement that calls, and on entry to a loop that calls
anywhere, whose condition then establishes nothing about globals
(`typechecker/extents.go` globalIndexBinding, killGlobalIndexFacts).
Scalar constructors, conversions, `len`, `span`, `view`, `subslice`, and
`assert` are not program calls. A widening of a bounded index keeps its
bound: `free_stack[u32(i)]` under `i < max_pages` for `i: u16` is proven
(widenedIndex; the widening is the identity on the value).

In the emitted C a proven access is `( v ).base[ i ]` or `regs[ i ]`; an
unproven one keeps `oak_view_index_*`, `oak_span_index_*`, `oak_0index`, or
`oak_store` — asserted by tests on both sides, with an out-of-range
unproven access still trapping. This is roadmap milestone 8's first
increment (`docs/notes/roadmap-authority-resources.md`) and the seed of
milestone 9's bounds-check elimination; the assembler's span guards
(`94-assembler.md` §7) are the same doctrine in hand-written code.

**Minimum through a conditional.** A binding initialized to the smaller of
two operands spelled as the Bool conditional — `limit: u32 = n < len(v) ? n
| len(v)`, either order, `<` or `<=` — is at most each operand, so it
inherits the upper bounds of both: `limit <= len(v)` from a length
operand, `limit < K + 1` from a literal, and a binding operand's own live
bounds. A loop `while i < limit` then proves `v[i]` (the OS pilot's resync
loop over a fixed table with a caller-supplied count; Zig's `for` over a
bounded slice, spelled in Oak). Pinned with the guarded, folded,
saturated, and doubly read shapes in `compiler/e2e_bounded_loops_test.go`:
none carries `oak_0index`.

Each operand must be one value: a literal or a top-level integer that no
statement writes, a local binding or a field path rooted at one, or `len`
of a local binding or of a top-level owned array. The conditional
evaluates the operand it yields twice, once in the condition and once in
the arm, so it is the smaller of the two only when both evaluations agree
and neither has an effect. `next() < len(v) ? next() | len(v)` is whatever
the second call returns. A call, an atomic load, a global variable (which
a call may write), and any expression that holds one are therefore not
operands of a minimum: the declaration establishes nothing, and a loop
under `i < limit` keeps its checks. There is no rule for a maximum
(`typechecker/extents_minimum_test.go`,
`compiler/e2e_minimum_operands_test.go`).

**Proof through a helper.** Facts do not cross a call: `byte_at(buf, i)`
inside a guarded loop is checked inside `byte_at`, whose parameter is
unconstrained. The code-emitting stages therefore inline every private
leaf helper of at most twelve lines at the source level before checking
(`90-backend.md` section 9, "Inlining as a source transformation"): the
helper's `buf[i]` becomes the caller's `buf[i]`, under the caller's
guard, and is proven like any other access there. The helper's own
definition keeps its check; the inlined copies carry none. Pinned in
`compiler/e2e_inline_proof_test.go`.

**The discharge, refined.** The decision that an access is in range
(`indexUnder` in `typechecker/extents.go`) is transliterated in
`Oak.ExtentsRefinement` — the fact kinds it consults, the index shapes the
recognizers read, `lengthAtLeast`, the literal bounds, and the decision
itself — and `indexUnder_sound` proves that whenever the transliteration
accepts an access, the index is below the container's length in every
environment where the live facts hold, each shape by the `Oak.Extents` law
its Go rule cites. The Go is kept line for line with the Lean. The
correspondence is scoped to the discharge: the extraction of facts from
conditions, declarations, and loops, and the flow-sensitive kills, remain
transliterations whose laws `Oak.Extents` states one by one.

**Facts from asserts, exact lengths, and length aliases (2026-09-15).** A
measurement over the stdlib-bearing program — every element access in
every body, against `IndexProven` — found 208 of 1,098 proven, with the
unproven indices in a few shapes: 410 plain bindings, 224 literals, 158
`i + K`. Reading the bodies behind the literals gave three rules the
extraction lacked, each a runtime check the program already performs:

- `assert(cond)` establishes `cond` for the statements after it in its
  block (`enterAssertFacts`), as the true arm of a `?` has its condition
  — the program traps unless it holds (Oak.Extents.loop_invariant, the
  same discharge). `assert(len(state) == u32(1))` before `state[0]`.
- `len(v) == K` (either order) is a minimum length of `K`
  (Oak.Extents.exact_length_min): `len(v) == u32(2) ? v[0] + v[1]`.
- A binding declared as a length, `n: u32 = len(src)`, stands for that
  length in the conditions that follow until either is written
  (`factLenAlias`, a substitution): `n >= u32(4) && src[0] == …` proves
  the four reads. The binding keeps its own facts alongside — `lo < hi`
  under `hi = len(keys)` still feeds the midpoint rule — and it keeps the
  upper bound `n <= len(src)` it already carried.

With the three, 292 of the 1,098 accesses are proven
(`TestE2EExtentsAssertAndLengthAlias`). What the measurement leaves, in
order of size: a bound through a helper predicate (`bytes_range_fits(len(src),
offset, u32(8))` before eight reads at `offset + k`, the codecs' word
readers — a Bool function whose body is a condition over its parameters,
to be read as that condition with the arguments substituted); the
inclusive head `while i + u32(3) <= len(src)`, unsound as a plain fact
because the fixed-width sum may have wrapped, provable only with a bound
on `i`; and running output counters (`dst[out]`) with no check to read.
