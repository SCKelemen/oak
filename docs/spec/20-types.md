# Oak Type System

This document is normative for Oak's type universe and subtyping laws.

## 1. Semantic view

For static reasoning, a type denotes a set/predicate of admissible values. We write `A <= B` when every value admitted by `A` is admitted by `B` without a runtime check.

Subtyping is a partial order over semantic types:

- reflexive: `A <= A`;
- transitive: `A <= B` and `B <= C` imply `A <= C`;
- antisymmetric up to semantic equivalence.

Semantic type identity is separate from runtime representation. Two types may share an identical machine layout and remain statically distinct; conversely, a semantic type may be useful to checking/proof/tooling without fixing a runtime layout at all.

## 2. Bottom, unit, and top

### `never`

`never` has no inhabitants and is bottom:

```text
never <= T
```

for every type `T`.

It is the result type of computations that cannot return normally.

### `()` / Unit

Unit has exactly one semantic value. `()` is the canonical surface spelling.

An empty record or zero-sized struct may have the same cardinality/storage size, but representation equality does not create nominal type equality.

### `any`

`any` is a restricted top type:

```text
T <= any
```

for every type `T`.

Using `any` as a runtime value requires an explicit dynamic representation strategy. The type checker must not silently introduce boxing, allocation, RTTI, or hidden runtime type tags merely because `any` appears in a static lattice computation.

Typecase patterns over a runtime `any` are therefore **not part of the core language until that representation is specified explicitly**.

## 3. Joins and meets

The semantic join `A join B` is the least type containing both; the semantic meet `A meet B` is the greatest type contained by both.

Required laws include:

```text
A <= A join B
B <= A join B

A meet B <= A
A meet B <= B

join/meet are commutative
join/meet are associative
join/meet are idempotent

A join never = A
A meet any    = A
A join any    = any
A meet never  = never

A join (A meet B) = A
A meet (A join B) = A
```

The compiler may canonicalize joins/meets internally. Surface syntax need not expose arbitrary union/intersection values merely because the checker uses these operations.

These laws, and the soundness and completeness of the normal-form procedure the checker decides them with, are stated in Oak over that procedure and decided by `oak prove` (`spec/oak/lattice.oak`; `125-verification.md` §6.1): a clause is the mask of the atoms it requires, a normal form the bitset of its clauses, and the procedure agrees with the pointwise semantics on every normal form of three atoms and every four-node type. `spec/lean/Oak/TypeLattice.lean` and `TypeLatticeRefinement.lean` prove the same for any number of atoms.

### 3.1 Semantic order and value representation

`A <= B` describes inclusion without a runtime check; it does not by itself
select a runtime representation for `B`. Ordinary value flow succeeds either
through a representation-neutral lattice step or through a separately
specified conversion/satisfaction rule:

- an exact type flows without conversion;
- `never <= T` flows in every expected position because no runtime value is
  produced. A lane writes the expression, and where its value would stand
  a trap that nothing reaches (`90-backend.md` §5d); the arm of a match
  that no position types flows the same way into the type the other arms
  give the match;
- numeric widening, refinement erasure, record-shape satisfaction, function
  facts, and view/span alignment use their separately specified directional
  rules rather than pretending opaque lattice atoms are ordered;
- `T <= any`, `T <= T join U`, and projections from nontrivial meets do not
  introduce boxes, tags, allocation, RTTI, or a new layout implicitly.

Consequently, joins and meets may be used internally for checking and proof
without becoming runtime union/intersection values. A match checked against an
expected representable type checks each reachable arm against that type. With
no expected type, incompatible arm representations are an error rather than an
implicitly tagged join. A future dynamic `any` or first-class union feature
must specify its representation and conversions before relaxing this rule.

### 3.2 Value types

A **value type** is a type whose values have a runtime representation, and
only a value type may be the type of a binding, a parameter, a result, a
record field, an array, view or span element, a sum-type payload, or a type
argument that a generic declaration puts in one of those positions.

**The rule.** This specification gives four kinds of type no
representation, so none of them is a value type. The checker refuses them
in those positions for every command, with `OAK-T0901`:

| Type | The section that rules it out | What to write |
| --- | --- | --- |
| `any` | §2: no representation is specified for it. | The type the value has, or a sum type of the alternatives. |
| `never` | §2: it has no values. It is the type of a result, and of a binding whose initializer does not return; it has no zero value, so such a binding needs that initializer. | The type of the value the position holds. |
| `A & B` in an annotation | §3.1: a meet is not a runtime value. `&` composes records in a type declaration (§7) and joins constraints (§8). | A declared `struct` with the fields of both, or the constraint `[T: A & B]`. |
| An interface | §8: it is a predicate over types. | The constraint `[T: Reader]`. |

**A restriction of the compiled lanes.** Six kinds of value are not ruled
out above. They have a meaning, and the interpreter carries every one of
them: `oak prove` decides theorems that use them and the REPL evaluates
them. The C backend has no representation for them, and a build that
reached one stopped in the C compiler. So a compilation that lowers for the
code generator refuses them, and so does `oak vet`, which is held to what
the code generator lowers. `90-backend.md` §5b owns the restriction: its
codes, the commands it applies to, and the lanes that are not held to it.
It is not a rule of the language, and what the language says of each value
is undecided:

| Value | Refused as | What is undecided | What every lane runs |
| --- | --- | --- | --- |
| A struct, or another declared record, at a position whose type is a declared shape, and `==` or `!=` between the two | `OAK-T1101`, `OAK-T1103` | §5.1: constraint-only, or implicit specialization. | The constraint form, `sum[T: u8_ab]`. |
| An anonymous record value: a shape that no declaration names as the type of a value (`x: { a: u8 }`, `x := { a: 1 }`), and a literal whose field is read before any position types it (`{ a: 1 }.a`) | `OAK-T0901` | Its layout: field order is not part of a shape's identity (`40-records.md` §1). | A declared record. A literal that names no type takes the type of its position, so `p: Point = { x: 1, y: 2 }` constructs a `Point`. |
| An extensible record as the type of a binding, `e: { r \| a: u8 } = s` | `OAK-T0901` | Whether an extensible record is ever storage. `40-records.md` §15 specifies it as a constraint on the parameter of a function. | A declared record, or a function declared with that parameter. |
| A composed record as a value, `p: Point3 = Point3 { x: 1, y: 2, z: 3 }` with `Point3: type = Point2 & { z: i32 }` | `OAK-T0901` | Which representation a composition has: §7 and `40-records.md` §10 leave it to a selection that no form makes yet. | A `struct` declared with those fields. The composed name is a constraint on every lane. |
| A zero-sized value: a record or struct with no fields as the type of a binding, a parameter, a result, a field, an element or a payload, or constructed | `OAK-T0901` | Whether an empty struct may be a value, and how a compiled lane carries one. `40-records.md` §11 gives it zero bytes. | `()` for the unit value. The record is a phantom type argument (§9) on every lane. |
| A value of `()`, or of an array of it, where it would be stored: a binding (`x := log(n)`, `x: () = log(n)`), a parameter, the value a match inspects, an argument made by a conditional of blocks or by a match | `OAK-C0302` | Whether a name or a temporary may hold the unit value: whether `()` has a placement of no bytes (road map, question 79). §2 gives unit one value; it is a value type, the type of a result on every lane, and a payload of it is built. | The expression alone, `log(n)`, before what takes its value. |

Three more restrictions of the compiled lanes are about type arguments and
not about the kind of a type (`90-backend.md` §5b lists them with the
rest): the value of a generic sum type that no position gives its
arguments, `x := Option.None` (`OAK-T1005`, `30-adts-patterns.md` §2); a
sum type declared with a const parameter (`OAK-T1006`, §11.0); and the
instance of a generic declaration that applies a view to its own
parameter, `Msg[u8]` for `Msg[R]: type = | Data: View[u8, R] | End`
(`OAK-T1004`, §11.0a). What the language says of each is undecided as
well.

Both tables are decided where the type is written: at each of the positions
of the first paragraph, for the annotated and for the inferred type of a
binding, and where a record literal makes a value before any position types
it, which is a construction `T { ... }` and a literal whose field is read
directly. `OAK-T0901` names the component that is refused and what to write
instead. A value of the second table leaves the expression it is in typed
as the language types it, so the restriction is the only error it causes.
A record literal that names no type and stands as a statement is not held
to the second table: its value is dropped, and the compiled lanes evaluate
its fields and lay nothing out (`90-backend.md` §5b, `10-syntax.md` §4c).

A type argument is in a value position when the generic declaration writes
its parameter in a field or a payload: directly, as an element, in a
function type, or as an argument that another declaration holds. A
parameter the declaration never writes there is a phantom (§9), and its
argument is not the type of any value: with `Fresh: type = struct { }` and
`Segment[S]: type = struct { id: u32 }`, `Segment[Fresh]` is a value type
with the layout of `id`. An argument in a value position is checked where
the application is written. A type argument of a generic function that the
rule excludes is refused where the function is instantiated. One that only
the compiled lanes refuse is not refused there: the instantiated function is
checked like any other, so a parameter, a result or a binding of that type
is reported in it, and a function that makes no value of it is admitted, as
a record with no fields is when it is a phantom.

## 4. ADTs are tagged sums, not ordinary union values

An Oak declaration such as:

```oak
Option[T]: type =
  | Some: T
  | None
```

defines one **nominal tagged sum type** `Option[T]` with constructors `Some` and `None`.

The `|` in an ADT declaration enumerates constructors. It does not mean that `Option[T]` is an untagged runtime union of `T` and Unit, nor does it grant arbitrary implicit conversion between payload types and the ADT.

Pattern matching can narrow an ADT value to a constructor case because constructor identity is part of the value's semantics. Its concrete tag/payload representation is a separate axis.

## 5. Records are semantic products/shapes

A record describes named product semantics:

```oak
XY: type = {
  x: f32
  y: f32
}
```

The abstract record meaning is determined by its named fields and their semantic types. Source declaration order is preserved by the compiler as an authoritative declaration fact for formatting, schemas, documentation and possible representation derivation, but **field order is not itself structural-compatibility semantics**.

Named record types remain nominal in ordinary value positions. Equal field sets do not silently create ordinary subtyping between distinct named types.

A record definition does not promise byte offsets, padding, field alignment, total size, packing, calling convention classification, or any other ABI fact.

This allows a record shape to participate in compile-time reasoning without requiring a runtime representation.

### 5.1 Nominal identity of declared structs

A **declared struct** type is a nominal island: two named struct types are
the same type only when they are the same declaration (or the same
template instantiation) — `Idx[Thread]` and `Idx[Timer]` share a shape and
are distinct. This is what makes phantom-parameterized records (typed
indices, tagged handles) sound: the phantom does its work in the name.

The nominal commitment rides on the `struct` keyword, because `struct`
commits to an ordered concrete representation. A **semantic record type**
(`u8_ab: type = { a, b: u8 }`, named or not) remains a structural,
order-free *shape*: any record with those fields satisfies it, including
either ordered struct over them —

```oak
u8_ab: type = { a, b: u8 }             // shape: order-free

AB: type = struct { a: u8, b: u8 }     // ordered layout, nominal
BA: type = struct { b: u8, a: u8 }     // different layout, different type

sum: (v: u8_ab): u8 = v.a + v.b        // AB and BA both satisfy u8_ab
```

`AB` and `BA` never substitute for each other (nominal, and their layouts
differ), but both flow into `u8_ab` positions. Anonymous shapes and shape
*constraints* (§9 of `10-syntax.md`) remain satisfaction checks, not
identity. Grouped field names (`a, b: u8`) declare each name at the shared
type, in written order.

**This is the design under discussion, and the C backend does not have
it.** The interpreter runs `sum(x)` with `x: AB`, so `oak prove` decides
theorems that call `sum` with an `AB` and with a `BA`. Two lanes that lower
a record to its fields build the call as well: the native lane linked by
the Oak assembler alone, and core/wasm32. The C backend emitted `oak_AB`
for a parameter of type `oak_u8_ab`, and the build stopped in the C
compiler. Until the decision below is made, a compilation that lowers for
the code generator refuses a struct at a position whose type is a declared
shape (`OAK-T1101`), one declared shape at a position of another, which §5
excludes and this section's "named or not" admits, and `==` between the two
(`OAK-T1103`). It is a restriction of the compiled lanes (§3.2,
`90-backend.md` §5b), not a rule. What every lane runs is the constraint
form, where `sum` is specialized for each struct:

```oak
sum[T: u8_ab]: (v: T): u8 = v.a + v.b  // one sum for AB, one for BA
```

The decision is open, and it is the owner's:

- **Constraint-only.** A shape is satisfied in a constraint position and nowhere else, and a position whose type is a declared shape takes values of that declaration. This is what the C backend implements.
- **Implicit specialization.** A struct that flows to a shape-typed position specializes the function, as the constraint form does and as an extensible-record parameter does (`40-records.md` §15).

### 5.2 Record shapes as constraints

In a generic constraint position, a record shape may act as a structural predicate over members:

```oak
XY: type = { x: f32, y: f32 }

length2[T: XY]: (value: T): f32 =
  value.x * value.x + value.y * value.y
```

The intended rule is: `T` satisfies `XY` when it provides fields with the required semantic names/types. This does not require matching memory offsets or an identical layout, and does not create a runtime interface object.

Shape satisfaction is a **constraint relation**, not global width subtyping. Its compiler implementation and formal laws must be completed before this surface use is considered implemented.

## 6. Structs select runtime product representation

`struct` is the representation-bearing product form:

```oak
Point: type = struct {
  x: f32
  y: f32
}
```

`Point` has record/product semantics and additionally selects concrete ordered struct storage. Plain `struct` selects Oak's natural ordered representation profile unless another explicit representation policy is specified.

Therefore:

```oak
Shape: type = { x: u8, y: u32 }
Stored: type = struct { x: u8, y: u32 }
```

have related semantic field shapes, but only `Stored` makes the ordinary struct layout policy part of its declaration.

A backend may still need target primitive representations before the final offsets/size can be resolved. Selecting a representation policy and resolving all of its numeric layout facts are distinct compiler states.

Future packed, extern, explicit-offset, wire, vector, or platform ABI representations must be explicit representation choices rather than alternate meanings of `{ ... }`.

## 7. Record composition is not subtyping

Definition-time record composition combines fields to form a new semantic product. It is a construction operation, not width subtyping.

If surface `&` is retained for record composition, its meaning is context-specific:

```oak
Point3: type = Point2 & { z: i32 }
```

means “define a new record from these components,” not `Point3 <= Point2`.

Duplicate fields are legal only when their types and required semantic attributes agree exactly; otherwise composition fails.

Composition does not imply that the resulting type has the same runtime representation policy as any component. Representation composition must be established separately.

No form establishes it yet. A composed record constrains a type parameter
(`[T: Point3]`) on every lane. As a value it has a meaning that the
interpreter runs and no compiled representation, so a compilation that
lowers for the code generator refuses it (§3.2, `90-backend.md` §5b);
storage for those members is a `struct` declared with them.

## 8. Interface constraints are predicates

An interface constraint describes requirements on a type's operations. It is best understood as a predicate over types, not as a runtime interface object.

```oak
copy[T: Reader & Writer]: (x: T): () = {}
```

uses `&` as **constraint conjunction**: `T` must satisfy both predicates.

Core Oak interfaces are compile-time constraints and are erased/specialized during executable lowering. Dynamic existential/interface values require a separate explicit feature and representation.

The bootstrap currently checks non-generic method interfaces with an untyped
`self` receiver and fixed-arity parameters. The parser retains generic
interface binders, typed receivers, and variadic signatures for tooling, but
type checking rejects these unsupported contracts rather than silently
dropping their requirements. A fixed `[]T` parameter and a variadic `...T`
parameter are different contracts and cannot satisfy one another merely
because both use a view representation.

Supporting the wider forms remains planned: generic interfaces need scoped
binders, constraint validation, and substitution; typed receivers need
receiver-contract checking; variadic interfaces need the `[]T` parameter
representation and variadic identity preserved through conformance, calls,
and public API snapshots. Acceptance must include source-level constrained
calls and matching/mismatching implementation tests. Ordinary generic and
variadic functions remain supported; this limitation concerns interface
contracts and does not change the variadic semantics in `10-syntax.md` §3.

An interface is in scope in its whole package, above its declaration as
below it (`83-modules.md` §2): a constraint names an interface declared
after the function that carries it, and a call of that function may stand
above both. An interface was declared where its declaration was checked,
so the function above it named an unknown requirement (`OAK-T0101`) and
the call above it a requirement that was not found.

Longer term, method/interface requirements and record-shape requirements should share the same constraint machinery where possible rather than creating separate runtime object models.

## 9. Phantom types

A type parameter may distinguish semantic identities without changing runtime representation.

```oak
Id[T]: type = u64
```

can make `Id[User]` distinct from `Id[Order]` while both lower to the same machine representation.

Phantom identity belongs to the type axis. It must not silently add runtime fields.

The argument of a phantom parameter is not the type of any value, so it need
not be a value type (§3.2): a marker may be a struct with no fields
(`Fresh: type = struct { }`, `40-records.md` §11).

A record template's literal takes its type arguments from the expected
type (`Segment { ... }` against `Segment[Fresh]`), or is an error asking for
an annotation; typestate-indexed resource handles (`112-protocols.md` §5a)
are the first use, with the protocol's states as phantom markers.

## 10. Refinements and GADT direction

Refinements add propositions to a base type:

```text
{x : u16 | x < N}
```

A refined type denotes the subset of its base type satisfying the proposition. General value-refinement surface syntax remains future work.

GADT-style constructors extend the same idea to constructor-specific result refinements. Constructor result-index syntax and equality solving are normative in `30-adts-patterns.md`: fixed result indices and repeated result parameters introduce equality propositions. More general propositions must extend this refinement system rather than create a separate object system.

## 11. Machine types

Fixed-width integer types (`u8`..`u64`, `u128`, `i8`..`i64`) have exact machine-width semantics. Target-width integer/pointer-sized types are distinct semantic types whose widths are supplied by the target.

`u128` is the one width above the machine word: an unsigned 128-bit
integer for checksums, identifiers, and the wide halves of a wire header
(the storage engine's frame header; TigerBeetle's `u128` fields, noted in
`docs/notes/tigerbeetle-2026-09.md`). It follows every rule of the other
widths — `+`, `-`, `*` wrap mod `2^128`, `/` and `%` trap on zero, shifts
by a count reaching 128 trap, ordering is unsigned — and has the same
constructor and conversion vocabulary (§11.1): `u128(x)` widens from every
unsigned type and admits every non-negative literal, including those above
`2^63`; `u64_trunc_u128`, `u64_saturating_u128`, and `u64_checked_u128`
(and the narrower unsigned targets) come back down. There is no `i128`, no
`bits` reinterpretation at 128, and the checked arithmetic family (§11.1a)
stops at 64 bits. In the C lowering `u128` is `unsigned __int128`: 16
bytes at 16-byte alignment on every LP64 target Oak emits for, ratified by
the emitted `sizeof`/`_Alignof` assertions (`40-records.md` §6a); a C
compiler without `__SIZEOF_INT128__` leaves the type undefined, so a
program using it fails to build there rather than narrowing. The
interpreter computes every operator exactly and folds into the width; the
Lean extraction has no 128-bit machine integer and reports a `u128`
function as outside its subset (`95-extraction.md`). The `wide` module
(`wide := import("wide")`) provides `wide.pack(upper, lower)`,
`wide.high(x)`, and `wide.low(x)` for the two `u64` halves a frame reads
and writes; it is a module of its own so a program that never names
`u128` — a 32-bit freestanding target whose C compiler has no 128-bit
integer — emits no `u128` declaration.

Mathematical proof integers are never silently substituted for machine integers. Overflow, conversion, division, and shift semantics must be specified for each machine operation.

### 11.0 Const parameters

A generic type may take **value parameters** alongside type parameters,
declared with a fixed-width integer kind and instantiated with integer
literals:

```oak
Ring[T, N: u32]: type = struct {
  buffer: [N]T
  head: u32
  count: u32
}

events: Ring[u8, 8]
```

`N` participates in field types (`[N]T`) and is substituted at
instantiation — `Ring[u8, 8]` is a distinct nominal type whose layout is
computed and proven like any concrete record (`Oak.RecordLayout` and the
emitted `sizeof`/`offsetof` assertions). Template knowledge disambiguates
applications from array syntax, so a const parameter cannot be the sole
argument of an unknown name; `%` is the modulo operator these shapes want.

**An argument is within the kind.** The argument of a value parameter is
an integer literal whose value the parameter's kind holds, over the whole
range of the kind: `N: u8` takes 0 to 255, and `N: u64` takes
18446744073709551615, which `N: i64` does not. The bounds of `int`,
`uint`, `ptr` and `uptr` are the target's (§11). This holds wherever the
argument is given:

- in a type application, in every position a type is written in (§11.0a);
- at a call of a generic function, written (`sum[3](a)`) or inferred from
  a length or from an instance (below);
- where a generic function is named as a value and the type of its
  position gives the argument (§11.2);
- in the application of a generic refinement (§12.1).

The argument that the import of a generic package gives a value parameter
is that chapter's (`83-modules.md` §6.7).

An argument outside the kind is an error where it is given (`OAK-T1501`,
`Buf: literal 300 does not fit in type u8 (const parameter N)`; a
refinement reports it as `OAK-T0602`): at the literal, or, where a generic
declaration hands its own parameter on (`inner: Buf[M]`) and an instance
gives `M` a value that `Buf` does not take, at the application in that
declaration. The checker holds the rule through one judgment
(`typechecker/value_arguments.go`), and nothing after the checker reads a
kind. The argument is the number the program wrote, however it is written
(`0x12C` is 300), and that number names the instance: `Tag[255]` and
`Tag[0xFF]` are one type, and `Tag[18446744073709551615]` is another,
named by its number. Before 2026-12-05 a type application and the name of
a generic function as a value did not ask the kind (`Buf[N: u8]` applied
as `Buf[300]` was a type of 300 bytes, and a function over `Buf[N]` read
300 through its name), and a call asked it of the literal's low 64 bits
read as signed, so that 18446744073709551615 was -1: a signed kind took
it, `u64` refused it, and the instance was named with a minus sign, at
which the C compiler stopped.

**The values of a signed kind below zero are not settled.** An argument is
a literal, and a literal is not negative: `Tag[-1]` is no type expression,
and `count[-1]()` is no call of an instance. So a parameter declared
`N: i8` takes 0 to 127 today. Nothing in this specification says whether a
negative argument is meant to be written, and the checker gives it no
meaning.

**A const parameter on a sum type is not settled.** The paragraph above
says what a record's const parameter is. Nothing in this specification says
what `Slot[N: u32]: type = | Full: [N]u8 | Empty` declares or what `Slot[8]`
names, and no lane makes an instance of one: the resolver read `Slot[8]` as
the array `[8]Slot`, and a build stopped in the C compiler. Until the point
is decided, the checker gives the construct no meaning that it did not
already have, and refuses what had none (`OAK-T1006`):

- `Slot[8]` is not a type. It is an error where it is written, for every
  command. An application to the parameters of an enclosing template,
  `Slot[N]`, is not an instance (`30-adts-patterns.md` §1a); the instance
  it becomes is refused when the template is instantiated.
- The declaration stays for a check that generates no code. The
  interpreter holds declarations, and a constructor that no position types
  is a value of its declaration (`30-adts-patterns.md` §1a), so `oak prove`
  decides a theorem that binds `s := Slot.Empty` and the REPL evaluates it.
- A compilation that lowers for the code generator refuses the declaration,
  at the parameter, and so does `oak vet` (`90-backend.md` §5b): the C
  backend emits one tagged union for each instantiation and has none here.

A record takes the parameter: `Slot[N: u32]: type = struct { ... }`.

Const parameters also range over **functions**. A type parameter declared
with an integer kind is a value parameter: `sum[N: u32]: (v: [N]u32): u32`
takes one instantiation per length. The argument is inferred from an owned
array's static length (`sum(a)` with `a: [3]u32` binds `N := 3`) or from a
const-parameterized record's instantiation (`size[T, N: u32]: (r: Ring[T,
N])` recovers both arguments from a `Ring[u8, 8]`; a region record's
regions, erased before its instantiation was named, are skipped, so
`mat_at[R, N: u32, K: u32]: (m: Mat[R, N, K], …)` recovers `N` and `K`
from a `Mat_2_3` — `56-kernels.md` §8b), or given explicitly
(`sum[3](a)`). Each instantiation is its own monomorphized function, named
like a record instantiation (`sum_3`); inside the body `N` is an integer
constant of the declared kind, typed by literal-in-context inference. An
explicit argument must be an integer constant within the kind, one const
parameter cannot be bound to two lengths, and a type argument in a const
position is an error. Const parameters carry no resource authority, so
instantiating at two lengths in one scope is ordinary reuse.

A length may be **arithmetic over const parameters**: `[M*K]T`, `[N+1]T`,
with `+ - * / %` and literals. The expression is folded to a literal when
the function is instantiated, so no specialization carries a symbolic
extent — `matmul[M: u32, N: u32, K: u32]: (a: [M*K]f32, b: [K*N]f32):
[M*N]f32` at `matmul[2, 1, 3]` is a function over `[6]f32` and `[3]f32`
returning `[2]f32`, and `out: [M*N]f32` inside its body is a plain owned
array. An arithmetic length binds no parameter by inference (a product does
not determine its factors): each parameter it mentions must be bound from a
plain `[N]T` position or given explicitly, and the folded length is then
checked against the argument like any other type. A fold that is not a
valid length (negative, division by zero, above the `u32` range) rejects
the instantiation.

**Whether the length of an array is a `u32` is not settled** (road map
Q29). A length that a const parameter binds or a fold computes is held to
the `u32` range, above, and so is a literal index. A literal length is
not: `[4294967296]u8` is a type for every command, and nothing in this
specification says that it is one or that it is not. Until the point is
decided the checker gives it no rule of its own. The compiled lanes hold a
length in a `u32` and refuse, where code is generated, the expressions
that would need a longer one (`OAK-R0307`, `90-backend.md` §6d). The
interpreter builds no value of more than 2^24 elements
(`125-verification.md` §4.3).

### 11.0a Type applications

A generic type is used through an **application** that gives one argument
for each parameter its declaration lists, in order: a type for a type
parameter and an integer literal for a value parameter (`Option[u32]`,
`Ring[u8, 8]`). Nothing else names a type:

- the name of a generic type alone (`x: Option`);
- an application with more or fewer arguments than the declaration has
  parameters (`Option[u32, u32]`, `Ring[u8]`, `Ring[u8, 8, 8]`);
- arguments to a type that declares no parameters: a primitive, a record
  or sum type without parameters, a type parameter (`u32[u8]`,
  `Point[u8]`, `T[u8]`). A length written after its element is one of
  these: `u8[4]` applies `u8` to a constant, and the array is `[4]u8`;
- a type where a value parameter is declared, or a constant where a type
  parameter is declared (`Ring[u8, u8]`, `Ring[8, 8]`).

A constant where a value parameter is declared is held to the parameter's
kind as well (§11.0): `Ring[u8, 4294967296]` gives `N: u32` a value it
does not hold, and is an error at the argument (`OAK-T1501`).

Each is an error where the type is written (`OAK-T1004`,
`15-diagnostics.md` §2), in every position a type can be written in: a
binding with or without an initializer, a parameter, a result, a receiver,
a field, an element type, a payload, an argument of another application,
the type of a `size_of`, `align_of` or `offset_of` query, an explicit type
argument of a call, the target of `view_as` and `span_as`, and the target
of an alias. The checker holds the rule in one place, where a type
expression is resolved (`typechecker/type_arguments.go`), against the
parameters the program's declarations list, so it does not depend on the
order of the declarations. An application of a name that nothing declares
is `OAK-T1002`, like the name alone.

A parameter is a value parameter only when its declaration gives it an
integer kind, for a type as for a function (§11.0): `Table[T, N]` declares
two type parameters, so `Table[u16, 4]` is an error. Write `Table[T, N:
u32]`.

Regions are erased before the rule applies (`50-borrowing.md` §8c): a
region-carrying record takes the parameters that remain, and its region
only where the enclosing function declares that region. `View[T, R]` and
`Span[T, R]` take an element type and a region, and they are the only
types the language gives a region parameter. A region is a type parameter
that the enclosing function or record declares and uses only as a region,
and an application that names one is `[]T` or `[*]T` once regions are
erased. An application of `View` or `Span` that is still one when the type
is resolved has something else in the region's place. A type
(`View[u8, u32]`), a constant (`View[u8, 8]`) and a type parameter of some
other declaration are the same error where the application is written. A
name that nothing declares is `OAK-T1002` there, as it is in a type
position. A parameter of the generic declaration that writes the
application is neither: `f[T]: (v: View[T, T])` and the payload
`Data: View[u8, R]` of `Msg[R]` are templates, which no lane emits. The
instance each becomes has a type or a constant in the region's place. The
interpreter never builds that payload, and `m: Msg[u8] = .End` is a value
it evaluates, so the instance is refused by a compilation that lowers for
the code generator, where the template writes it, and kept by one that
only checks (`90-backend.md` §5b). `50-borrowing.md` §8c gives regions to
functions and to records; whether a sum type may carry one is not settled.
`Str` takes one encoding
tag (`70-strings.md`); `Atomic` and `Buffer` state their own argument
rules (`65-machine-memory.md` §1, `92-ffi.md` §2.8). A generic refinement
refuses the same mistakes as `OAK-T0602` (§12.1). A constraint is not a
type application: it names a record shape or an interface (`10-syntax.md`
§9), so a generic type's name there is `OAK-T0101`.

### 11.0b The name of a type parameter

Inside the declaration that has it, the name of a type parameter is the
parameter: in a payload, a field, a parameter's type, a result, and in
every type the declaration applies to it. That holds whatever else is
spelled the same way, a builtin type (`Plain[u8, B]`, `same[int]`) or a
type the program declares, and it holds for every judgment about the
declaration and its instances: what a payload stores, what a value
borrows (`50-borrowing.md` §8b), what storage declared without a value
holds (`30-adts-patterns.md` §9.2), which types are value types, what an
instance's layout is. The checker answers it in one place for the
payloads a sum type's declaration records and for the type variables of a
generic function (`typechecker/sum_instances.go`, `templateParameter`);
an instance and a specialization are the declaration's syntax with each
parameter replaced by its argument, and the replacement asks the
parameter's name first. Outside the declaration the spelling means what
it means there: in a sibling declaration without such a parameter, and in
the fields of a record template that a payload applies, `u8` is the byte.

One form cannot be given the parameter's meaning, and is refused where
the declaration stands, for every command (`OAK-T1003`): a record
template applied, in a payload of a sum type, to a parameter of that sum
type that is spelled like a type in scope, at any depth (`Hold: Box[u8]`,
`Hold: [4]Box[u8]`, `Hold: Box[Opt[u8]]` in `Plain[u8, B]`). An instance
of a record is named by the spelling of its arguments (§11.2), and its
fields are resolved from that spelling, so the record over the parameter
and the record over the byte are one instance, the byte's: the payload
would hold what that holds whatever the argument of an instance of the
sum type is. The parameter alone, an array, a view, a span, a function
type and a generic sum type over it have no such name and are the
parameter's; a generic record that declares the parameter itself
(`Rec[u8]: type = struct { v: Box[u8] }`) is resolved at each instance
with the parameter replaced, and is accepted. The refusal names the
parameter, the type of its spelling and the record; under another name
the declaration is the one it reads as.

That refusal is the narrow form of a question that is **not settled**:
whether a parameter may take the spelling of a builtin type or of a
declared type at all. `83-modules.md` §3.4 says that an identifier means
one thing "in this order of existence and never of precedence (Oak has no
shadowing)", and a function under the name of a primitive type is
refused (`OAK-T1003`); a type parameter under one is accepted by every
command but for the form above, and so is one under the name of a
declared type. Until that is decided the checker's one answer is the
answer of every judgment.

### 11.0c A builtin type's name where a type is written

This section states what every stage does today with a name that is a
builtin type's and that a program also declares a type under. It decides
neither question the name raises: whether a declaration may take a
builtin type's name at all is road map decision Q74 (the question §11.0b
leaves open for a type parameter, `83-modules.md` §3.4), and what the
four names of the target's width (`int`, `uint`, `ptr`, `uptr`) are in a
record is road map decision Q4.

A builtin type needs no declaration: the integer widths, the
floating-point formats, `Bool`, `byte`, `rune`, `string`, `never`, `any`,
the unit, and the four names of the target's width. A program can today
declare a type under such a name as well: a type that is another type
(`int: type = i64`), a refinement, a struct, a sum type. Written alone
where a type stands, the name is then read as the builtin type, whatever
the program declares under it: in the annotation of a field, of a
payload, of a parameter, of a result and of a local, in the element type
of an array, in an argument of a generic record or of a generic call, and
in the argument of `size_of`. The declaration is what its own
constructors make and match: a call of a refinement's name (§12), a
record literal of a struct's name, a variant of a sum type's. Inside a
declaration that has a type parameter of the name, the name is the
parameter (§11.0b).

The rule is the same in every package. A package that is not the root may
declare the type, and a file may import the name or open its package; the
pass that gives a package's declarations their internal names leaves a
builtin type's name as it is written where a type stands
(`83-modules.md` §7), so the position is the builtin there as it is in
one file: a field annotated `u8` in a package that declares
`u8: type = u16 where value > 5` is a byte, and 300 is no value of it.
The same holds inside a type that holds another: the parameters and the
result of a function type, the fields of a record type written in place,
the element of an array type and the arguments of a type application. A
call of the name is the declaration's where the declaration in scope is a
refinement, whose construction a call is in every scope (§12), and the
builtin's conversion beside any other declaration of the name, in a
package as in one file. A qualified name (`m.u8`) is the declaration,
written with its package.

Every stage reads the name so: the type the checker gives the position,
the layout of a record and of a tagged union with such a field or payload
(`40-records.md` §6), the number `size_of` returns, the bytes the size
limit of the compiled lanes counts for a type (`90-backend.md` §6b), the
member and the layout agreement the C backend emits, and the type that
backend gives a name no annotation writes one for: the name a match
binds to a value of the type (`30-adts-patterns.md`) is a value of the
builtin, whether the value is a local, a parameter, the result of a
call, an element, a field or a global. A protocol declaration is read so
in every form it has: the type of a payload, of a record payload's field
and of a field of its data is the builtin in the projection, in the
typed-command derive and in the model-checker module with its
configuration (`112-protocols.md` §1, §4). The checker's
list of the names is the one place that says which names these are
(`typechecker.BuiltinType`), and a stage that places, counts, classes or
spells a type by the name it is written with asks it before it looks for
a declaration of the name. A field annotated `u32` beside
`u32: type = u64 where value > 5` is four bytes wide, in the model and in
the emitted struct. A record with a field `held: int` is the same record
with and without `int: type = i64` beside it: today it is refused either
way (`OAK-R0305`, the name has no established placement), and where the
program declares a type under the name the diagnostic names the
declaration and says which of the two types of that spelling the position
is read as. A derived function is written for the builtin as well: the
type of its request, a member, a payload and an argument of an instance
are asked of that list before the program's declarations
(`83-modules.md` §6.6).

The search for a type that holds itself by value (`OAK-T0902`) and the
order the declarations are checked in read the name so where it is
written in a declaration under a name of its own:
`Rec: type = struct { n: u32, m: u16 }` holds a builtin `u32`, and beside
`u32: type = First | Second: Rec` nothing holds itself. Inside a
declaration under a builtin type's name that search follows the name to
the declaration, as it did before the rest of this section was true of
it. So a declaration that writes its own builtin name
(`u8: type = u8 where value > 5`) and declarations under each other's
builtin names are refused as types that hold themselves, although each
name is the builtin where it is written. That is what the stages do
today and no rule of the language: accepted, such a program builds, and
the default mode of `oak prove` does not end on it. Whether it should be
accepted belongs to road map decision Q74. In a package that is not the
root the search follows the name in the package's scope, to its own
declaration of the spelling or to the one it imports under it, so the
same declarations are refused there as in one file. Two packages with one
import are another arrangement and no cycle: where `a` imports `u16`
from `b` and declares `u8: type = u16 where value > 5`, and `b` declares
`u16: type = u8 where value > 5`, nothing under `u8` is in scope in `b`,
each base is the builtin, and the module is accepted.

`internal/builtinnamed` holds this reading with a table: each kind of
declaration under each such spelling in each position a type is written
in, written once for the declaration and once for the builtin, and in
each position a match binds a name to a value of the type, each
beside the same program with the declaration under a name of its own.
The table holds that the stages agree, and nothing about what the name
should mean.

### 11.1 Explicit integer conversions

Implicit conversion is limited to value-preserving widening within one
signedness (constructor form: `i32(x: i8)`, `u64(x: u32)`, `u128(x: u64)`;
unsigned also widens into a strictly wider signed type, of which there is
none above `u64`). Every other move between machine
integers is an explicit named conversion, `{target}_{op}_{source}`, and
every operation is **total** with two's-complement semantics — the C
lowering uses no implementation-defined conversions (signed results are
produced by union type punning, defined since C99 TC3):

| Op | Pair rule | Semantics |
| --- | --- | --- |
| `trunc` | strictly narrower, same signedness | low bits, wraps mod `2^N` |
| `saturating` | strictly narrower, same signedness | clamps to the target range |
| `bits` | same width, opposite signedness | bit-pattern reinterpretation (`i32_bits_u32`, `u64_bits_i64`) |
| `checked` | strictly narrower, same signedness | `Result[target, Overflow]` — `Ok` in range, `Err(Overflow)` otherwise; requires the program to declare `Result[T, E]` (Ok/Err) and `Overflow` |

`bits` is the explicit path between `u32` and `i32` that widening and
narrowing deliberately lack: honest at the call site, free at runtime.

**The result of a checked form.** A checked conversion, a checked
arithmetic function (§11.1a) and a checked conversion from a float
(§11.3.4) give `Result[target, Overflow]`: the variant `Ok` with the value
when it is in range, and the variant `Err` with the variant `Overflow`
when it is not. `Result` and `Overflow` are the types the program has
under those names, which `import(std)` declares
(`75-standard-library.md` §5). No call of the program makes the value:
each lane makes it, and each finds the three variants **by name** in those
two types. The order a declaration lists its variants in, and what they
hold, choose nothing: with `Result[T, E]: type = Err: E | Ok: T` a value
in range is still `Ok`, in the built program, in a session and for
`oak prove`.

A checked form is refused where it stands (`OAK-T1107`) when the names are
not there to find:

- the program has no sum type `Result`, or none `Overflow`;
- `Result` does not take two type parameters, has no variant `Ok` or no
  variant `Err`, or its `Ok` does not hold the first type parameter or its
  `Err` the second;
- `Overflow` has no variant `Overflow`, or that variant holds a payload
  (the one spelling `Overflow: type = Overflow` aside, which is not
  settled: `90-backend.md` §5).

Variants beside these take nothing away. Whether a program may declare
`Result` and `Overflow` itself, or only import them, is not settled
(`docs/notes/v1-roadmap-2026-11.md`, Q65); the rule is about the names in
the type the checker resolved, wherever that type is declared, so it holds
under either answer. In a program of several packages that type is the
root package's or the library's, for a checked form in any package. A
`Result` that another package declares for itself is not what a form in
that package gives, and the form is refused there when the program has no
other; whether it should give the package's own is part of the same
question.

The same totality rule governs the arithmetic operators. `+`, `-`, and `*`
on a fixed-width type wrap mod `2^N` in that width at the expression itself
(so `full + 1` with `full: u8 = 255` is `0` before any store, and
`u16 * u16` never overflows an intermediate `int`); `/` and `%` trap on a
zero divisor and give the two's-complement result for `MIN / -1` (quotient
`MIN`, remainder `0`). Unary minus is total in the operand's own width: `-x` has the type of `x`
for signed and unsigned alike (two's-complement negation mod `2^N`, so
`-MIN` is `MIN` and `-x` for `x: u8 = 1` is `255`); moving between
signednesses stays explicit through `bits`. Ordering and equality on machine
integers follow the same operand rule as arithmetic: one signedness, with
widths promoting, and mixed signedness rejected. The C lowering realizes all
of this with width-specific helpers (unsigned computation, union punning for
signed results), never with C's promoted operators, whose signed overflow
would be undefined. The helper bodies are transliterated line for line
and proved equal to the fixed-width operators — the extraction's
semantics — in `spec/lean/Oak/ArithmeticRefinement.lean`, with the emitted
text pinned by `codegen/arithmetic_refinement_test.go`
(`65-machine-memory.md` §12).

### 11.1a Checked, saturating and trapping arithmetic

Wrapping is the operators' contract, not always the program's. Offsets,
lengths, sequence numbers, and epochs must *notice* the wrap, and a guard
written by hand before every `+` is the kind of code that is right in the
common case and wrong at the boundary. The arithmetic family makes the
intent a spelling, in the same `{type}_{op}_{kind}` grammar as the
conversions:

| Function | Result | Semantics |
| --- | --- | --- |
| `{type}_checked_add(a, b)`, `_sub`, `_mul` | `Result[type, Overflow]` | `Ok(exact)` when the mathematical result is in the type's range, `Err(Overflow)` otherwise |
| `{type}_saturating_add(a, b)`, `_sub`, `_mul` | `type` | the exact result clamped to the type's range, on the side it left |
| `{type}_trapping_add(a, b)`, `_sub`, `_mul` | `type` | the exact result when it fits; otherwise the program stops at a located trap (`oak: arithmetic overflow at file:line` in hosted builds, the bare trap freestanding), exactly as a failed `assert` does |

`type` is any fixed-width integer (`u8`..`u64`, `i8`..`i64`); both operands
have that type (untyped literals infer against it) and there is no implicit
widening between operands — the width is stated once, in the name. The
checked forms need the program to declare `Result[T, E]` (Ok/Err) and
`Overflow` like the checked conversions, and find `Ok`, `Err` and
`Overflow` in them by name (§11.1, "The result of a checked form");
`import(std)` provides both.
Saturation is defined by the exact result, so `i8_saturating_mul(-128, -1)`
is `127` and `u32_saturating_sub(1, 2)` is `0`. The trapping forms are the
overflow-loud posture for hot paths that would rather stop than branch:
`u64_trapping_add(lsn, 1)` never yields a wrapped log sequence number, and
the trap names the call site. There is no `wrapping` spelling: the operator
is it. A discipline profile that rejects the plain operators on integers
unless a wrapping intent is spelled remains direction — every loop counter
is a `+`, so the rejection needs an opt-in narrower than `strict`
(85-discipline.md) before it is useful. What is implemented is the narrow
report that catches the shape where accidental wrap is a security bug: an
unsigned `+` or `*` computed *inside an ordering comparison* (`off + len <=
cap`, `n * size < limit`) is reported as `OAK-T0701` at information
severity — listed by `oak vet`, rejected by no profile (85-discipline.md
§6a). The report names the carrier and the spelling that states the intent
(`u32_checked_add`, `u32_saturating_add`); subtraction is not reported,
because `off <= cap - len` is the recommended shape and its precondition
(`len <= cap`) is a guard the reader can see.

`spec/lean/Oak/ConversionRefinement.lean` does the same for the conversion
helpers of §11.1 — `trunc`, `saturating`, `checked` and `bits`
for every admitted pair, pinned by `codegen/conversion_refinement_test.go`
and `compiler/e2e_conversion_refinement_test.go`.
`spec/lean/Oak/CheckedArithmeticRefinement.lean` transliterates the C helper
bodies over the builtins' contract and proves them to this section — in
particular that each saturating side test picks the bound the exact result
left — with the emitted text pinned by
`codegen/checked_arithmetic_refinement_test.go`.

The interpreter computes the exact result in arbitrary precision and
compares it with the range (a trapping overflow is its error, as a failed
assertion is); the C backend uses the type-generic overflow builtins
(`__builtin_add_overflow` and friends), which report whether the exact
result fits without evaluating a signed overflow in C — the same gcc/clang
baseline the trapping helpers already assume. Both realizations are
exercised at every boundary value of every width by
`compiler/e2e_checked_arithmetic_test.go` and
`compiler/e2e_trapping_arithmetic_test.go` (in range through both, the
overflow trap per program through both), and the differential witness
requires them to agree. Division has no checked form: `/` and `%` already
trap on zero and are total otherwise (`MIN / -1` is `MIN`).

### 11.2 Generic functions monomorphize

```oak
max[T]: (a: T, b: T): T {
  a < b ? b | a
}

wide: u64 = max(u64(40), u64(2))     // inferred: max_u64
narrow: u32 = max[u32](2, 40)        // explicit instantiation
```

An UNCONSTRAINED generic function declaration is a template — never
checked or emitted generically. Each call site infers type bindings from
its argument types (bare type-parameter positions bind directly; `[N]T`
positions descend into the element) or supplies them explicitly; the body
is specialized through the single substitution authority
(`SubstituteTypeAST`) and the specialization is typechecked with concrete
types — instantiation-time checking, the record-template precedent: an
operation illegal for the concrete type fails at that instantiation
(`maskLow[T]` using `&` fails for `T = i32`, works for `u32`).

One rule is asked of a template where it is declared, since it is a rule
of the scope the declaration stands in and of no type: the rule against
shadowing (`83-modules.md` §3.4). A parameter of a template, and a local
its body declares, repeats no name that is in scope there, nor the
template's own name, and a local repeats no parameter of the template:
as in a function that is not generic and in one with a constraint, and
whether or not anything calls the template. An instance is checked where
its call stands, in a scope that holds the package and what the template
reads of the body around it, and the rule is not asked of its parameters
there, since what the program declares between the template and the call
is no part of the template's scope. So `g[T]: (p: T, n: u32)` beside a
parameter or a binding `n` was accepted, a local of a template could
repeat a parameter or a local of the function around it, and a template
that nothing calls was held to no name. A function with an
extensible-record parameter (`40-records.md` §15) is registered the same
way and held the same way. What the body of a template declares is in
scope for what follows it there, and that is read where an instance is
checked.

Specializations are appended to the program and templates removed BEFORE
the borrow checker, discipline analysis, lowering, and codegen run: every
safety gate sees only ordinary functions and runs on every instantiation.
The declaration of a template that is declared inside a body stays in the
body beside its specializations (below), and it is still no function of
the program. **No stage after the checker reads it**: not its signature,
whose types are over its type parameters, and not its body, which no
checker typed. What the declaration holds is read in each specialization,
where there is one, and is no part of the program where there is none. A
call cycle or a loop in it is none of the program's (`85-discipline.md`
§2 and §3); what it calls is performed by a specialization or by nothing,
and a function value in it enters no position (`60-effects-allocation.md`
§2 and §2a); a borrow, a store, a claim, a match and a local in it are
checked, decided, lowered and laid out in the specialization
(`50-borrowing.md`, `40-records.md` §6b, `90-backend.md` §5a and §6b);
and no emitter writes anything for it (`90-backend.md` §9,
`95-extraction.md` §4, `56-kernels.md` §2, `91-wasm.md` §2.2). So a template
declared in a body is, to every stage, what the same template of the
package is, and a program that declares one and never instantiates it is
the program without the declaration. A stage asks one question of a
function statement it meets in a body, whether it declares a template
(`typechecker.DeclaresTemplate`), and reads nothing of one that does.

The stages before the checker read a template as they read any
declaration, in a body as at package level: there the declaration is all
there is of the function, and a specialization is a copy of what they
leave. The lowerings of an early return and of `try` rewrite it
(`10-syntax.md` §2e and §2d), the reserved spellings are refused in it
(`83-modules.md` §7), its clauses declare and use effect names
(`60-effects-allocation.md` §2c), and the source inliner copies no body
that holds one: a helper that declares a function, a template among them,
keeps its call (`90-backend.md` §12). So the C emitted for a program that
declares a template nothing instantiates is not always the C of the
program without the declaration: the function around the declaration is
called where the same function without it is expanded into its callers.
Which calls are expanded is all that differs. The checker reads the declaration where it
stands for two rules, stated below: a template with a constraint is
checked against its contract there, and a template that reads a binding
of the function around it is refused there for the compiled lanes
(`OAK-T0401`).

Each stage after the checker that walks a body used to read the
declaration, most of them as a function of that body
(`docs/notes/library-language-requests-2026-11.md`, D56). The discipline
analysis refused a recursion in a template that nothing instantiates
(`OAK-D0101`), refused every template of a body whose own call is a tail
call, recorded its loops for the function around it (`OAK-D0103`), and
counted a call in it among the calls of the function it names, so that a
function whose only call of itself is a tail call was no loop. The layout
checks refused a generic sum type at the template's own parameter
(`OAK-R0305`), a claim over it (`OAK-R0302`), a local over the size limit
(`OAK-R0306`), a match the code generator does not lower (`OAK-C0301`)
and a type of a body that the declaration alone names (`OAK-C0303`). The
borrow checker checked the declaration without types (`OAK-B0000` for
`view(&a)` over a local `[2]T`) and counted its stores for the callers of
the function around it (`OAK-B0103`). The row checks held a function
value in it to its row (`OAK-E0105`). The C backend defined `[2]T` in its
signature over a C type that nothing declares, and made a function of
the unit of a function declared inside it: both passed `oak vet` and
stopped in the C compiler. The Lean extraction, the WebAssembly backend
and the Metal emitter had no case for the statement and left the function
around it outside their subsets.

One difference is left, and **not settled**. A generic function of the
package that holds an unsafe block is fixed at its first instantiation
(`25-type-inference.md` §7): a second one at another type is refused. One
declared in a body is not held to that, and every lane runs it at each
type it is called at. Which of the two holds for a generic function
declared in a body is the maintainer's; the programs keep running.

Call sites are rewritten to a call of the instance by name. The checker
and every stage after it find what a callee means by looking its spelling
up where the call stands: among the builtins, which are told from a
function by the spelling, and in the scopes around the call. So the name
the instance of a function is declared and called under is one no program
can write and no builtin has, `0spec_max_u32` (`83-modules.md` §7). Under
its flat spelling the instance was whatever else that spelling found
where the call stood: a conversion (`u8_trunc[T]` at `u32` is
`u8_trunc_u32`, and the C backend emitted the conversion), a function
declared in the body, a parameter. The emitted symbol is the flat
spelling's, `oak_max_u32`, as it was, and a message names the instance as
the source applies the template. An instance of a generic function
declared inside a body, and one of a template of another package, have
such a name already (`0in<n>_…`, `path__…`). The spelling is made from
the name the program gave the function: a generic function declared
under a builtin's name, or with a body under a layout query's, is
compiled under `0fn_<name>` (`83-modules.md` §3.4), and the instance of
`len[T]` at `u32` is `0spec_len_u32` with the symbol `oak_len_u32`, so a
function `len_u32` of the package, or another instance of that spelling,
is told from it as from any other, by the rule below. The template
and its ordered arguments identify an instance. A nominal refinement is a
distinct argument from its base. If two instances share a flat spelling
because a name contains an underscore, the compiler gives the second
instance a distinct internal symbol. Specialized sums, records, refinements,
and functions share this symbol allocation. A nested type argument retains
its full type application through substitution. The instantiation cache registers
before body checking, so recursive generic
functions terminate; generic functions calling generic functions
re-resolve concretely inside the specialized body. Uninferable parameters
demand explicit instantiation; unmangleable arguments fail closed
(`OAK-T1007`, below).

A specialization is the template's syntax with each type parameter
replaced by its argument, and nothing else differs between a generic
function and the same function written at those types. Whatever the body
says where no parameter stands means in every specialization what it
means there: a discard (`_ = e`), a deferred statement, an early return
and everything its lowering writes (`10-syntax.md` §2e), the order a block
declares for its reductions (`55-parallelism.md` §4). A type parameter may
stand wherever the body names a type: in an annotation, in the type of a
typed array literal (`[2]T{ x, x }`), as the constructor of a record
literal (`T { a: 1 }`), in a `Type.Variant` pattern, in the construction of
a variant (`T.Ok(v)`, `T.Bad`), in the parameters and the result of a
function literal, in the binders of a quantifier (`forall (v: T) { ... }`)
and in the annotation of a `try` binding (`v: T = try o`). Where the syntax
holds the type by one name, the constructor, the pattern and the variant,
the argument must be a type the source writes as one name; an argument
written as an application (`Box[u8]`) has no spelling there, and that
instantiation fails closed.
Each specialization is a copy of its own, so a diagnostic in one names the
template's file and place, however many there are, and a message names
the specialization as the source applies the template, `drop[u8]`
(`15-diagnostics.md` §4). A specialization belongs to the package of its
template whoever instantiates it: what it does with a `pub(opaque)` type of
that package (`83-modules.md` §6.2) is done inside the package, in every
place of its body.

The body of a generic function holds what the body of any function holds:
a function literal (`10-syntax.md` §3c) and a quantifier (`10-syntax.md`
§3e) among the rest, each specialized with the function. `T.Variant(v)`
and `T.Variant` construct the variant of the argument when the argument is
a declared sum type that has the variant, as `Status.Ok(v)` does where the
type is written (`30-adts-patterns.md`); at any other argument they are
what the same text is at that type, a call or a field access the checker
refuses.

Three things a specialization does not carry, and a generic function that
has one is refused where it is instantiated, with what is in the way and
where (`OAK-T1007`). None of them is a rule about generic functions: the
same function written at the type is not refused for it.

- A function declared inside the body, which a specialization does not
  carry yet. Declare it at package level.
- A binding with the name of a type parameter: a parameter, a local, a
  parameter of a function literal, a binder of a quantifier. The copy
  would read the name as the type.
- A function literal's capture of a parameter or an annotated local whose
  declared type names a type parameter, or is an extensible record type
  in a function that is a template of one (`40-records.md` §15). The
  storage of a capture is the argument list of a callee that is cloned
  for the call before any function is specialized
  (`60-effects-allocation.md` §11), and such a type is not yet a type the
  clone could take a value at. A capture of a binding of any other
  capturable type is specialized away there, in a generic function as in
  any other. Whether the capture should be settled on the specialization
  instead is open.

A type argument that has no name of its own is the fourth limit, and the
call is refused under the same code: a specialization is named by its type
arguments, and an array, a view, a span, a function type and a record
shape that no declaration names have none. What no function written at
the arguments would be accepted with is not a limit and is an error of
the call: a length computed from const parameters that is no length there
(`[N-4]T` at `N = 2`), a `Buffer` as a type argument.

What a template declares about itself beyond its signature, its body and
its effect clauses is not settled for its specializations, and is refused
on a generic function (`OAK-T1008`): a `(kernel)` marker (`56-kernels.md`
§1), a `dispatch` clause (`93-simd.md` §6) and a `laws` clause
(`10-syntax.md` §14a). A generic function is not a realization that a
`dispatch` clause names either. A specialization is an ordinary function:
it is not a kernel for the Metal emitter, it selects no realization and
it carries no law, so a marker on the template would be dropped where the
function is used. The function is written at its concrete types instead.
Region parameters are not type parameters (`50-borrowing.md` §8c), and a
kernel, a dispatched function and a function with laws keep theirs. A
specialization is never part of its package's exported surface
(`92-ffi.md` §2.9).

The name of a generic function is a value where the position gives it a
function type, and it is then the instance with that signature: an
annotated binding (`f: (u32) -> u32 = identity`), an argument
(`apply(identity, x)`), a result, a field, an element, a payload, the arm
of a conditional or a match that has a type to give. The type arguments are
read off the position's type as a call reads them off its arguments, and
the name is the instance for every stage after the checker, as a call's
callee is. Where no position gives a function type (`f := identity`, a
conditional called where it stands), or the type leaves a type parameter
out (`first[A, B]: (a: A): A` at `(u32) -> u32`), there is no instance to
name, and the value is refused where it is written (`OAK-T1005`). The name
used to be typed `fn(T) -> T` and left in the tree, and no stage after the
checker has a template: the interpreter reported an identifier not found
and the C compiler an undeclared name. A binding without a type is not
given an instance by its later uses. Whether it should be is not settled,
as for the constructor of a generic sum type (`30-adts-patterns.md` §2).
An explicit instantiation is written at a call, `max[u32](2, 40)`; as a
value, `max[u32]` is not a form.

A constrained generic function is a value the same way, and its contract
is checked at the type arguments the position gives, under the code a call
reports it with (`OAK-T0104`). So is a function with an extensible-record
parameter (`40-records.md` §15), which is a template of that parameter's
type: `f: (P) -> u32 = get` is `get` at the record type `P`. A position
whose function type the function cannot have, with another number of
parameters or with one type parameter at two types, is a mismatch of the
value and its position (`OAK-T1101`).

An argument of a call of a generic function is such a position once the
call's other arguments have determined the parameter's type, in whatever
order the parameters stand: with `apply[T]: (f: (T) -> T, x: T): T`,
`apply(same, u32(1))` takes `T` from `x`, and `same` is `same` at `u32`.
Where the other arguments leave a type parameter of the parameter's type
open (`lift[T, U]: (f: (T) -> U, x: T): U`), the value is refused
(`OAK-T1005`). The call used to be refused as one argument at two types,
under the fallback code.

The name stands for what its scope declares. A function declared inside a
body hides a generic function of the package, for a call and for a value
(`10-syntax.md` §3); the call used to be rewritten to the package's
instance, on every lane. A generic function declared inside a body is a
function there: naming it reads no binding of the body.

The instances of a generic function belong to its declaration, not to its
name. A specialization is named by the function and its type arguments
(`same_u32`), and a function declared inside a body may share its name
with another body's, or with the package's. So the checker keeps a generic
function declared inside a body under a name of its own, `0in<n>_<name>`
in the order the declarations are met, which no program can write
(`83-modules.md` §7), and names its instances from that: two bodies that
each declare `pick[T]` and call it at `u32` call two functions. A function
with an extensible-record parameter declared in a body is kept the same
way (`40-records.md` §15). A message names the function as the program
wrote it.

The body of an instance is read in the scope its template was declared
in, as that scope stood at the declaration: it names the declarations of
the body that stand before the template, the template among them, and the
package's for the rest, as the function written at the type does
(`10-syntax.md` §3). A template that reads nothing of the body, no
function declared there and no binding, has its instances among the
functions of the program. A template that reads one, or calls a template
that does, has its instances in the body: each is a function declared
where the template is, in scope where the template is, and every lane
runs it as it runs a function declared inside a body (`90-backend.md` §9).
One that reads a binding of the function around it is refused where code
is generated, at the template's declaration and whether or not anything
calls it (`OAK-T0401`, `60-effects-allocation.md` §11), and a session and
`oak prove` run it in the environment it was declared in.

The call of an instance is recorded as what the instance is
(`83-modules.md` §3.4): a declaration of the package for an instance that
is a function of the program, the function's own call inside it, and a
value in scope for an instance that is a function of a body, as the call
of any function declared in a body is. The record does not depend on a
contract. It did: the call of a constrained function is typed under the
name the program wrote and respelled afterwards, and it kept that name's
record, so the instance of a constrained function declared in a body,
which is a function of the program where the template reads nothing of
the body, was called as a value.

A template that calls the function around it reads the binding that
function's body holds for its own call, and so has its instances in that
body like one that reads any other binding there, with a contract or
without. A cycle through such an instance goes through a function of a
body, which is not lowered to a loop (`85-discipline.md` §2): the tail
cycle that is one loop, or a record `OAK-D0102`, for the same template at
the package is refused (`OAK-D0101`) for the template in the body.

The body of an instance was read at package level, with the generic
functions around its template and nothing else of the body. A template
that called a function of its body which hides a function of the package
called the package's, on every lane: with `pick` at package level and in
the body, `use[T]` declared after the body's called the first. One that
called a function of the body which hides nothing, or read a binding,
named nothing (`OAK-T1001`). And the generic functions were read as the
body stood when the instance was made, so `use[T]` declared above the
body's `pick[T]` called it, where the function written at the type calls
the package's.

The generic functions of a unit were kept by the name the program wrote.
A function declared inside a body then replaced the package's function of
that name for every call checked after it, in any function, and two bodies
shared the instance of the first at each type: every lane returned the
other function's value for a program `oak vet` accepted. The members of a
package were never affected, since each has a name of its package.

A type argument may itself be an instance of a generic type, a record's as
well as a sum's. `keep(p)` with `p: Box[u8]` and `keep[Box[u8]](p)` are one
specialization, `keep_Box_u8`, whose parameter has the type `Box[u8]`: the
argument is substituted as its application, never as an identifier spelled
with the instance's symbol, which would name another type. The same holds
where a generic record is instantiated at an instance, so the field of a
`Box[Box[u8]]` has the type `Box[u8]`. A parameter that applies a generic
record binds its type parameters from the types the argument's instance
was built from: `unbox[T]: (b: Box[T]): T` at a `Box[Box[u8]]` binds
`T := Box[u8]`.

An argument of a generic type may be a type that has no name of its own:
an owned array, a view, a span, a function type. `Opt[[4]u8]`,
`Box[(u8) -> u8]` and `Opt[[]u8]` are instances like any other, each with
its own representation on every lane. The template and its ordered
arguments identify the instance, as above, and such an argument is
identified by its spelling over its components: `[4]u8`, `[]u8`, `[*]u8`,
`(u8,u16)->u32`. No declaration can be spelled that way, so `Opt[[4]u8]`
is never the instance `Opt[arr_u8_4]` of a record the program names
`arr_u8_4`. In the instance's symbol the argument stands as a fragment of
an identifier, `Opt_arr_u8_4`, `Opt_view_u8`, `Opt_span_u8`,
`Opt_fn_u8_u16_to_u32`; two instances that would share a symbol are told
apart by their arguments, and the second takes the distinct internal
symbol, as above (`typechecker/structural_atoms.go`). Two things a type
carries are not part of the argument. The alignment fact of a view or a
span (`50-borrowing.md` §2a) says nothing about representation, so
`Opt[[align 64]f32]` and `Opt[[]f32]` have one symbol and one
representation. They remain two types: neither sum is assignable to the
other, a payload read through `Opt[[align 64]f32]` has the fact its
argument states, and one read through `Opt[[]f32]` has none. A generic
record is one nominal record for both applications, and its field claims
no alignment. The effect row of a function type is syntax the checked
type does not hold. Before this an
instance at such an argument had no symbol: a generic sum at one passed
`oak vet` and stopped in the C compiler (`void o`), and a generic record
refused the argument.

That is about the argument of a generic type. A generic function whose
own type parameter binds to an array, a view, a span or a function type
is still refused, as the fourth limit above says (`OAK-T1007`), and an
instance of a generic type is a named argument whatever it holds:
`keep(o)` with `o: Opt[[2]u8]` specializes. One instance is not a named
argument. An instance whose view or span states an alignment has the
symbol of the instance that states none, so the type has no name of its
own, and `keep(a)` with `a: Opt[[align 64]f32]` is refused by the same
limit, which says so. The spelling that identifies an instance would name
a specialization at an array as well. Whether a generic function should
take an argument that has no name is not settled here.

A generic type may apply another generic type to its own parameters, in a
record's field or a sum's payload and at any depth:
`Envelope[T]: type = Wrap: Box[Pair[T, u8]] | Empty`. The declaration is a
template and no instance: `Box[Pair[T, u8]]` there names nothing to emit.
An instance substitutes its arguments into the field and payload
expressions by the one substitution, so `Envelope[u16]` holds a
`Box[Pair[u16, u8]]`, with parameters in any order (`Pair[B, A]`) and const
arguments (`Ring[T, 4]`) alike. Every instance reached this way is an
instance of the program, whether or not an expression names it
(`30-adts-patterns.md` §1a).

A generic type may name its own instance where it does not store one: as
the argument of a type that keeps none of it, such as a typed index
(`Node[T]: type = struct { next: Idx[Node[T]], val: T }`), or behind a
view, a span or a function type (`kids: []Tree[T]`). The instance is built
once, and the name inside it means that instance, as the name of a record
that is not generic does inside its own declaration. A type whose fields
or payloads name a larger instance of it each time
(`Grow[T]: type = struct { more: []Grow[Box[T]] }`) has no last instance
and is rejected.

Constraint-carrying generics (`fn [T: Position] sum_xy(p: T)`,
constraints being record shapes, interfaces, or intersections) take the
same road with one addition: **the contract is checked at the
declaration** — the body is validated once against the constraint, so
reading a field the constraint does not grant is an error even if every
caller happens to provide it — and **every call checks its argument**
against the constraint (`OAK-T0104`, naming the inferred binding and the
missing requirement). A call that satisfies the contract specializes the
body exactly as an unconstrained call does, and the specialization is
checked again with the concrete type before emission. Constrained and
unconstrained templates are one mechanism with one emission path.

A generic function is a template of its package before any body is
checked, with a constraint or without, so a call above its declaration,
in the same file or in another of the package, is a call of an instance
as one below it is (`83-modules.md` §2). A function with a constraint was
made a template where its declaration was checked: a call above it met
its contract and was left as it was written, so `oak vet` accepted the
program and the C compiler stopped at a call of an undeclared function.

### 11.3 Floating-point types

**Status: §11.3.1–§11.3.8 implemented and tested, including the `f16`/`bf16`
storage formats, hexadecimal literals, the float vectors, float fields in
records with `size_of`/`align_of`/`offset_of` over float types, and the
complete v1 `math` package (`exp exp2 expm1 log log2 log1p sin cos tan asin
acos atan atan2 sinh cosh tanh asinh acosh atanh pow`). `Oak.Floats`
(`spec/lean/Oak/Floats.lean`) models the evaluation discipline of §11.3.3
— one rounding per operation over an idealised binary format, grouping as
the parse tree, `fma` as a single rounding — and proves that any two
conforming implementations agree on every expression, that rounding is the
identity on representable values (widening is exact), that addition and
multiplication commute, and, by decided witnesses, that reassociation and
contraction change results. Special values, overflow, and subnormals are
outside the model and are executed by the witness tests** (`STATUS.md` lists the implemented subset precisely). This section is
normative for the whole floating-point design. It was motivated by the ml
project's tensor-compiler pilot (`docs/notes/ml-feedback-2026-09.md`,
tier 2), whose numeric core cannot move into Oak without it.

#### 11.3.1 Types

| Type | Format | Role |
| --- | --- | --- |
| `f32` | binary32 | arithmetic type |
| `f64` | binary64 | arithmetic type |
| `f16` | binary16 | **storage** type |
| `bf16` | bfloat16 — the Brain floating-point convention (1 sign, 8 exponent, 7 fraction bits: the upper half of binary32), not an IEEE 754 interchange format; rounding and specials follow binary32 truncated to 16 bits | **storage** type |
| `f8e4m3` | OCP FP8 E4M3 (4 exponent bits, 3 fraction bits, bias 7; no infinities, NaN is `S.1111.111`, largest finite 448) | **storage** type |
| `f8e5m2` | OCP FP8 E5M2 (5 exponent bits, 2 fraction bits, bias 15; infinities and NaN as IEEE, largest finite 57344) | **storage** type |

`f32` and `f64` support arithmetic, comparison, conversion, and the
intrinsics of §11.3.5. The storage types support exactly four operations:
load, store, widening to `f32` (`f32(x: f16)`, `f32(x: bf16)`,
`f32(x: f8e4m3)`, `f32(x: f8e5m2)`, exact), and narrowing from `f32`
(`f16_round_f32`, `bf16_round_f32`, `f8e4m3_round_f32`,
`f8e5m2_round_f32`, round to nearest even). They have no arithmetic, no
comparison, and no literals. This is the surface that half-precision device
buffers and quantized inference need, and it keeps the arithmetic surface
at two types.

The 8-bit formats follow the OCP 8-bit Floating Point Specification (OFP8)
v1.0. Their overflow rules differ, and the `round` row keeps each format's
own: a value beyond 448 in magnitude rounds to the E4M3 NaN (the format
has no infinity to round to; 464, the tie between 448 and the NaN code,
rounds to the even 448), and a value beyond 57344 rounds to the E5M2
infinity. Every NaN narrows to the format's quiet NaN without payload and
widens quiet. Because clamping is the common contract for activations and
weights, the 8-bit formats also have a **saturating** narrowing,
`f8e4m3_saturating_f32` and `f8e5m2_saturating_f32`: finite overflow
clamps to the largest finite magnitude of the same sign, NaN stays NaN,
and an infinity stays an E5M2 infinity. Both narrowings are executed
bit for bit in the compiler's C helpers and in the interpreter, which the
tests sweep against each other over every 8-bit pattern and every `f32`
upper half (`compiler/e2e_f8_storage_test.go`).

Floating-point types are machine types in the sense of this chapter: they
are distinct from every integer type and from each other, they participate
in records, arrays, views, spans, ADT payloads, and generic instantiation
like any other scalar, and their layout is the IEEE interchange width
(1, 2, 4, or 8 bytes) with natural alignment.

#### 11.3.1a Block formats: MXFP4 (`import("mx")`)

Packed 4-bit with block scales is a block format, not a scalar, and it is
a library package rather than a type: `stdlib/mx.oak` implements the OCP
Microscaling (MX) MXFP4 block — thirty-two E2M1 elements (sign, two
exponent bits, one fraction bit; the eight magnitudes 0, 0.5, 1, 1.5, 2,
3, 4, 6) packed two to a byte under one E8M0 scale (an unsigned exponent
with bias 127, `2^-127` through `2^127`; `0xFF` is NaN) — in Oak over the
`f32` and `u32` bit operations, so it runs identically compiled and
interpreted.

| Name | Meaning |
| --- | --- |
| `mx.Fp4Block` | `struct { scale: u8, packed: [16]u8 }`, a proven 17-byte layout; element `i` is in `packed[i / 2]`, even indices in the low nibble |
| `mx.fp4_round_f32(x)` | nearest E2M1 code, ties to even; magnitudes past 6 clamp to 6; NaN is zero; infinities clamp with their sign |
| `mx.fp4_widen(code)` | the element's value as `f32`, exact |
| `mx.e8m0_widen(code)` | the scale's value as `f32`, exact |
| `mx.fp4_scale_of(values)` | the block scale: the largest power of two at or below the largest magnitude, divided by 4 (the largest E2M1 power of two), clamped to the E8M0 range; an all-zero block, or one whose largest magnitude is NaN or infinite, scales by 1 |
| `mx.fp4_quantize(values: [32]f32)` | the block: each value divided by the scale (an exact power of two) and rounded by `fp4_round_f32` |
| `mx.fp4_get(block, i)`, `mx.fp4_dequantize(block)` | the scale times the element, exact except where the product leaves the `f32` range |

The scale rule is OCP MX v1.0 §6.3 for a single block; the tie and clamp
rules are executed against a Go rendering of the same arithmetic over
every element code, every rounding tie, and a sweep of pseudo-random
blocks (`compiler/e2e_mx_test.go`). Element-wise arithmetic on a block is
not provided: a kernel widens to `f32` and computes there.

#### 11.3.2 Literals

A floating-point literal has a fraction, an exponent, or both:

```text
1.5    2.0e-5    1e3    0x1.8p1    0x1p-126
```

Decimal literals are converted to the target format by correct rounding
(round to nearest, ties to even) from the exact decimal value; hexadecimal
literals (`0x` mantissa with `p` binary exponent, C99 §6.4.4.2) are exact
when representable and otherwise correctly rounded; a hexadecimal literal
needs its `p` exponent, since a bare `0x1.8` would be ambiguous with
member access. A literal never has a sign of its own; `-1.5` is unary minus
applied to `1.5` — and a constructor sees through that minus: `f32(-0.5)`
types the negated literal at the constructor's width exactly as `f32(0.5)`
does (§11.3.4), where `f32(-x)` for an `f64` variable `x` still spells its
rounding.

Like integer literals (`25-type-inference.md` §3a), a floating-point literal
has no type of its own and takes the floating-point type its context
requires: `x: f32 = 1.5`, `y = 2.0e-5` for `y: f64`, `scale * 0.5` for
`scale: f32`. A floating-point literal in an integer context, or an integer
literal in a floating-point context, is an error at the literal: `x: f32 = 1`
is rejected and spelled `1.0`. A literal with no context at all is `f64`.
A literal that overflows its target format (`x: f32 = 1e39`) is rejected;
one that underflows rounds to a subnormal or zero by the same rule as any
other value.

#### 11.3.3 Semantics fixed in the specification

Floating-point behavior is part of Oak's semantics, not of the backend's
optimization level. The following hold in every backend, every profile, and
the interpreter:

- **Rounding.** Every arithmetic operation and conversion rounds to nearest,
  ties to even. There is no way to change the rounding mode.
- **Subnormals.** Subnormal values are produced and consumed exactly; no
  flush-to-zero, no denormals-are-zero.
- **No rewriting.** A backend may not reassociate, distribute, commute
  across a rounding, or contract floating-point operations. `a * b + c` is
  two roundings; the single-rounding form is spelled `fma(a, b, c)`.
  `x / y` is never rewritten as `x * (1 / y)`; `x - x` is not `0`; `x * 0` is
  not `0`; `x + 0.0` is not `x` (the sign of zero differs). This extends the
  no-hidden-work rule of `90-backend.md` §3 to numeric semantics: the
  written expression is the executed expression.
- **Grouping and evaluation order are semantics.** IEEE addition and
  multiplication are commutative but not associative and not distributive,
  so *which* operations are performed, in *which* grouping, is part of a
  program's meaning. The grouping of a floating-point expression is exactly
  its parse tree: the arithmetic operators are left-associative
  (`a + b + c` is `(a + b) + c`), parentheses group, and no phase may
  regroup. Operands evaluate left to right. Every operation rounds its
  result to its own type before the next operation consumes it — there is
  no excess intermediate precision, so an `f32` expression is computed in
  binary32 at every step even on a target whose registers are wider. Any
  operation over a sequence (a reduction, a dot product, a sum in a library)
  states the order in which it combines its elements, and that order is its
  contract (`55-parallelism.md` §4); `simd.reduce_add` in §11.3.7 is the
  first such statement. Commutativity may be relied on for values;
  `a + b` and `b + a` differ at most in which NaN a NaN result is, which
  is unspecified anyway.
- **Comparison.** `<`, `<=`, `>`, `>=` are false when either operand is NaN.
  `==` is false and `!=` is true when either operand is NaN, so `x == x` is
  the portable NaN test in expression form; `is_nan(x)` names it.
  `+0.0 == -0.0` is true. Because `==` is not an equivalence relation on
  floats, `derive.equal`, `derive.hash`, and `derive.compare`
  (`83-modules.md` §6.6) are **not derivable** over a type containing a
  floating-point field; the program writes the ordering it means
  (`total_order(x, y)` below is the IEEE 754-2019 `totalOrder`).
- **Exceptional results.** Division by zero, overflow, invalid operations,
  and inexact results yield the IEEE default result — an infinity, a NaN, or
  a rounded value. They never trap. Oak has no floating-point exception
  flags; a program that needs to detect these conditions tests the result
  (`is_finite`, `is_nan`).
- **Copies and operations.** Every use of a floating-point value is one
  of two things, and the bits of a NaN are specified for one of them only.
  A **copy** moves or reinterprets a value without computing: binding,
  assignment, passing and returning, storing to and loading from a field,
  an element, or a vector lane, the `bits` conversions of §11.3.4 in both
  directions, the constructor at a value's own width, and the sign-bit
  operations `-x`, `abs`, and `copysign`. An **operation** computes:
  arithmetic (`+ - * /`, `fma`, `sqrt`), the integer roundings (`floor`,
  `ceil`, `trunc`, `round`, `round_even`), `min`/`max` and
  `min_num`/`max_num`, every conversion between formats (the widening
  constructors and the `round` and `saturating` rows of §11.3.4), and the
  library functions of §11.3.6. An expression that is written as an
  operation is an operation whatever its operands are: `x * 1.0`,
  `x + -0.0`, and `f32_round_f64(f64(x))` are operations even though they
  return every non-NaN `x` unchanged.
- **The NaN result of an operation is some NaN.** Whether an operation's
  result is a NaN is specified, by IEEE 754 and the rows of §11.3.5. Which
  NaN it is — its sign, its quiet bit, and its payload — is unspecified,
  within one bound: the result is a signaling NaN only if an operand is a
  signaling NaN, so a program that never makes a signaling NaN (only a
  `bits` conversion, a storage format's bytes, or foreign data can) never
  sees one. Beyond that bound the pattern may or may not be an operand's,
  and may differ between the interpreter, the compiled lanes, and the
  native lane, between optimization levels, between targets, between a
  constant the compiler folds and the same expression evaluated at run
  time, and between two evaluations of the same expression in one program.
  A program observing the NaN result of an operation through
  `u32_bits_f32` sees *some* NaN and may rely on nothing else about it.
  Everything about the bit pattern of every non-NaN result is determined.
  This is the NaN rule of LLVM's default floating-point environment (a
  NaN result is the preferred NaN, a quieted operand, an unchanged
  operand, or a target-specific NaN). WebAssembly leaves the sign and the
  payload open in the same way but guarantees the quiet bit, which Oak
  does not. The rule is what licenses the one family of rewrites this
  section admits: an implementation may replace an operation by a copy of
  an operand exactly when the two differ at most in which NaN a NaN result
  is (`x * 1.0` by `x`, `x + -0.0` by `x`, a widening immediately narrowed
  again by its operand). No other value-changing rewrite is admitted;
  `x + 0.0` is still not `x`. Two rows say more than this rule. The
  storage formats `f8e4m3` and `f8e5m2` define the NaN their conversions
  yield (§11.3.1), in every lane. And `min_num`/`max_num` decide between a
  number and a NaN by the quiet bit (§11.3.5): a signaling NaN beside a
  number yields the number or some NaN, the one place where an
  implementation's choice of NaN can change whether a later result is one.
- **Copies keep the pattern.** What does not compute does not change a
  value's bits. Every copy keeps the whole pattern of a NaN: its sign (as
  the sign-bit operation sets it), its quiet bit, and its payload. A
  signaling NaN stays signaling through all of them, so
  `u32_bits_f32(f32_bits_u32(p)) == p` for every `p`, likewise for every
  `bits` pair of every format, and a constant initializer that only copies
  folds to the same pattern the running program would compute. No
  rewrite may change a copy, and none may turn a copy into an operation.
  An implementation that carries a narrow float in a wider one (an
  interpreter holding `f32` in binary64) must not let its carrier's
  conversions stand in for a copy, because they quiet a signaling NaN.
- **A program that needs one NaN writes it.** A program that stores,
  hashes, orders, or compares NaNs by their bits, and so needs a particular
  pattern, tests the result with `is_nan` and substitutes the constant it
  means — `is_nan(x) ? f32_bits_u32(u32(0x7FC00000)) | x` — which is a
  copy from there on. `total_order` and an ordering keyed on the bits
  (`cmp.total_f32`, `84-cmp.md` §4.1) order every pattern, and so place an
  operation's NaN result wherever the pattern the implementation chose
  falls: at one of the two ends, which end and where within it unspecified.

Consequently, two Oak programs computing the same sequence of operations of
§11.3.5 produce, on every conforming implementation, bit-identical non-NaN
results and a NaN in exactly the same places, the result of
`min_num`/`max_num` beside a signaling NaN excepted. Two things are allowed
to differ: which NaN an operation's NaN result is, by the rule above, and
the transcendental library of §11.3.6, which says by how much.

**Reproducibility is tested, not assumed.** The witness for the rules above
is a differential fuzz (`compiler/differential_float_test.go`): random `f32`
and `f64` expression trees over every grouping of `+ - * /`, unary minus,
and the intrinsics of §11.3.5, with leaves drawn from the IEEE special
values (signed zeros, infinities, NaN, subnormals, the largest finite value,
the 2^53 boundary, non-representable decimals), must agree bit for bit
between an independent reference, the compiled C program, and the
interpreter — on every host the continuous integration runs, which spans
two architectures and two C compilers. A NaN result compares as a class,
since which NaN it is is unspecified. The copy and operation rules have
their own witness (`compiler/differential_float_nan_test.go`): quiet and
signaling NaNs of both signs over several payloads, in `f32`, `f64`, and
the storage formats, as a constant and as a run-time value. Through every
copy, reinterpretation, and sign-bit operation above, and through
`total_order` and an ordering keyed on the bits, they must come out bit
for bit the same in a reference over the patterns, the compiled C program
at optimization levels 0 and 1, the native lane, and the interpreter.
Through every operation — the identities a C compiler removes among them —
every lane must return a NaN exactly where the reference does and the same
bits everywhere else; the test fails when one lane returns a number where
another returns a NaN, and reports, without failing, how many NaN results
each lane left signaling. Any proposed backend, optimization, or host must
pass these witnesses before it is called conforming.

#### 11.3.4 Conversions

Widening between floating-point types is implicit and exact:
`f64(x: f32)`, `f32(x: f16)`, `f32(x: bf16)`. Every other move is an
explicit named conversion in the `{target}_{op}_{source}` scheme of §11.1;
every operation is total:

| Op | Pairs | Semantics |
| --- | --- | --- |
| `round` | `f32_round_f64`, `f16_round_f32`, `bf16_round_f32`, `f8e4m3_round_f32`, `f8e5m2_round_f32`; `fN_round_iM` for every integer type `iM`/`uM` | round to nearest even; integers not exactly representable round like any other value (`f32_round_i32(16777217)` is `16777216.0`); the 8-bit formats overflow by their own rule (§11.3.1) |
| `bits` | `f32_bits_u32`, `u32_bits_f32`, `f64_bits_u64`, `u64_bits_f64`, `f16_bits_u16`, `u16_bits_f16`, `bf16_bits_u16`, `u16_bits_bf16`, `f8e4m3_bits_u8`, `u8_bits_f8e4m3`, `f8e5m2_bits_u8`, `u8_bits_f8e5m2` | bit-pattern reinterpretation, total in both directions; every bit pattern is a valid float, and a NaN keeps its quiet bit and payload (§11.3.3, copies keep the pattern) |
| `trunc` | `iM_trunc_fN`, `uM_trunc_fN` | toward zero; **traps** when the truncated value is outside the target range or the source is NaN |
| `saturating` | `iM_saturating_fN`, `uM_saturating_fN`; `f8e4m3_saturating_f32`, `f8e5m2_saturating_f32` | toward zero, clamped to the target range; NaN yields `0`. Into the 8-bit formats: nearest even, finite overflow clamped to the largest finite magnitude, NaN kept |
| `checked` | `iM_checked_fN`, `uM_checked_fN` | `Result[target, Overflow]`; `Err(Overflow)` for out of range and for NaN |

The integer constructor form `f32(x: i32)` is **not** provided, because it
would be exact for some widths and rounding for others; the program spells
the rounding (`f32_round_i32`). `f64_round_i32` and `f64_round_u32` happen
to be exact for every input and are still spelled `round`, so the reader
never has to know which pairs are lossless.

The reverse form `u8(x: f64)` is **not** provided either. An integer
constructor takes an integer (§11.1), and a float outside the target's
range has no value a constructor could give it, so the program spells what
happens there: `u8_trunc_f64` traps, `u8_saturating_f64` clamps,
`u8_checked_f64` returns `Result`. This holds for every integer
constructor, the target-width types and the aliases included, for every
floating-point type, and for a literal operand: `u64(1.5)` is an error at
the literal (§11.3.2). The diagnostic (`OAK-T1101`) is at the operand and
names the three conversions for the pair.

`f32 ↔ c.Float` and `f64 ↔ c.Double` are the bit-preserving constructor
rows already in `92-ffi.md` §2.2 and become implementable with this section.
The storage formats have no `c` counterpart; `f16` and `bf16` cross the
boundary as `u16` bit patterns, `f8e4m3` and `f8e5m2` as `u8`.

#### 11.3.5 Intrinsics under the three-witness rule

The intrinsics below are **correctly rounded**: the result is the exact
mathematical result rounded once by §11.3.3. Only correctly rounded
operations can satisfy Oak's three-witness rule (`92-ffi.md` §3.1) — the
interpreter, the target lowering, and the portable lowering must agree
bit for bit, a NaN result as a NaN (§11.3.3) — so this set is exactly the
set that admits three equal witnesses.

| Operation | Spelling | Notes |
| --- | --- | --- |
| add, sub, mul, div | `+ - * /` | operators; `%` is not defined on floats |
| negate | `-x` | flips the sign bit, including of NaN and zero |
| fused multiply-add | `fma(a, b, c)` | one rounding of `a * b + c` |
| square root | `sqrt(x)` | `sqrt(-0.0)` is `-0.0`; negative input yields NaN |
| absolute value, copy sign | `abs(x)`, `copysign(x, y)` | bit operations; total on NaN |
| integer rounding | `floor(x)`, `ceil(x)`, `trunc(x)`, `round(x)` | `round` is ties away from zero (C `roundf`), `round_even(x)` is ties to even; results are floats |
| minimum, maximum | `min(x, y)`, `max(x, y)` | IEEE 754-2019 `minimum`/`maximum`: a NaN operand yields NaN, and `-0.0` is less than `+0.0`. The number-preferring form is spelled `min_num`/`max_num`: a quiet NaN beside a number loses to the number, two NaNs yield NaN, and a signaling NaN beside a number yields the number or some NaN, unspecified (IEEE 754-2008 `minNum` yields a NaN there, 754-2019 `minimumNumber` the number, and the targets' instructions differ the same way) |
| classification | `is_nan(x)`, `is_finite(x)`, `is_infinite(x)`, `is_normal(x)` | return `Bool`; total |
| total order | `total_order(x, y)` | IEEE 754-2019 `totalOrder` as a `Bool`; the ordering `derive.compare` would otherwise need |

Each intrinsic is generic over `f32` and `f64` and monomorphizes like
§11.2; there are no `f16`/`bf16` forms. `Oak.Float` (Lean, planned with the
implementation) states the correctly-rounded contract for each row and
proves the algebraic laws that do hold — `neg` and `abs` are total bit
operations, `copysign` composes, `min`/`max` are commutative on non-NaN
inputs — and does not attempt to prove anything about a transcendental
value.

#### 11.3.6 Transcendentals: a fourth witness

`exp`, `exp2`, `log`, `log2`, `pow`, `sin`, `cos`, `tan`, `tanh`, and their
relatives are **not** intrinsics. They live in a `math` package of the
standard library, and each function documents an error bound in ulps
(units in the last place) relative to the correctly rounded result. The
bound is part of the function's contract; a bound of 1 ulp is the target
for the v1 library and no function ships without a stated bound.

**Implemented** (`stdlib/math.oak`, `import("math")`): `exp`, `exp2`,
`expm1`, `log`, `log2`, `log1p`, `sin`, `cos`, `tan`, `asin`, `acos`,
`atan`, `atan2`, `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh`, and
`pow` over `f64` and their `_f32` forms, written in Oak itself — the fdlibm
algorithms over the correctly rounded primitives of §11.3.5, with
Cody–Waite split constants spelled as hexadecimal literals. The
trigonometric functions reduce by fdlibm's three-round Cody–Waite
subtraction for |x| < 2^20 π/2 and by a Payne–Hanek reduction beyond it:
the 53-bit significand of x times the 32-bit limbs of 2/π that matter,
exact in integer arithmetic, modulo 4, with the 192-bit remainder converted
to a double-double before the kernels; `sin(1e22)`, the largest finite
`f64`, and Kahan's hardest argument (6381956970095103 · 2^797) are all
within the bound. Because every operation they use is bit-exact across
implementations, the interpreter and every backend produce **identical
bits**; this is the bit-exact implementation the last paragraph of this
section asks for, and the one a program that reproduces training runs
should use. Documented bounds: 1 ulp for `exp exp2 expm1 log log2 log1p sin
cos tan asin acos atan pow`; 2 ulp for `atan2` (atan's error plus the π
correction, observed near 1 ulp), for `tanh` (it composes `expm1` with a
division; the witness observes up to about 1.5 ulp), and for `sinh cosh
asinh acosh atanh`, which are compositions of `exp`, `expm1`, `log`,
`log1p`, and `sqrt` (observed up to about 1.4 ulp). `atan2` follows C99
Annex F.9.1.4 for its special values (signed zeros, ±π, ±π/2, and ±π/4 or
±3π/4 for two infinities). `pow` follows IEEE 754-2019 and C99
Annex F.9.4.4 for its special values — x^0 and 1^y are 1 even for NaN,
signed zeros and infinities follow the parity of an integer exponent, a
negative base with a non-integer exponent is NaN — and representable
integer powers are exact. The `_f32` forms compute at `f64` and round once
and are within 0.5 ulp on the witness corpus. This completes the v1
library; a correctly rounded (0.5 ulp) tier would be a separate design.

Their verification rule is the **fourth witness**: the interpreter, target
lowering, and portable lowering are each compared to a correctly rounded
reference (an arbitrary-precision evaluation in the test harness) and must
lie within the documented bound. They are *not* required to agree with each
other bit for bit, because libm implementations legitimately differ in the
last place — the ml project observed one ulp of disagreement between two
`exp2f` implementations linked into one process — and pretending otherwise
would make the three-witness rule unsatisfiable. A program that needs
bit-exact transcendental results across implementations must use one
implementation (the `math` package's own) and must not call through
`c.extern` to a system libm for the same function. The witness is
`compiler/e2e_math_test.go`: an arbitrary-precision reference (`math/big`,
320 bits) over a corpus of special points and random arguments per
function and width; it reports the worst observed error per function and
fails on any case beyond the documented bound, and it additionally
requires the compiled and interpreted results to be bit-identical, which
the Oak-source implementation guarantees. The trigonometric corpus includes
the `f64` nearest to k π/2 for random k (arguments whose true remainder is
far below their own ulp), arguments up to the largest finite `f64`, and
Kahan's hardest reduction case; the `pow` corpus covers every Annex F
special case, both signs of base with integer and non-integer exponents,
and results at the overflow and subnormal boundaries; the inverse
functions are checked at each of their interval boundaries (7/16, 11/16,
19/16, 39/16 for `atan`; 0.5 and 0.975 for `asin`; 2^-26, 2, 2^26 for the
hyperbolic inverses) and at arguments within 10^-15 of ±1.

#### 11.3.7 Floating-point SIMD

`93-simd.md` §1.2a defines `simd.F32x4` and `simd.F64x2` (implemented). With
this section they carry the operations `add sub mul div fma min max sqrt neg abs` (lane-wise,
each lane obeying §11.3.3 and §11.3.5), `splat`, `load`, `store`,
`extract_E(v, lane)`, `insert_E(v, lane, x)`, and the horizontal reduction
`simd.reduce_add_E`. Because floating-point addition is not associative, the
reduction's grouping is its semantics (`55-parallelism.md` §4, last option):
`reduce_add_f32x4(v)` is `(v[0] + v[1]) + (v[2] + v[3])` and
`reduce_add_f64x2(v)` is `v[0] + v[1]`, each `+` rounded by §11.3.3. A
backend that has a horizontal-add instruction may use it only if the
instruction produces exactly this grouping. Loads and stores trap on
out-of-range offsets like the integer vectors.

#### 11.3.8 Lowering and interpretation

- **C backend.** `f32` lowers to `float` and `f64` to `double`; `f16` and
  `bf16` lower to `uint16_t` storage and `f8e4m3` and `f8e5m2` to
  `uint8_t`, each with conversion helpers. Every emitted
  translation unit begins with `#pragma STDC FP_CONTRACT OFF`, and the
  `oak run`/`oak test` drivers pass `-ffp-contract=off` (and never
  `-ffast-math`, `-Ofast`, `-ffinite-math-only`, or `-fno-signed-zeros`) to
  the system compiler, so §11.3.3 holds through the C compiler as well.
  Intrinsics lower to the C99 `<math.h>` functions that C99 §F.9 requires to
  be correctly rounded or that are single instructions on every supported
  target (`sqrtf`, `fmaf`, `fabsf`, `copysignf`, `floorf`, `ceilf`,
  `truncf`, `roundf`, `rintf`); `min`/`max` lower to a branch-free helper
  with the 2019 NaN semantics, because `fminf`/`fmaxf` implement the 2008
  ones. Trapping `trunc` conversions lower to a range-checked helper, never
  to C's undefined out-of-range cast.
- **Interpreter.** Go's `float32`/`float64` arithmetic is correctly rounded
  for the operator set and `math.Sqrt`, `math.FMA`, `math.Floor`, `math.Ceil`,
  `math.Trunc`, `math.Round`, `math.RoundToEven`, `math.Copysign`, and
  `math.Abs` are exact or correctly rounded, so the interpreter is a valid
  first witness for every row of §11.3.5. `f32` intrinsics are evaluated in
  `float32` (not via `float64` with a final narrowing, which double-rounds);
  `fma` on `f32` uses the exact `math.FMA` on widened operands, which is
  correct because a binary64 product of two binary32 values is exact.
- **Assembler.** The typed assembler (`94-assembler.md`) does not gain
  floating-point registers in this increment.

#### 11.3.9 What this section does not decide

Declared numeric modes that permit reassociation (`55-parallelism.md` §4,
third option), floating-point atomics, a decimal type, and `f128` are not
part of v1. Each is a separate proposal; none may weaken §11.3.3 for
programs that do not opt in.

## 12. Refinement types

```oak
Slot: type = u16 where value < u16(8)
Even: type = u8 where value % u8(2) == u8(0)
```

`Name: type = Base where pred` declares a nominal type whose values are the
values of `Base` — a machine integer type — that satisfy `pred`, a `Bool`
expression over `value`, the candidate, checked like any expression with
`value` bound at the base (`OAK-T0602` for a base that is not an integer
type or a predicate that is not `Bool`). `where` is contextual.

A refined value flows to its base freely: assigning it to a `u16`, passing
it to a `u16` parameter, and arithmetic on it all drop the refinement, as
arithmetic drops any nominal distinction. A base value becomes refined only
through the checked construction `Name(v)`: the value is returned if `pred`
holds and the program traps otherwise, the same trap as a failed
`assert`. Nothing else produces a refined value, so a binding of a refined
type carries `pred` as a fact wherever it is in scope. The construction is
a call of the type's name in every scope the type is in: a function
declared in a body may not take the name (`OAK-T1003`, `83-modules.md`
§3.4).

Two rules keep that sentence true of every expression. An operator reads a
refined operand at its base and yields a base value: `s + s`, `s % n`,
`s | m`, `s << k`, `-t` and `^s` have the base type whatever refinements
their operands carry, a literal peer is typed at the base (`s + 9` is a
`u16` sum, `s < 8` an ordinary comparison), and an untyped array literal
whose elements disagree (`[s, n]`) has base elements. The result returns to
the refinement only through the construction: `t: Slot = s + s` is refused
(`OAK-T1101`) and `t: Slot = Slot(s + s)` is checked, so a generic body
that returns `a + b` as `T` does not instantiate at a refinement (§11.2).
An integer literal written where a refined type is expected — a
declaration, an assignment, an argument, a record field, an array element,
a sum payload, a returned value — is checked at compile time and never at
run time: it is admitted exactly when the static discharge below proves
`pred` of it, as it would for the construction `Name(literal)`.
`s: Slot = 5` is legal and costs nothing; `s: Slot = 14` is refused
(`OAK-T0603`), as is a literal whose predicate the discharge does not
decide, for which `Name(v)` remains the spelling that checks at run time.
A negated literal (`-5` where a refinement of `i16` is expected) is one
literal, and an argument is an assignment to its parameter: `at(p, 13)`
with a `Slot` parameter is the same error.

Storage keeps the sentence true as expressions do. Two forms fill storage
at a base type whatever type the storage was declared with, and each
refuses a refinement there (`OAK-T0604`). A scalar view of a record view
(`50-borrowing.md` §8d) never has a refinement as its target, and
`span_as`, its writable form, is not taken over a refined field:
`span_as[u16]` over `Rec: type = struct { p: Slot, q: Slot }` would store
any `u16` into a `Slot`, and `view_as[Slot]` over `u16` fields would read
a `Slot` that no construction checked. `view_as[u16]` over `Slot` fields
only reads, each field at its base, and is admitted. An atomic cell holds
a base value (`65-machine-memory.md` §1): a cell starts at zero and
`atomic_fetch_add_*` adds in place, so `Atomic[Slot]` is not a type. Both
are declared at the base, and a value read from them returns to the
refinement through `Slot(v)`. The third way storage comes to hold a value
with no construction, zero initialization, is decided in §12.2 below.

That fact is the point (`50-borrowing.md`, extent facts): a parameter or a
binding of a refined type contributes `pred` with `value` read as the
binding to the extent facts, so `TABLE[i]` with `i: Slot` and an
eight-element `TABLE` is proven and emitted unchecked. The bounds check
moved from every access to the one construction, where it can often be
folded away (a literal argument) or discharged by a theorem
(`125-verification.md`).

Representation: the base's. The backend emits `typedef` of the base and one
guard function per refinement (`oak_refine_Name`); the interpreter binds the
name to the assertion; the prover enumerates a refined parameter as the
base values the construction accepts. The Lean extraction types a
refinement as its base, states a construction as the value guarded by its
predicate (`none`, the trap, otherwise), and gives a theorem over a
refined parameter the predicate as a hypothesis (`125-verification.md`
§5).

**A refinement under the name of a builtin type.** A function may not
take the name of a primitive type (`OAK-T1003`, `83-modules.md` §3.4).
Nothing refuses a type that does: `u8: type = u16 where value < 300` is
accepted, and the compiler's own tests declare it
(`compiler/e2e_refinement_globals_test.go`). The name then means two
things by where it stands. A call of it, `u8(x)`, is the construction of
the refinement, in every scope. Where a type is written, `x: u8`, a
parameter, a result, a field, an element, a payload, a type argument, it
is the builtin, so no annotation names the refinement: a value of it is
held by a binding whose type is inferred, and flows to its base.

Every stage reads which of the two a call is from the checker
(`ast.CallBinding`), never from the callee's name, and holds the value as
its base, never as the builtin of its name: the interpreter, the C
backend (`90-backend.md` §5b, §6a), the evaluation of top-level
initializers (`60-effects-allocation.md` §10a), the Lean extraction
(`95-extraction.md` §4), and the analyses between the checker and the
backends, the borrow checker, the discipline analysis and the effect
analysis (`83-modules.md` §3.4). The same holds under the name of any
builtin, not only of a type: `view: type = u16 where value > 5` is
accepted, `view(x)` constructs it, and the borrow checker, which read the
callee's spelling, refused the construction by the builtin's rule
(`OAK-B0000`; `OAK-B0109` under `str_bytes`). A kernel has no
construction of a refinement
under any name (`56-kernels.md` §2). Stages that read the name first had
each a program of their own: the C backend declared an inferred local of
`uint: type = u64 where value > 5` at the builtin's 32 bits, and the
elements of a list of the `u8` above as bytes; the extraction stated
`u32(u8(x))` as the builtin's conversions, a definition under which a
theorem that is false of the program holds; the Metal emitter stored 44
for 300 on the device.

Whether a type may take the name of a builtin type at all is **not
settled**, and a program that declares one is refused today where it does
not name the type at all. What the compiler writes for a program it writes
with the builtin's name, as a call: the zero of the cell an early return
stores to, in a function whose result is the builtin, and the conversions
of the code generated for `derive.hash`. Both are the refinement's
construction in such a program, and both are refused for every command
(`OAK-T1101`, "expected type u8 ..., got u8 ..."; `OAK-T1103`), whether or
not the program constructs the refinement. So is an instance of a generic
type or function at such a refinement: the checker spells the argument by
the refinement's name and reads the builtin back (`OAK-T1101`). A type
that is another type under such a name, `int: type = i64`, is accepted and
then ignored where the name is written; a record field or a payload
annotated with it stops a build in the C compiler on the layout
agreement, where the name's builtin and its declaration disagree about a
size.

Static discharge: when the facts in scope prove the predicate of the
argument, the construction is emitted as a plain conversion with no guard.
The predicate is read by shape, and each shape is discharged by a law the
extent facts already carry (`50-borrowing.md`, `Oak.Extents`) or by
evaluation:

- `value < K`, `value <= K` with a literal `K`: the argument is proven
  below the bound by the index laws — a loop counter under its guard, a
  masked value, a literal, a value already refined by a tighter type;
- `value >= K`, `value > K`: a literal lower bound on the binding in scope
  (a guard `k >= 1`, a refined parameter), or a constant;
- `value % K == 0` with `K` a power of two: the argument's low bits are
  zero by its shape — `p << 12`, `a & ~4095`, `x * 2`, a sum, difference,
  or bitwise combination of such terms, a conversion of one. Wrapping
  arithmetic keeps a power-of-two divisor's low bits, which is why `K`
  must be one;
- `a && b` requires both parts. For `a || b`, proving `a` is sufficient.
  Proving only `b` also requires that `a` always evaluates to a Boolean.
  For example, `u8(12) / value < u8(2) || value >= u8(0)` still
  evaluates its division. Division by a nonzero constant always returns a value.
- a constant argument supplies `value` at the base width. Each arithmetic
  expression in the predicate uses its own checked width. In
  `u16(value) + u16(255)`, a base-`u8` value of one gives 256.
  `Even(u8(4))` costs nothing and `Even(u8(7))` keeps its guard and traps;
- an argument already of a refinement with the same base and predicate
  (`Even(e)` with `e: Even`).

A construction in a statement the parser copies to several places — a
deferred statement, or the statements after a conditional whose arm returns
— loses its guard only when every copy is discharged (`50-borrowing.md`,
"One position, several copies").

Conversely an index that is a construction `Name(e)` is proven below the
predicate's upper bound — the tightest `value < K` conjunct — whether or
not the guard was discharged: the guard trapped otherwise. So
`TABLE[Slot(i)]` under `i < 8` costs nothing at all, and `TABLE[Slot(n)]`
for an arbitrary `n` costs the one guard. Anything the shapes do not cover
keeps its guard: a check that stays is a runtime check, never a silent
assumption.

A refined return type is a postcondition: `low: (x: u16): Slot =
Slot(x & u16(7))` must construct (returning the bare `u16` is refused), and
a caller may index through the call directly — `TABLE[low(x)]` is proven,
because any expression of a refined type is below the bound.

A record field of a refinement
type has its base's representation, and a store through a refined index
is proven like a read — the shape of a hash state whose fill field is a
`value < 64` refinement: every byte stored into the block is proven, and
the construction that advances the fill is discharged by the arm it sits
in (`fill < 63 ? { fill = Fill(fill + 1) } | { compress; fill = Fill(0) }`).

`oak vet` reports the count of constructions discharged statically and
guarded at run time, so the checks a program still pays are never hidden.

**What a predicate may hold** is **not settled**: the sentence at the head
of this section says an expression over `value`, and not what else is in
scope. The checker types a predicate with the candidate, the const
parameters of a generic refinement (§12.1), the types of the package, the
compiler-known libraries and the builtins in scope, and nothing else of
the package. So it accepts operators, literals and conversions over the
candidate, the construction of another refinement, a member of a library
(`arm64.rev32(u32(value)) > 5`, and `u64(value) < arm64.read_cntvct_el0()`,
which reads a register of the machine), a function literal called in
place, an index into an array literal, and the length of a literal's
text. It refuses, as an unbound name (`OAK-T1001`), a function of the
package, an extern binding, a binding or an array of the package, a
method of one of its types, and the refinement itself; an atomic load of
a cell of the package has no cell to name (`OAK-T0000`), and a register
is made only in an `unsafe` block, which a predicate cannot hold
(`OAK-B0124`). A test holds these forms one by one
(`compiler/refinement_reach_test.go`).

The borrow checker reads a predicate, since a construction runs it and
nothing else: a construction reaches the owners its predicate names and
calls what the predicate calls (`50-borrowing.md` §2). With the forms
above no owner can be named, so a construction whose predicate holds only
operators, literals, builtins that reach nothing and the constructions of
other such refinements may stand while a package array is lent; any other
form leaves the construction a call of something unknown, which may reach
every owner. Three of the accepted forms are not built by the C backend
today, a member of a library, a function literal and an index into a
literal in a predicate: `oak vet` accepts the program and a build stops
in the C compiler at the guard of the refinement (`call to undeclared
function`).

### 12.1 Generic refinements

```oak
Handler: type = struct { id: u32 }
IrqId[N: u32]: type = u16 where value < N

route: (table: [4]Handler, i: IrqId[4]): Handler = table[i]
```

A refinement whose type parameters are integer constants (§11, const
parameters) is a template over the predicate. Each application `IrqId[4]`
— in a parameter or binding type, in a field type, in a construction
`IrqId[4](v)` — is a distinct nominal refinement whose predicate has the
literal substituted (`value < 4`), so `IrqId[4]` and `IrqId[8]` are not
assignable to each other and each carries its own bound as a fact:
`table[i]` above is proven, and `table[IrqId[4](k)]` under `k < 4` is
discharged at the construction too. Applications are specialized before
checking, into declarations named like record instantiations (`IrqId_4`),
and every later phase — the extent facts, the backends' guards, the Lean
projection, the interpreter, the prover — sees only those. Arguments are
integer literals within the parameter's kind (`IrqId[300]` with `N: u8` is
an error, `OAK-T0602`); an application with the wrong count of arguments
or a parameter that is a type rather than a constant is refused the same
way, and so are the template's name alone (`i: IrqId`), an argument that
is a type (`IrqId[u8]`), and a list that is too long: `IrqId[4, 4]` is two
arguments, not the array `[4]IrqId[4]` (§11.0a). An application whose
argument is the const parameter of an enclosing
template — a record template's field `slot: IrqId[N]`, a generic
function's `make[N: u32]: (v: u16): IrqId[N] = IrqId[N](v)` — is
specialized when the enclosing template is instantiated, so `Table[8]`
holds an `IrqId_8` and `make[8]` constructs one; `[4]IrqId[N]` is an
array of the application. A record field of a refinement type has its
base's representation in the backend.

**The order of the declarations is free** (`83-modules.md` §2). A
specialization is declared by a statement of the program, where the
generic refinement stands, and it is declared where an application names
it first when that statement has not been reached: a record or a sum
that stores `Table[8]` in a field, a payload or an element may stand
above `IrqId`, in the same file, in a module of the file, or in a file
of the package that is read first, and it holds the same `IrqId_8`.
Until 2026-12-05 `oak vet` refused such a program in exactly the orders
in which that declaration stood above the generic refinement, where the
program also wrote `IrqId[8]` with a literal and used the field
(`OAK-T1101`, "a type name with no declaration"), and so accepted or
refused a package by the names of its files; what did not use the field
was accepted, with the layout and the emitted C of the other orders. The
table is `internal/instanceorder`: nine kinds of instance (a generic
refinement, the generic records and sums that reach one, a length, a
type parameter, a sum) held at seven places (a field, a payload, a named
type, an element, a parameter, a result, a global), made by a literal
and declared without a value, in every order of the declarations, of the
declarations of a module and of the two files of a package. Every order
is accepted and emits the lines of the order in which each template
stands above what names it
(`TestAnInstanceIsReadAsItIsInEveryOrderOfItsDeclarations`), the two
ends of each group are built and give the stated value
(`TestAnInstanceGivesItsValueInEveryOrderOfItsDeclarations`), and both
provers decide the theorem each program states
(`TestBothProversDecideAnInstanceInEveryOrderOfItsDeclarations`), but
where the function it calls stores into a global: a theorem whose
evaluation writes package storage is left open in every order
(`125-verification.md` §3).

Not yet: refinements over records and floats, and the discharge of a
construction from a declared theorem rather than the facts in scope. Each
stays a runtime check until then, never a silent one.

### 12.2 Zero initialization

Function values have no zero value. A binding whose storage contains a
function, directly or through owned record fields, nonempty owned arrays,
or sum payloads, requires an explicit initializer (`OAK-T0801`). This rule
also applies after alias resolution and generic specialization. Sum storage
is checked conservatively across all payload alternatives; use an explicit
constructor to choose an empty alternative. An empty owned array or a
borrowed view/span constructs no element values. Declaring a callable field
in a type does not construct storage and is permitted; constructing the
record must supply the field. Function definitions and forward references
are unaffected. Assigning a function later does not excuse a missing
initializer: the checker does not implement definite-assignment analysis.

A binding declared without an initializer (`state: Sha256State`) is
zero-initialized, so it is admitted only when zero satisfies every
refinement its zero value holds, field by field (`OAK-T0602` otherwise:
`the zero value of Rec.p is outside the refinement Pos; initialize it`) —
nothing else produces a refined value. The walk is over the storage the
declaration constructs, at any depth and through record templates and
generic sums at their instantiation: every field of a record, the
elements of a nonempty owned array, and the payload of a sum's **first**
variant, which is the variant zero-initialized storage holds
(`30-adts-patterns.md` §2). With `V: type = A: Pos | B: u32`, `v: V` is
`A` with payload 0 and is refused (`the zero value of V::A is outside the
refinement Pos`), as is `o: Optional[Pos]`, whose zero is `Some(0)`. The
other variants are not constructed, so `B: u32 | A: Pos` and
`None | Some: T` at `Pos` are admitted; an empty owned array, a view and
a span construct no element. A predicate the checker does not decide at
zero refuses the declaration too.

## 13. Formal obligations

The executable type lattice must satisfy the laws in §3.

Record/struct verification is split deliberately:

- semantic record proofs cover member uniqueness, shape satisfaction and composition;
- struct representation proofs cover ordered placement, alignment, padding, non-overlap and final size;
- a representation refinement must prove that a concrete `struct` declaration is lowered according to its selected representation policy.

The initial Lean type-lattice model proves its laws over semantic type denotations. Go property/unit tests must exercise the implementation against the same laws.

An implementation is not called refined until we explicitly relate concrete compiler structures/operations to the formal denotation and representation models.
