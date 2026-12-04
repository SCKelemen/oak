# ADTs and Pattern Matching

This document is normative for Oak algebraic data types and matching. Recursive coverage, redundancy, reachable-state analysis, counterexample generation, and GADT-ready refinement coverage are specified in `35-pattern-analysis.md`.

## 1. Closed nominal sums

A declaration such as:

```oak
Option[T]: type =
  | Some: T
  | None
```

defines one closed nominal sum type `Option[T]` with constructors `Some` and `None`.

A bare constructor has Unit payload. A payload-bearing constructor has exactly the payload type written after `:`.

ADTs are not ordinary untagged unions. The constructor identity/tag is part of the semantic value.

## 1a. Generic instantiation and representation

A generic ADT (`Option[T]`, `Result[T, E]`) is a template; each concrete
instantiation a program uses is a distinct nominal type with its own
runtime representation. The compiler **monomorphizes**: the type checker
records every concrete instantiation and the instantiation each
constructor/match was checked against (it is the single resolution
authority — the backend never resolves variants by name guessing), and the
C backend emits one specialized tagged union per instantiation
(`Option[i32]` → `oak_Option_i32`) by substituting the parameters in the
declared payload types. `Oak.Monomorphization` (Lean) proves substitution
preserves the variant count and every tag in order — so the tag-guarded
dispatch laws of `Oak.ADTSemantics` transfer to every instantiation — and
that payloads are substituted exactly; both models are restated in Oak and decided by `oak prove` (`spec/oak/adts.oak`, `spec/oak/mono.oak`; `125-verification.md` §6.3). The
parameters of a variant stand for the instantiation's arguments in the
order the variant's result names them (§9.4), which is the declaration's
order for a variant that states no result; the Lean model is of such
variants, and `spec/oak/mono.oak` states the order of a result beside
it. Templates themselves are never
emitted. An argument that has no name of its own, an owned array, a view,
a span or a function type, is identified by its spelling, and the
instantiation is emitted like any other: `Opt[[4]u8]` is
`oak_Opt_arr_u8_4` (`20-types.md` §11.2). An anonymous shape as an
argument that a payload stores has no compiled representation, and a
compilation that lowers for the code generator refuses it
(`90-backend.md` §5b).
The C shape of every emitted union — a
fixed-width `u32` tag holding the declaration index, then the payload union,
with its layout asserted at C compile time — is specified in `92-ffi.md`
§2.6, which is what lets a `pub` function hand a union to C directly.

A payload may apply another generic type to the template's own parameters,
at any depth: `Envelope[T]: type = Wrap: Box[Pair[T, u8]] | Empty`. Such an
application is not an instantiation, and the declaration records none.
Each instantiation of the template substitutes its arguments into the
payload expression, by the substitution that instantiates a generic
record's fields (`20-types.md` §11.2) and in the order the variant's
result names the parameters (§9.4): `Envelope[u16]` holds a
`Box[Pair[u16, u8]]`. Every instantiation those payloads name is recorded
with it, whether or not the program constructs or matches the variant,
because a union is laid out with all its payloads. A sum whose payload
names a larger instantiation of itself behind a view
(`Grow[T]: type = More: []Grow[Box[T]] | Done`) has no last instantiation
and is rejected.

The interpreter — the evaluator behind the exhaustive rung of `oak prove`
(`125-verification.md` §3) and behind the REPL — does not monomorphize. It
holds each sum type's declaration and builds a value of an instantiation as
a value of that declaration: `.Some(42)` checked against `Option[i32]`
evaluates to `Option.Some(42)`, as the qualified form does. The checker has
fixed the instantiation of every expression, so the declaration, the
variant and the payload identify the value. The interpreter reads the same
record as the backends: the checker's resolution of a constructor names an
instantiation by its symbol, and the checker's record of that symbol names
the template (`20-types.md` §11.2). The symbol is never read back as text.
`Label[A, B]` and `Label_A[B]` share the spelling `Label_A_B`, and a program
may declare a `Wrap_u8` of its own beside `Wrap[u8]`
(`prove/generic_instances_test.go`). An instantiation that has no symbol,
because nothing names its argument (an anonymous shape,
`Opt[{ a: u8 }]`), has no such resolution: the interpreter takes its
declaration from the checker's record of the constructor itself (§2).

## 2. Construction

Canonical qualified form:

```oak
Option.Some(42)
Option.None
```

Context-inferred shorthand:

```oak
x: Option[i32] = .Some(42)
y: Option[i32] = .None
```

The shorthand is accepted only when the expected ADT is uniquely determined.
The checker determines it: from the expected type, or, where the context
gives none, as the one sum type that has a variant of that name among
those the label can name without a qualifier: the sum types of the package
that writes it, and the prelude's (`83-modules.md` §3.4). A sum type of
another package is not among them, whether that package imports this one,
is imported by it, or keeps the type private: it is named as
`alias.Type.Variant`, or through the type the position expects. So a
variant of the same name in another package neither is the one a label
finds nor makes the label ambiguous. The checker is the
single authority for that choice in every realization (§1a): a sum type
without parameters that a label found is recorded as the constructor's
instantiation, so no backend looks the name up again. The interpreter
behind `oak prove` and the REPL builds the shorthand as a value of the
declaration the checker resolved; for a checked program it does not look the
variant's name up among the sum types, where a second type with a variant of
that name would leave it without an answer. This includes a constructor of
an instantiation that no backend can name (`Opt[{ a: u8 }]`, §1a): the
interpreter holds declarations, not instantiations, and evaluates it
(`prove/variant_types_test.go`). Source that was never checked has no such
record. There the interpreter accepts a variant name that exactly one sum
type has and stops on any other; it never chooses among several.

A constructor of a generic sum type takes its instantiation from the type
its position expects: an annotated binding, a parameter, a result, a field,
an element, an assignment. Where no position expects one, the constructor
is a value of its declaration with no argument given: `x := Option.None`
has the type `Option`, and so has each element of `a := [Option.None,
Option.None]`. **What the language says of that value is not settled.** It
may come to require the annotation for every command, or to let a later use
of the binding give the argument; the checker does neither today, and
`y: Option[u8] = x` is a mismatch. The interpreter builds the value (§1a),
so `oak prove` decides theorems that use it and the REPL evaluates it. A
compiled lane emits one tagged union for each instantiation and has none
for it, so a compilation that lowers for the code generator refuses the
value where its type is accepted without an annotation, and names the
parameter and the annotation that gives it, `x: Option[u8] = .None`
(`OAK-T1005`, `90-backend.md` §5b): at an inferred binding, at the value a
match inspects, and at an expression evaluated for nothing.

Storage declared without an initializer holds a sum type's **first variant**
with a zero payload — tag zero, what the backend's zero-initialized storage
reads and what the interpreter constructs — so a `[1]NameMonitor` or a
`[N]NameState` array starts in the declaration's first state before the
program writes it (`compiler/e2e_protocol_monitor_test.go`). The payload
is the one the type has: for an instantiation, the declared payload under
the instantiation's arguments as the first variant takes them (§9.4), so an `Envelope[u16]` of §1a starts as
`Wrap(Put(Pair { a: 0, b: 0 }))`, in the interpreter as in the backends.
That zero payload must be a value of the payload's type: a first variant
whose payload holds a refinement zero does not satisfy needs an explicit
constructor (`OAK-T0602`, `20-types.md` §12), as does a sum with a function
value in any payload (`OAK-T0801`).

## 3. Payload defaults

A constructor may define a default payload:

```oak
Comparison: type =
  | Less:    i8 = -1
  | Equal:   i8 = 0
  | Greater: i8 = 1
```

The right-hand side after `=` means **payload default only**.

It does not mean:

- runtime discriminant;
- C enum numeric value;
- wire code;
- serializer tag;
- arbitrary metadata.

Those are separate representation/metadata facts.

When an inferred-default form is retained, `:= expr` means exactly “infer this constructor payload type from `expr`.”

```oak
Comparison: type =
  | Less    := -1
  | Equal   := 0
  | Greater := 1
```

This is type-inference sugar, not a new ADT category.

Whether an explicitly supplied payload may override a constructor default is not yet normative. The compiler should not silently invent override semantics.

## 4. Pattern algebra

The core pattern language is deliberately small:

```text
_                  wildcard
x                  binding
literal            literal equality
.Case              constructor without payload
.Case(pattern)     constructor with payload pattern
```

Nested constructor patterns compose recursively. The code generator does
not yet lower one nested shape, a name bound under a nested constructor
pattern (`.Some(.Ok(v))`): a build refuses it with `OAK-C0301`
(`90-backend.md` §5a).

Record destructuring may extend the same algebra later rather than adding a parallel pattern system.

Typed binding annotations are optional where inference is complete and may be used where they constrain or document an otherwise ambiguous match.

## 5. Match expression

```oak
value ?
  | .Some(x) => x
  | .None    => fallback
```

Evaluation semantics:

1. evaluate the scrutinee exactly once;
2. consider arms in source order;
3. choose the first matching arm;
4. evaluate only that arm;
5. the selected arm's value is the value of the whole match expression.

The right side of an arm is an expression and may be a block expression.

## 6. Branch typing

Every reachable arm result must be compatible with a common result type.

The type checker may compute that common type using its semantic join operation. It must not silently introduce runtime boxing or `any` simply to force unrelated branch types to agree.

When no safe representable common type exists, the match is ill-typed unless the programmer explicitly requests an appropriate sum/dynamic representation.

`never` arms participate naturally: a non-returning arm does not force the other arms to widen.

## 7. Exhaustiveness

A match over a closed ADT must be exhaustive over its reachable semantic case space.

Coverage is recursive through constructor payload patterns; seeing a constructor name does not by itself imply the constructor's entire payload space is covered. `35-pattern-analysis.md` defines the complete coverage/usefulness rules and source-level counterexamples.

A missing reachable case is a compile-time error.

For large scalar domains such as `u32` or strings, finite literal arms are not exhaustive without a wildcard/binding remainder.

Redundant and refinement-impossible arms are diagnosed.

## 8. Constructor narrowing

Inside a constructor arm, the scrutinee is known to be that constructor and payload bindings have the constructor's payload type/refinement.

Conceptually:

```oak
x: Option[T]

x ?
  | .Some(v) => ... // v: T
  | .None    => ...
```

The narrowing is a fact about the value the scrutinee held when the match ran, and it lasts while the scrutinee holds that value. Where a match inspects a name, the body of the arm reads the name as that constructor: a match on it there needs no arm for another constructor, and reports one written for it as impossible (`OAK-T0203`). An arm whose body may give the name another value does not narrow it. The body may give it one where it

- assigns the name, anywhere in it: in a loop, in a conditional, in a function it declares;
- stores through the name or takes its address;
- calls a function, where the name is a binding of the package, which the function may assign, or a local that a function declared in the same body captures and assigns (a command that generates no code runs such a function in the environment it was declared in; the compiled lanes refuse the capture, `60-effects-allocation.md` §11).

A match on the name in such a body is a match on the sum type: it needs every arm, and no arm of it is reported as impossible. A field or an element that a match inspects (`b.o ? ...`, `a[0] ? ...`) is not narrowed at all.

A binding that takes its type from a narrowed name takes the narrowing with the value: `p := o` inside the arm, and a binder that binds the narrowed scrutinee whole (`o ? q => ...`). It is held to the same rule in its own scope: where a statement after its declaration in its block, or the body of its arm, may give it another value, it is a binding of the sum type.

A match refused for an arm it leaves out says where the narrowing of its name ended: the assignment, by line and column, or the call (`15-diagnostics.md`, the change list).

**Not settled:** a finer rule. The narrowing could be kept up to the assignment, and taken up again after an assignment of the constructor the name had (`o = .Some(k + 2)`), which needs the order of the statements and what a loop repeats. Until that is settled the rule is the one above: a body that assigns the name after its last match on it, or assigns it the constructor it had, writes every arm of that match (`OAK-T0201` otherwise).

Found after the review. The narrowing was kept whatever the body did to the name. After `o = .None` in the arm `.Some(k)`, a match on `o` with the one arm `.Some(j)` was accepted as exhaustive and trapped when it ran, and an arm `.None` was reported as impossible and was the one taken, on every lane. A copy kept the narrowed type as the type it was declared with, and `p = .None` was an assignment to it like any other.

For GADT-style constructors, matching may additionally introduce constructor-specific propositions/equalities into the arm's proof context. Those facts restrict the reachable semantic case space described by `35-pattern-analysis.md`.

This extends ordinary ADT matching rather than creating separate GADT match syntax.

## 9. Indexed ADTs and constructor results

Oak models GADTs as ordinary closed ADTs whose constructors may state a more
specific result application:

```oak
Expr[T]: type =
  | Int: i64   => Expr[i64]
  | Flag: Bool => Expr[Bool]
  | Id: T      => Expr[T]
```

The clause after `=>` is the constructor result. It must name the enclosing
ADT and supply exactly one index for each declared type parameter. A constructor
without an explicit result implicitly returns the enclosing ADT applied to its
parameters in declaration order.

Constructor checking unifies the declared result indices with the expected ADT
application. A fixed index creates an equality requirement. The first occurrence
of a result parameter binds it; repeated occurrences require the same semantic
type. Failure means that constructor cannot inhabit the expected indexed type.

Matching a reachable constructor introduces the solved equalities into that
arm's proof context. Constructors whose result equations are contradictory are
excluded from the reachable case set, so their arms are semantically `never`
and are not required for exhaustiveness.

The initial solver is intentionally equality-only. Its accepted result indices
are atomic type names or declared type parameters. Nested applications,
arithmetic indices, existential indices, general propositions, and user-directed
proof terms require separate normative extensions; until their structured
representation and solving rules are implemented, declarations using them are
rejected with `OAK-T0301`. They must not be approximated by stringly typed
identifiers or inferred from ad hoc runtime tags.

### 9.1 The variants an instance has

An instance of an indexed sum type has the variants whose results unify
with it, and excludes the others: `Expr[i64]` has `Int` and `Id` and
excludes `Flag`; `Expr[Bool]` has `Flag` and `Id` and excludes `Int`;
`Expr[u8]` has `Id` alone. One judgment of the checker decides it
(`typechecker/gadt.go`, `variantIndexBindings`), and everything that
depends on it asks that judgment:

- a construction of an excluded variant is refused (`OAK-T0302`);
- a match does not need its arm, and an arm written for it is reported as
  impossible (`OAK-T0203`). Its body is checked like any other arm's,
  except in an instance of a generic function, where it is the arm of the
  instance that has the variant (`35-pattern-analysis.md` §7.1);
- every stage behind the checker is handed the instance with the variant
  marked (`90-backend.md` §5c). A stage that reads the mark considers the
  values the type has, and no others: a prover quantifying over a
  parameter, a validator checking a native body on every input. The
  theorem decider and the native validator do not read it yet, so a
  theorem that holds can still be refuted with an excluded tag (the
  `prove` lanes of `regressions/ledger.txt` under D54) and the native
  lane can still refuse a match that omits an excluded arm, which the C
  lane builds.

An excluded variant keeps its place in the declaration, so it keeps its
tag: the tags of an instance are the declaration's (§1a), and `Id` is tag
2 in `Expr[i64]` as in every other instance. It keeps its payload in the
layout too (`90-backend.md` §5c).

Where an index is a type parameter of the code around it (`Expr[T]` inside
`f[T]`), no variant is excluded: each may be the instance's for some `T`.
A generic function is checked again for each instance, and there the
instance is concrete.

### 9.2 Storage declared without a value

Storage declared without an initializer holds a sum type's first variant
with a zero payload (§2). For an instance that excludes its first variant
that would be a value the type does not have, made by no constructor: an
`a: [2]Expr[Bool]` would hold two `Int`s. **What the language says of
such a declaration is not settled.** It may come to hold the first
variant the instance has, or to stay an error. Until then the declaration
is refused for every command, at the binding, and asks for an initializer
(`OAK-T0303`): a local, an array, a record or a sum type whose zero value
holds such an instance, a binding of the package, and the same in the body
of a generic function at an index that excludes the first variant. The
interpreter builds the same zero value as the backends, so the refusal is
not the compiled lanes' alone. Before it the program passed `oak vet`; a
match without the excluded arm, which §7 accepts as exhaustive, found no
arm for the value and ended the built program in a trap, and `oak prove`
decided theorems that gave the match the value of its last arm.

A binding of the package is asked for another thing, because it is static
storage: its initializer is a compile-time constant, and a variant of a
sum type is none for the compiled lanes (`OAK-T0501`,
`60-effects-allocation.md` §10a). So `g: Expr[Bool]` at the top level has
no declaration that `oak vet` and a build accept, without a value or with
one, and both refusals say what is left: declare the binding in a
function, or give the static storage a type whose first variant holds no
such instance (`Slot: type = | Empty | Full: Expr[Bool]`). A command that
generates no code runs a top-level initializer when it loads the program,
and keeps the binding with one. This follows from two things that are not
settled, the zero value above and whether a variant with a constant
payload is a constant initializer; it is no rule of its own.

Storage of an instance that has its first variant (`a: [2]Expr[i64]`) is
declared without a value as any sum type is, and so is any storage with
an initializer. Nothing else makes a value without a constructor: a
record literal names every field and an array literal every element, a
view or a span of one instance is not one of another, `volatile_zero` and
the scalar views of records take no sum type, and an instance of a
generic sum type is no boundary type, so the checker refuses it as the
result of an extern function, in storage an extern writes, as foreign
memory and as an out-parameter (`OAK-F0101`, `OAK-F0104`, `OAK-F0112`).
The one way left is the C caller of an exported function, which is
trusted to pass a value of the parameter's type as it is trusted to pass
a tag the declaration has (`92-ffi.md` §2.3).

### 9.3 A constructor that no position types

A constructor of a generic sum type takes its instantiation from the type
its position expects (§2). A constructor whose result fixes every index
states its instance itself: the checker types `x := Expr.Int(5)` as
`Expr[i64]`, in an inferred binding, as the value a match inspects, as an
element of an inferred array and as an arm of a conditional, and every
lane builds it as the constructor of that instance. A constructor whose
result names a parameter (`Expr.Id(5)`) states none, and §2 applies to it
as to `Option.None`. **Whether a constructor may take its instantiation
from its own result is not settled**: §2 was written for every
constructor of a generic sum type, and this subsection describes what the
checker does, not a rule of the language.

### 9.4 The payload of a variant whose result moves a parameter

The first occurrence of a result parameter binds it. So where a result
names a parameter at another place than the parameter's own, the payload
of the variant is typed under that binding:

```oak
Rel[A, B]: type =
  | Both: B => Rel[A, B]
  | Swap: A => Rel[B, A]
```

For `Rel[u8, i64]` the result of `Swap` gives `B = u8` and `A = i64`, and
its payload `A` is an `i64`. One rule says which argument of an instance
a parameter stands for in the payload of a variant, and it is read off
the declaration:

> A parameter takes the argument at the first place where the variant's
> result names it, and the argument at its own place where the result
> does not name it.

A variant without a result returns the declaration applied to its
parameters in their order (§9), so each of its parameters takes the
argument at its own place: that is the substitution of §1a, and the rule
gives nothing else for a declaration no constructor of which states a
result, and for every result that names each parameter at its own place
(`Id: T => Expr[T]`).

The payload is that type wherever it is written down for an instance:

- in a construction and in an arm, which the checker types by the
  equations of the result;
- in the declaration of the instance that every stage behind the checker
  is handed (`90-backend.md` §5c): a backend lays the instance out with
  it, the layout builtins measure it, and a theorem decider quantifies
  over it;
- in the value that storage declared without one holds, where the first
  variant is such a variant (§2): the interpreter and the backends build
  the zero of that payload, and the checks of that zero value, a
  refinement it does not satisfy (`OAK-T0602`) and a function type
  (`OAK-T0801`), look in it;
- in the declaration `derive` writes its functions from;
- in the layouts an API snapshot records for a type that holds the
  instance;
- in the walks that look for a resource in what a value holds
  (`50-borrowing.md` §9);
- in the judgment of which type arguments must be value types
  (`20-types.md` §3.2 and §9): an argument that becomes the type of a
  payload must be one, and it is the argument at the place the result
  names the parameter. In `One[u32, E]`, with `Swap: A => One[B, A]`,
  that is `E`, which the declaration's order takes for a phantom. The
  argument at the parameter's own place is held to the judgment too,
  since an instance that excludes the variant lays its payload out in
  the declaration's order;
- in the two judgments the borrow checker asks of a type, whether a
  value of it holds a borrow and at which paths (`50-borrowing.md`):
  a type argument is storage where the declaration stores it, and in
  `One[u32, []u8]` the payload of `Swap` is the view. A value of that
  instance may not be returned with a view of a local in it, nor be
  stored where a borrow may not be (`OAK-B0109`);
- in the check that no type contains itself by value (`40-records.md`
  §13a, `OAK-T0902`): an argument is contained where the declaration
  stores it, so `Node: type = struct { next: One[u32, Node] }` holds
  itself and has no size.

That the representation follows the typing is not a rule of this
section. The typed program defines the meaning before a backend chooses
a representation, and a backend preserves value semantics
(`90-backend.md` §1); a representation may be chosen only where it
preserves every observable operation (§10). An instance was laid out,
and its declaration written, with the arguments in the declaration's
order, which makes the payload of `Swap` a `u8`. A compiled lane stored
the checker's `i64` in it, 300 as 44, and read past a payload that was
shorter than the checker had typed it; a theorem over a parameter of the
instance was decided although a constructed value refutes it, and one
that holds was refuted with a payload the type does not have; and
storage declared without a value held a payload of the other type, so a
theorem about it was decided of a value that is not of its type.

A variant an instance excludes (§9.1) has no value of the instance. It
keeps, in the layout, the payload the declaration's order gives it, so
an instance that had one size has it still.

**A payload that names a parameter its result does not bind**
(`Twice: B => Rel[A, A]`) has no type at an instance: the equations bind
`A` and say nothing of `B`. §9 lists existential indices among what is
rejected with `OAK-T0301` until they are specified, and such a parameter
is one. The checker accepts the declaration all the same and types no
construction of the variant (`OAK-T1101`), and a compiled lane, which
has nothing to lay that payload out with, is refused the instance
(`OAK-T0304`, `90-backend.md` §5b); `oak prove` and a session keep the
program. **Whether the declaration is an error is not settled.**

## 10. Representation separation

The semantic ADT does not prescribe one fixed ABI.

A representation pass may choose a conventional tag + payload layout or a smaller equivalent representation if it can preserve the semantic constructor distinction and all observable operations.

Compile-time metadata/default values do not silently become representation discriminants.

## 11. Metadata separation

Legacy documents sometimes overloaded constructor defaults/literals as protocol codes, human labels, or static lookup metadata. Those concepts are separated now.

Conceptually:

```oak
Status: type =
  | NotFound: StatusPayload = defaultPayload
      @wire.code(404)
      @doc.label("Not Found")
```

The precise attribute syntax is defined by the metadata spec; the important semantic rule is that payload, representation, and metadata are distinct axes.

## 12. Runtime typecase

A pattern such as:

```oak
x: any
x ?
  | n: i32 => ...
```

requires an explicit runtime representation for `any`/type identity. It is not part of the core pattern language until that representation is specified. Static type narrowing in generic/proof contexts does not imply runtime RTTI.

## 13. Formal verification targets

Formal obligations include:

- constructor and nested-payload coverage/exhaustiveness;
- redundancy/usefulness over source-ordered arms;
- refinement-restricted reachable case spaces and impossible arms;
- counterexamples are reachable and uncovered;
- match selection is deterministic;
- only the selected branch is evaluated;
- constructor narrowing yields the declared payload type/refinement;
- `never` branches do not widen a match result;
- erased proof/index information does not alter runtime constructor semantics.

`Oak.Exhaustiveness` formalizes the initial finite-constructor laws. `Oak.PatternAnalysis` formalizes reachable-case coverage, redundancy/usefulness, counterexamples, constructor refinement, and refinement-excluded arms independently of parser syntax. Implementation refinement remains a separate obligation.

## 14. Equality

`==` and `!=` on values of a concrete sum type compare structurally: the
variant tags first, then, when they agree, the payloads by the payload
type's own equality. The comparison is admitted when every payload has an
equality — machine integers, `Bool`, `f32`/`f64` (IEEE: NaN differs from
itself), `string` (by its bytes, `70-strings.md`), nested named sum types
and records (`40-records.md` §16), fixed
arrays of integers or `Bool` — and refused otherwise (`OAK-T0601`): a view
or span payload, a storage float (`f16`, `bf16`, `f8e4m3`, `f8e5m2`), an
anonymous record shape, or a generic instantiation. A `()` payload has one
value and takes no part. The tags decide before a payload is read, so a
payload of one variant is never compared with a payload of another. A
float payload compares as a float does alone: a value that carries a NaN
differs from every value, its own copy included.

### 14.1 The operands of `==` and `!=`

The two operators are defined on these operand types, both operands of one
type:

| Operand type | Equality |
| --- | --- |
| a machine integer: a fixed-width type, an alias or platform-sized name of one, a refined integer at its base | by value; one signedness, widths promote (`20-types.md` §11.1) |
| `Bool` | by value |
| `f32`, `f64` | IEEE: a NaN differs from every value, itself included, and `+0.0 == -0.0` (`20-types.md` §11.3) |
| `string` | by its bytes: the lengths, then the bytes (`70-strings.md`) |
| a concrete sum type | the tags, then the payloads (above) |
| a declared record | field by field (`40-records.md` §16) |
| a fixed array `[N]T` of integers or `Bool` | element by element |
| a `c.*` value | as C compares that scalar or pointer (`92-ffi.md` §2.1 withholds arithmetic and ordering, not equality) |

Every other operand type but the two below is refused at the operator
(`OAK-T0601`), so no backend is asked to compare it. Among them are a view
or span (a borrow has no equality of its own; compare the elements), a
fixed array of anything but integers or `Bool` (floats, storage floats,
records, sum types, arrays), an anonymous record shape, an instantiation of
a generic sum type or record, a `()` operand (it has one value, so there is
nothing to compare), a vector (`93-simd.md` has the lane comparisons), and
a foreign function pointer (`92-ffi.md` §2.10.1). A storage float has no
comparison at all (`20-types.md` §11.3.1). A `c.*` value is an operand type
only: it is not among the payload and field types. A declared record or sum
type may bind `==` to a function of its own (`10-syntax.md` §14), and the
operator is then that call.

Two declared records with the same fields, at least one of them a shape,
are one operand type to the checker (`20-types.md` §5.1), and the
interpreter compares them field by field. The C backend compares through
the equality function of one declared type, so a compilation that lowers
for the code generator refuses the pair (`OAK-T1103`, `90-backend.md` §5b)
until §5.1 is decided.

**Not settled: function values and register handles.** Two operand types
are accepted without a rule. They were accepted before the operands were
checked, and programs that compare them build and run. What follows
describes the implementation; it is not a rule of the language, and whether
either comparison stays is an open decision.

- A function value compares by identity. A named function equals itself
  and differs from every other function, one with the same body included,
  in the C backend at every optimization level, in the native backend and
  under the exhaustive evaluation of `oak prove`
  (`function_value_equality_cli_test.go` pins this). Identity is not one
  thing everywhere. Two functions with one body are two addresses only
  while no C compiler or linker folds them. A function literal evaluated
  twice, and two accessors of one field (`.age`), are one code pointer in
  the compiled lanes and two values in the interpreter, so those
  comparisons differ between the lanes today. A capturing closure is
  admitted only where it flows into calls (`10-syntax.md` §3c), so it
  never reaches a comparison (`OAK-T0401`); an equality for one would have
  to say what its environment contributes.
- A register handle (`96-aarch64-mmio.md`) compares as its address does in
  the C and native backends. The interpreter has no handles.

A function value inside a record or a sum type has no equality
(`OAK-T0601`).

The C backend emits one equality function per compared type, at file scope
and ahead of every function that calls it. The function is `oak_eq_T` over
the C name `T` of the type: `oak_eq_oak_Point` for a sum type or record,
`oak_eq_oak_arr_u8_4` for a fixed array, whether the array is compared
directly or held in an aggregate. `oak_eq_string` compares lengths, then
bytes. The interpreter compares the same way, and the native backend leaves
a body that compares a sum type, a record, a string or a fixed array to the
C backend, so the realizations agree by construction.
`compiler/differential_equality_test.go` holds the three to one reference
on every admitted type.

