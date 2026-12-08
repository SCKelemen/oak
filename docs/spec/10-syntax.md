# Oak Surface Syntax

This document defines the canonical surface conventions. Compatibility
spellings in older documents are not normative. Accepted input aliases are
identified separately from preferred authoring forms below. These conventions
do not promise that `oak fmt` rewrites aliases into canonical declarations.

## 1. Punctuation has one job

Oak prefers a tight syntactic surface in which punctuation carries a stable meaning.

| Syntax | Meaning |
| --- | --- |
| `x: T` | type annotation |
| `x = e` | initialization with explicit type context or reassignment |
| `x := e` | local declaration with inferred type |
| `(A, B) -> C` | function type |
| `pattern => expr` | match arm |
| `Type.Case` | qualified ADT constructor |
| `.Case` | context-inferred ADT constructor |
| `T[E]` | generic/type application |
| `[]T` | read-only view |
| `[*]T` | writable span |
| `[N]T` | fixed-size owned array |

Write match arms with `=>`. The parser also accepts `->` in a match arm
for compatibility with older source. Function types use `->`.

`Type::Case` is legacy syntax and not canonical.

A `:` never begins a statement. The REPL's directives (`:help`,
`:typeof(x)`; `83-modules.md` §10) are input to the REPL, not Oak source.
Only the REPL's parser reads one, and only at the top level of an input,
never inside a block. In a source file a `:` where a statement would begin
is a syntax error at the colon (`OAK-P1003`, `15-diagnostics.md` §2), worded
like any other token that cannot begin a statement.

A statement stands in a body. The top level of a source file holds imports
and declarations, and a statement there is a syntax error (`OAK-P1007`,
`83-modules.md` §2). A REPL input is not a source file and may be a
statement (`83-modules.md` §10).

## 2. Declarations

Explicitly typed declaration:

```oak
count: u32 = 0
```

Inferred local declaration:

```oak
count := u32(0)
```

Reassignment:

```oak
count = count + 1
```

An explicitly typed declaration may omit its initializer when its type admits
zero initialization. It denotes an initialized zero value, not storage waiting
for a later assignment: numeric scalars start at zero, `Bool` at `false`, and
owned arrays and records initialize their stored elements and fields recursively
(`95-extraction.md` §3). For example:

```oak
State: type = struct { count: u32, ready: Bool, bytes: [4]u8 }
zeroed: (): State {
  state: State
  state
}
counter: Atomic[u64]
```

This is not a universal `NULL` default or definite-assignment analysis:

- Function values have no zero value. Callable storage, including owned
  record fields, nonempty owned arrays, and sum payload alternatives,
  requires an explicit initializer (`OAK-T0801`; `20-types.md` §12).
- A refined scalar must admit zero wherever the declaration constructs
  one: as the binding itself, in a record field, in an element of a
  nonempty fixed array, and in the payload of a sum's first variant, which
  is the variant its zero value holds. Otherwise the checker requires an
  initializer (`OAK-T0602`; `20-types.md` §12).
- A `Buffer[T]` binding and records holding buffers must use their permitted
  construction forms (`92-ffi.md` §2.8); sealed resource handles must use
  their designated constructor and transitions (`112-protocols.md`).
- `Atomic[T]` cells and aggregates holding cells are zero-initialized storage
  declarations only, not values initialized by copying; set a cell afterward
  with an atomic store (`65-machine-memory.md` §1).

Assigning later does not waive these construction rules. Use an explicit
initializer, or an explicit `Option[T]`/state ADT constructor, when zero is not
the intended or permitted state.

## 2a. String literals

A string literal is delimited by double quotes and holds UTF-8 text
(`70-strings.md`). The scanner decodes the following escape sequences, once,
so every later phase — the evaluator, `text_literal`, the C backend's byte
array (`90-backend.md` §8b) — sees the bytes the program means:

| Escape | Byte |
| --- | --- |
| `\n` `\t` `\r` | line feed, horizontal tab, carriage return |
| `\0` | NUL |
| `\\` `\"` | backslash, double quote |
| `\xHH` | one byte, exactly two hexadecimal digits |

Any other character after a backslash is an invalid escape and the literal
is a parse error; there is no silent fallback. `\xHH` may produce a byte
that is not valid UTF-8 on its own; the literal as a whole must still be
valid UTF-8 where a `string` is required. The compiler checks the decoded
bytes after joining adjacent literal operands of `+`. A direct byte projection
such as `str_bytes("\xff")` accepts arbitrary bytes. There is no raw-string form in v1: a literal that must contain a
backslash spells it `\\`.

Motivation recorded in `docs/notes/ml-feedback-2026-09.md` (finding F1): a
code emitter cannot write a newline into its output without it.

**Joining literals.** Two string literals joined by `+` are one literal:
the parser folds `"float " + "acc"` into `"float acc"` before anything
else sees it, so a long literal may be split across lines and a spelling
assembled from pieces — an emitter's `"(" + name_literal + ")"` — costs
nothing at run time and needs no bound variable. A chain folds pairwise,
left to right; `oak fmt` prints the folded literal. Only literals fold:
a `string` value has no `+`, since joining two runtime strings needs
storage, and the strict subset says where every byte lives — the
`strings` builder over a caller-owned span is that form (`stdlib/README.md`,
"Text for emitters").

## 2b. Discard statements

`_ = expr` evaluates `expr` and drops its non-unit result on purpose
(`85-discipline.md` §6). `_` is not a variable and binds nothing;
`_: T = expr` and `_ := expr` are not declarations and are rejected as
they are today. The form is a statement, never an expression.

## 2d. Propagation: `try`

In a block whose value is the enclosing function's `Result` or `Option`,
`x: T = try e` binds the `Ok` (`Some`) payload of `e` and, when `e` is
`Err` (`None`), makes that the block's value; `_ = try e` does the same and
drops the payload on purpose; `try e` alone as the block's value
propagates and re-wraps. It is sugar for the match the standard library
wrote by hand — `stdlib/encoding.oak`'s eight
`size ? | .Err(reason) => .Err(reason) | .Ok(needed) => …` became
`needed: u32 = try …` — and lowers to exactly that match before checking
(`compiler/try.go`): the rest of the block nests into the `Ok` arm, the
`Err` arm re-raises the error unchanged under a binder no program spells.
So it costs what a match costs, and the checker, the borrow checker, the
interpreter, and both backends see one form. Borrowing follows the same
form: the operand's value is held until the `Ok` arm ends, which is the
end of the block, so a payload that carries a view or span keeps its
owner borrowed for the rest of the block, as the binding `x` would if it
were declared from the call directly (`50-borrowing.md` §8c, increment 7).

```oak
hex_encode: (dst: [*]u8, src: []u8, upper: Bool): Result[u32, EncodingError] {
  needed: u32 = try hex_encoded_size(len(src))
  needed > len(dst) ? .Err(.DestinationTooSmall) | { ... .Ok(needed) }
}
```

Which pair of variants is meant is read from the function's declared
return type, `Result[…]` or `Option[…]`: from the name of the declaration
that stands at its head. The name is the declaration's own, in the package
that declares it, so a text means in every package what it means as one
file: the library's `Result`, a `Result` of the file, of a package that is
not the root, of a module nested in a file (`83-modules.md` §3.5), and one
that the function's package imports, by name (`{ Result } := import(…)`),
by opening the package or through its alias (`held.Result[u32, u32]`). What
the name is, and what the operand is, the type checker decides, where it
resolves both and before it reads the arms of the match
(`typechecker/propagation.go`), by asking what the arms need:

- the function's result is a sum type with the variant the `try` leaves
  the function with, carrying a payload for `Err` and none for `None`
  (and, for `try e` as a block's value, the variant `Ok` or `Some` with a
  payload);
- the operand is a sum type with the two variants of the pair and no
  third that a value of its type can be, `Ok` or `Some` carrying a
  payload and the other carrying one or none as the pair has it;
- what the operand's `Err` carries flows to what the `Err` of the
  function's result carries (and the payloads of `Ok` or `Some` likewise,
  for `try e` as a block's value).

A `try` that does not meet this is refused once, at the `try`, with
`OAK-M0402`, in terms of the program's types: an `Option` operand in a
`Result` function is `try: the operand's type Option[u32] has no variant
Ok and no variant Err: its variants are Some and None`, and an operand
whose error type differs from the function's is `try: the operand's Err
carries Fault, and the Err of the function's result Result[u32, Other]
carries Other`. The arms of the match are the lowering's and not the
program's, so the warnings for an arm that is ruled out (`OAK-T0202`,
`OAK-T0203`, `35-pattern-analysis.md` §10) are not issued for them: a
`try` whose operand cannot be the `Err` where it stands has no arm that
the program could remove.

A name that no declaration of a type has is no type, and nothing is
judged of it. It is reported where it is written (`unknown type
Option`), and the `try` says of it what every other use of the name
says, `ADT type Option not found` (`OAK-T1002`): a file of a package
that is checked without the file that declares its `Result` is told of
the name, and not that a type which is not there "is not a sum type".

Found after the review (requests note, D69). The arms were read as the
program's own, and each of these was refused in words about a match the
program does not hold: `variant None not found in ADT Option` for a
program's `Option` with the variants `Present` and `Absent`, `match is
not exhaustive` for a `Result` with a third variant, `variant pattern
used on non-ADT type` for a record under the name, `variant Err payload:
expected u8, got u32` for the two error types.

Found after that (requests note, D86). The lowering runs after the module
pass, which gives every member of a package that is not the root an
internal name (`83-modules.md` §7), and it compared the text of the
identifier with `Result` and `Option`. That text is the name in the root
and nowhere else, so one text had two verdicts by the package it stands
in. A `try` over the package's own `Result` returned 42 as one file and
was `OAK-M0401`, "try here does not return from the function", in a
package that is not the root, in a nested module, and in a root that
imports the type; where the root refuses a `try` with `OAK-M0402` the
other packages refused it with `OAK-M0401`, in another phase; and given
alone to a command (`oak vet m/`, `oak prove m/`) a package was told what
the root is told, and through the root that imports it the other. The
second face is the reverse: an identifier of a package that is spelled
like a declaration of the root and that the package binds nothing under
(or binds a type parameter under) takes a spelling of its own, so that it
does not name the root's declaration (`83-modules.md` §3.4), and the
lowering read that spelling as no `Result`. A package that writes
`Result[u32, u32]` and declares none was told `the function's result is
written Result[u32, u32], and a try propagates only from a function whose
result is written Result[…]` beside a root that declares a `Result`, and
that nothing declares the name (`OAK-T1002`) beside one that does not:
what a package was told depended on the package that imports it. The
lowering reads the name from the declaration the pass resolved the
identifier to (`compiler/try.go`, `declaredName`), and the reading of a
protocol's fallible transition, which takes the same name, asks the same
function (`112-protocols.md` §5a).

The form is legal only where the block's value is
the function's result: the body, and a block that is the tail expression
of such a block (the arms of a tail `?`; a bare nested `{ … }` is a
statement whose value is `()`, not a tail expression). Anywhere else the re-raise would
not leave the function — a `while` body, a non-tail block, an operand
(`f(try g(x))`) — and it is a diagnostic at the `try` (`OAK-M0401`), as
are a bare `try e` statement (bind it or discard it on purpose) and a
`try` as a block's last statement (nothing follows to use the value), and
a `try` in a block with `defer` (nesting the rest of the block into the
`Ok` arm would run the deferred statements on the `Ok` path alone). The
diagnostic carries the try's position and is reported once. The
annotation is optional — `x := try e` binds the payload's type — and when
written, `T` must be the payload's type: the synthesized binding carries
it, and the checker reports `try binds a: u64, but the payload is u32` at
the name. A function literal with a declared `Result` or `Option` return
type is a function of its own: a `try` in its body propagates from the
literal (`compiler/e2e_feature_pass_test.go`). So is a function declared
inside a body, generic or not (§3): a `try` in the tail block of its body
propagates from it. The lowering used to visit the functions of the
package and the literals, and a `try` in a function declared in a body
was refused as one that does not return from the function (`OAK-M0401`),
where the same function at package level builds. The return type is read
by the name at its head — `Result[…]` or `Option[…]` — and not through a
nominal alias: a type declared under another name as one of the two does
not propagate. The
generated binders are `oak_try_err_N` and `oak_try_ok_N`, numbered per
declaration; a program that spells the same name is not captured, since
the arm reads only the binder it declares. There is no `try` for a function
returning anything else, and no non-local exit: the constitution's rule
that a result is the only way out stands (`85-discipline.md` §3a). A `try`
in a function whose result is written otherwise is `OAK-M0401`, and the
diagnostic says what the result is written as (`the function's result is
written Maybe`), or that the function declares none.

**Not settled** (road map, question 65): whether a program may declare a
type named `Result` or `Option` of its own. The implementation accepts
the declaration in the root of a program that does not import the
library's, and a `try` in a function whose result is written with the
name is judged as above, by what the type is: a program's `Result[A,
E]: type = | Ok: A | Err: E` propagates, whatever the order of its
variants and the order or the number of its parameters, and so does an
operand of another sum type that has the two variants. One with other
variants, a third variant, an `Err` that carries nothing, a record or an
alias under the name is `OAK-M0402`. The question covers what this
section now holds equal in every package: if a program may not declare
the name, the refusal belongs at the declaration, in every package alike,
and the pair is the library's alone; and it covers whether a type of
another package under the name, written through that package's alias,
selects the pair as the implementation has it. One difference by the
package is left, and it is the declaration's and not the `try`'s: beside
an import of the library the root's own `Result` is refused (`OAK-T1003`,
`declaration "Result" conflicts with a standard library export`), and a
package that is not the root is not held to that today, since the check
reads the root's names: its own `Result` hides the library's there, which
`83-modules.md` §9 says no declaration does, and a `try` over it
propagates (requests note, D86).

**Lean** (`Oak.Propagation`): the lowered match is bind on `Except` and
on `Option` (`tryResult_eq_bind`, `tryOption_eq_bind`); the re-raise
passes the error unchanged (`tryResult_err`); propagate-then-rewrap is the
identity (`tryResult_id`); and two propagations associate
(`tryResult_assoc`) — the monad law that lets the lowering nest the rest
of the block one `try` at a time (`docs/notes/algebraic-semantics-2026-09.md`
§5). The eight rewritten `encoding` functions are the differential
witness: their vectors and the cross-implementation differential tests
are unchanged (`compiler/e2e_stdlib_encoding_test.go`,
`compiler/e2e_stdlib_encoding_diff_test.go`), and
`compiler/e2e_try_test.go` runs a `try` body against its hand-written
match over forty inputs in both realizations.

## 2c. List literals take their shape from context

A bare list literal `[e1, e2, ...]` has no type of its own. It takes the
array or view shape its context expects — a declaration's type, a
parameter's type at a call, a function's return type, a record field's
type, or the element type of an enclosing literal — and its elements are
checked against that shape's element type, so `[1, 2, 3]` is a `[3]u32`
where a `[3]u32` is expected, a `[]u32` view where a view is expected, and
`[[1, 2], [3, 4]]` fills a `[2][2]u32`. The literal is then exactly the
typed form `[N]T{ ... }` or `[]T{ ... }` the author could have written, in
every position those are legal:

```oak
Point: type = struct { x: f32, y: f32 }

sum3: (xs: [3]u32): u32 = xs[0] + xs[1] + xs[2]
dims: (shape: []u32): u32 = len(shape)
corners: (): [2]Point = [Point { x: 0.0, y: 0.0 }, Point { x: 1.0, y: 2.0 }]

example: (): u32 {
  xs: [3]u32 = [1, 2, 3]
  total: u32 = sum3([4, 5, 6])          // an owned [3]u32 argument
  rank: u32 = dims([28, 28])            // a view over two u32
  sum3(xs) + total + rank
}
```

Rules:

- An owned-array context `[N]T` requires exactly `N` elements; a different
  count is an error naming both counts. A view context `[]T` (or a span
  `[*]T`) takes the literal's own length.
- Every element is checked with the context's element type as its expected
  type, so integer literals take that width and a float literal in an
  integer context is an error, as anywhere else.
- A literal with no array or view context (`xs = [1, 2]` with `xs`
  undeclared, a literal passed where a scalar is expected) is rejected; the
  compiler does not guess a shape.
- **Not settled:** a literal with no context that is a value all the same:
  the initializer of an unannotated declaration (`xs := [1, 2]`) and the
  operand of `len` or of an index (`len([a, b])`, `[a, b][i]`). The rule
  above would reject it, and the implementation never has. The checker
  types the literal as a read-only view of its own storage, `[]T` with `T`
  the common type of the elements, and keeps that type apart from every
  declared type: the binding is indexed, measured, copied and sliced, and
  it is not passed or returned where a `[]T` or a `[N]T` is expected
  (`OAK-T1101`), nor stored in a field of either type, though a slice of
  it is a `[]T`. The borrow checker has the binding borrow the literal's
  storage, so a literal that no one name owns (the value of a conditional,
  an element of another bare literal) is refused (`OAK-B0109`). `oak prove`
  and the REPL evaluate such a binding as the array of its elements, which
  nothing can write, and the C lane lowers it as the
  view context below does, with the storage in the enclosing block, or
  static at the top level (`90-backend.md` §6a). Whether the literal is
  rejected as the rule says, stays a view, or becomes an owned `[N]T` is
  undecided.
- A literal in a view or span context denotes call-local storage: the C
  backend lowers it to a view over a C99 array compound literal, whose
  lifetime is the enclosing block (`90-backend.md` §12a), long enough for
  the call or initializer it appears in and no longer. Such a view cannot be
  returned or stored beyond that block — the borrow rules of
  `50-borrowing.md` apply to it as to any view of a local. The storage is
  one: every copy of a span over the literal, an argument, a field of a
  record, a second binding, selects the same elements, and a store through
  one is read through the others. The interpreter, which `oak prove` and
  the REPL run, evaluates the literal to storage of its own and the view
  or span to a window on it, so it gives what the built program gives.
  Each evaluation of the literal is new storage, as each pass of a loop
  initializes the backend's array again.

The variadic form of §3 is the other spelling of the same thing:
`dims(28, 28)` and `dims([28, 28])` reach a `dims: (shape: ...u32)` or
`dims: (shape: []u32)` callee as the same two-element view.

## 2e. Early return

`return e` leaves the function with the value `e` from anywhere in its
body; `return` alone leaves a unit function. Functions stay
tail-expression valued: a `return` is a spelling of the shapes the
language already has, and the parser lowers it before any analysis
(`parser/return.go`), as it reorders `defer` (§4b). What it lowers to:

```oak
find: (v: [*]u32, want: u32): u32 {
  len(v) == u32(0) ? { return u32(0) }     // a guard clause
  i: u32 = u32(0)
  while i < len(v) {
    v[i] == want ? { return i }            // from inside a loop
    i = i + u32(1)
  }
  len(v)
}
```

- A return in a conditional's arm, outside any loop, nests the rest of
  the block into the arm that did not return, and the conditional becomes
  the block's value: `c ? { return e } | {}; rest; tail` is
  `c ? { e } | { rest; tail }` (the `try` lowering's move, §2d). A guard
  clause therefore costs one branch, no flag. Statements after a return in
  its own block are unreachable and dropped. The rest of the block keeps
  what its names mean under the arm it now stands in: a binder of that arm
  spelled like a name the rest reads or declares takes a spelling of the
  lowering's first, and a function declared in the rest is read like any
  other statement, its own name, its parameters and the names its body
  reads (`90-backend.md` §17). After `o ? .None => { return 0 } | .Some(k)
  => { }`, a declared `use: (): u32 = k` reads the package's `k`.
- The rest of the block goes to the arms that go on, whichever they are:
  `c ? { } | { return e }; rest` is `c ? { rest } | { e }`. An arm every
  path of which returns takes nothing. Where more than one arm goes on,
  as in `c ? { g ? { return e } }; rest`, each needs the rest: the last
  takes the statements and every other one a copy, still without a flag.
  A copy holds the conditionals after it, which copy in turn, so the
  copies of one body are held to the size of the body (§15). Past that, a
  conditional of a function without a value, or of one whose declared
  result is a scalar (an integer or a float type, or `Bool`), is joined:
  a return in it sets the flag and the cell as a return in an unsafe block
  does, nothing is put into its arms, and after it the lowering places
  `return__done ? { return return__value }`, which takes the rest once.
  A function with any other result has its copies as before, without a
  bound. Joined, it would need the cell, and its result may have no zero
  value to declare the cell with (§2), or may be a view or a span, which
  is not assigned to a binding that exists (`OAK-B0101`,
  `50-borrowing.md` §4): whether such a function is to be joined, and
  refused where the cell cannot stand, is not settled.
- Expression operands evaluate in source order. If an operand returns, the
  function exits with its value. Earlier operand effects are visible and
  later operands are skipped. This applies to calls, aggregate elements and
  fields, indexed expressions, and assignment targets and values. A store
  takes effect only after its destination and value finish evaluating.
  A short-circuited operand can contain a return without taking it.
- A `while` condition is evaluated on each visit. A return from the condition
  exits the function before that iteration's body runs.
- A return inside a `while` sets two function-scoped locals the lowering
  declares first — the value cell `return__value: T` (T the declared
  return type; a scalar starts at zero) and the flag `return__done: Bool`
  — runs the deferred statements of every block the exit leaves, and
  `break`s the innermost loop; after the loop the lowering places
  `return__done ? { return return__value }`, which the enclosing context
  lowers in turn: a break again inside an outer loop, a nesting at the
  function level. The native lane proves the result as it proves a written
  flag (`94-assembler.md` §9 "Loops that break"), and its constant-branch
  fold removes the flag tests on the paths that decide them.
- A block's deferred statements stay at its end, so a return runs them
  after its value, as §4b says; a `break` the lowering places is preceded
  by the deferred statements of the blocks it leaves, as a written `break`
  is.
- A return in a bare block (§4c), outside any loop, is lowered as one in
  a conditional's arm is: what follows the block is nested into the paths
  of the block that do not return, and the block becomes the value of the
  block around it. `{ c ? { return e } }; rest; tail` is
  `c ? { e } | { rest; tail }`, and `{ return e }` as the last statement of
  a body is `e`. The block's own last expression is still no value (§2d):
  where nothing follows the block, a path that leaves it without a return
  ends the function without a value, and a function that yields one is
  refused there (`OAK-T1101`, at the block). A name the block declares
  that the rest declares or reads as well takes a spelling of the
  lowering's first, as the binder of an arm does.
- An unsafe block (§10) is not nested into: what follows it is not unsafe
  code. A return in one, outside any loop, sets the cell and the flag as a
  return inside a `while` does, without a `break`; what follows the return's
  conditional inside the block is nested into the path that does not return,
  and after the block the lowering places `return__done ? { return
  return__value }`, or `return return__value` where every path of the block
  returns, which the block around it lowers in turn.

In the scalar trace model, `Oak.ReturnValues.lowerOperands_correct` proves
that lowering preserves the operand values, exit value and effects visible
to the enclosing operation. `lowerWhile_correct` proves agreement for
every finite unrolling, including an exit from the loop condition.

The rules: `return` is legal only inside a function body (a function
literal owns its returns); a value in a unit function, or none in a valued
one, is a diagnostic at the `return`; a value returned from inside a loop
or an unsafe block of a function literal without a return annotation needs
the annotation (the cell needs a type; a guard clause does not). A `return`
that breaks one of these rules is `OAK-P1011`. Type errors surface
through the ordinary checker on the lowered form.
The lowering chooses fresh names for its temporaries. They contain `__`,
which no source may write, in a file given alone or in a package
(`83-modules.md` §7, `OAK-M0108`), so no binding of the program meets one.

The spellings the lowering gives are for bindings whose scopes are apart
in the source, and they change no rule. A local, and a parameter of a
function declared in the body, may not repeat a name in scope
(`OAK-T1003`, `83-modules.md` §3.4), in a function that holds a `return`
as in one that holds none: a local under the name of the binder of the arm
it stands in, of a local of a block around it, of a parameter or of a
declaration of the package is refused where it is declared, and the
diagnostic names it as the program wrote it. The lowering took such a
declaration for one more binding of the name and spelled it apart from
the one it repeats, so that with an early return anywhere above it every
command accepted it, and every lane built the program.

## 3. Functions

A function is an ordinary declaration: a name bound to a function interface
and a definition, exactly like every other `name: Type = value` form.

```oak
addi32: (a, b: i32): i32 = a + b
addu8: (a, b: u8) -> u8 = a + b
```

Both return spellings are accepted: `:` and `->`. Parameter names may be
grouped, sharing one type (`a, b: i32`); the last group may be variadic
(`rest: ...T`, one name). The definition is `= expression`, `= { block }`,
or a brace block:

```oak
mix: (a: u8, b, c: i32) -> i32 {
  b + c
}

add(l: u32, r: u32): u32 = {
  l + r
}
```

The second shape is the **colon-less form**: the name is followed directly
by its parameter list. It is recognized when the parentheses carry a
parameter annotation (`name: type` at top level of the list) or when an
empty list is followed by a return annotation; otherwise `name(...)` is a
call. After `=`, a `{` opens a block body — a whole-body record literal
must use its named form (`= Point { ... }`), which is preferred at
boundaries anyway (§8).

The `fn` keyword form remains an accepted input alias with the same body
semantics. Named functions, including generics, are canonically authored
identifier-first; generic parameters follow the name (§9). Explicit receiver
methods still use the `fn (receiver: Type) name(...)` form (§13;
`83-modules.md` §6.5). For example,
this accepted alias defines the same function as `add: (a: i32, b: i32): i32
= a + b`:

```oak
fn add(a: i32, b: i32): i32 = a + b
```

Function types (interfaces without a definition) use `->` and appear anywhere
a type does — a variable of function type holds a function value:

```oak
handler: (i32, i32) -> i32 = addi32
```

A function type may carry an effect row, `(i32) -> i32 effects { }`
(`60-effects-allocation.md` §2a): a value of the type performs at most the
listed effects, which the effect analysis checks where a value enters the
type and relies on where a call goes through it.

A function may be declared inside a body, in the same forms:

```oak
main: (): i32 {
  add5: (i: u32): u32 = i + u32(5)
  i32_bits_u32(add5(u32(37)))
}
```

Its name is in scope from the declaration to the end of the block that
holds it, and in its own body, and it hides a function of the package with
the same name for as long. It is called, and named as a value, like any
function, and every lane runs it (`90-backend.md` §9). For the compiled
lanes it is a code pointer, as a function literal is (§3c): one that reads
a binding of the function around it, a parameter, a local or the binder of
a pattern, is refused where code is generated (`OAK-T0401`,
`60-effects-allocation.md` §11), and a session and `oak prove` run it in
the environment it was declared in. Whether a declared function may
capture is not settled. On every lane it may read what needs no
environment: its own name, a function of the package, a function or an
extern binding declared before it in the same body, a package-level
binding. A generic function declared inside a body is a template like one
of the package, and its instances are functions of the program, or of the
body where the function reads its body (`20-types.md` §11.2); an extern
binding declared inside a body is the foreign function for the rest of its
block (`92-ffi.md` §2.3). A generic function does not hold a declaration
yet (`OAK-T1007`, `20-types.md` §11.2). Whether the grammar keeps the form,
beside a function literal bound to a local, is not settled.

This section is about functions. The parser reads a declaration of a type
and of a method wherever it reads a statement, and whether a body may
hold either is **not settled**: the checker takes them, a session and
`oak prove` run them, and the compiled lanes refuse a type of a body that
the program names (`OAK-C0303`) and a method of a body that a call names
(`OAK-C0304`), since the C backend has no place for either
(`90-backend.md` §5b).

A name in the body of a function declared inside a body means what it
meant where the function is declared: a declaration of the body that
stands before the function, and else the package's. What the body declares
after the function is not in scope in it, whenever the function is called:

```oak
pick: (x: u32, y: u32): u32 = x

run: (): u32 {
  use: (a: u32, b: u32): u32 = pick(a, b)   // the package's pick
  pick: (x: u32, y: u32): u32 = y
  use(u32(1), u32(2))                       // 1
}
```

Without the package's `pick`, `use` names nothing (`OAK-T1001`). The rule
is one rule for a function, a generic function, an extern binding and a
binding, and for the function that names them, generic or not: a generic
function is read when an instance of it is made, and the instance names
what the function named where it stands (`20-types.md` §11.2). The
interpreter bound a later declaration in the scope the earlier function
was declared in, which that function reads when it runs, so a session and
`oak prove` ran `use` above with the body's `pick` where the checker and
every build had read the package's.

A function declared inside a body is its own function, generic or not. The
rule of scope above is the whole of what its name means: inside its block
the name is that function, and outside it the declaration changes nothing.
Two bodies, or the two arms of a conditional, may each declare a function
of one name, and a body may declare one under the name of a function of
the package; each call is a call of the declaration its scope gives it,
and an instance of a generic function is an instance of that declaration
(`20-types.md` §11.2). A declaration under the name of a compiler builtin
is the one its name calls in its scope, as it is for a function of the
package, and one under the name of a primitive type or of a refinement,
each constructed by a call of its name, is refused (`OAK-T1003`,
`83-modules.md` §3.4).

This hiding and the sentence "Oak has no shadowing" (`83-modules.md` §3.4
and §7, `15-diagnostics.md` at `OAK-T1003`) disagree: a local or a
parameter under the name of a function in scope is `OAK-T1003`, and a
function declared in a body under that name hides it. Which of the two
holds for a function declared in a body is **not settled**; every lane
runs the hiding programs, so they keep running.

A binding whose type is a function type with no parameter is written with
parentheses, `z: (() -> u32) = f`: `z: () -> u32 = f` is the declaration of
a function `z`, as a name, a parameter list and a result always are. Its
body `f` is a function and no `u32`, so it is refused (`OAK-T1101`), and
the diagnostic says how the binding is written.

### Variadic trailing parameters

The last parameter may be variadic, Go-style (signature shown):

```oak
total: (base: i32, rest: ...i32) -> i32
```

Inside the body, `rest` is `[]i32` — a read-only view. A call supplies at
least the fixed arity; the trailing arguments (possibly none) are
materialized into a **caller-owned stack array** whose view lives exactly as
long as the call: the cost is explicit at the call site and nothing is
heap-allocated (`Oak.Variadic` proves bundling neither drops nor duplicates
arguments and the view length equals the trailing count). Because the
array belongs to the calling frame, a tail call to a variadic function stays
a call and is never lowered to a loop step, which would reuse that frame
(`85-discipline.md` §2). Spreading an
existing sequence (`f(xs...)`) is not yet specified. Only the final
parameter may carry the marker; `..` is not a token.

## 3a. Conditionals are matches

Oak has **no `if`/`else` keywords**. The one branching form is the match
expression `?`, and a Boolean condition is just a match over `Bool`. Sugar
makes the two-arm case read naturally — all of these are the same match:

```oak
condition ? branch1 | branch2

condition ?
          | branch1
          | branch2

condition ?
          | true  => branch1
          | false => branch2
```

Branches are expressions or brace blocks; block branches may contain
statements, so conditional mutation is ordinary:

```oak
v[i] < best ? {
  best = v[i]
  bestIndex = i
}
```

Conditionals are **expressions**: with both branches present, the match
produces a value, block branches yielding their trailing expression.

```oak
sign: (n: i32): i32 = n < 0 ? { 0 - 1 } | { 1 }

s: i32 = ready ? {
  bonus: i32 = 3
  bonus + 1
} | 0
```

Omitting the second branch supplies an implicit empty (unit) branch, so a
one-armed condition is legal in statement position (a one-armed
*expression* branch requires the block form: `cond ? { x }`); in value
position both branches are required, which the type checker enforces
(unit never equals the value type). Positional branches are recognized by
the absence of `=>`/`->` in the first arm; pattern arms behave exactly as
in §7.

**Lowering** is the compiler's job, not the syntax's: statement-position
conditions emit plain C `if`/`else`; value positions with expression
branches emit a single-evaluation ternary; value positions with
statement-bearing block branches hoist to a declaration plus branch
assignment — in every case the C a careful author would have written by
hand, with the condition evaluated exactly once.

`&&` and `||` are short-circuit connectives over `Bool` (the right operand
evaluates only when the left leaves the result open); `!` is negation.
They bind looser than comparison: `a == b || c < d` reads as
`(a == b) || (c < d)`.

**Design guidance — Boolean blindness.** `Bool` is the type of *answers to
comparisons at a use site*, not a modeling tool. A domain state deserves an
ADT whose constructors name the states (and carry their evidence), matched
with `?` — `Line: type = | Idle | Pending: Cause | Masked` beats three
Booleans that can drift into impossible combinations, and a match on it
cannot forget which case it is in. Reach for the Bool sugar when the
condition is genuinely a comparison (`i < n`, `x == limit`); reach for an
ADT when the condition *is the domain*.

### 3a.1 The evidence rule

The single-arm statement form (`v > best ? { best = v }`) is the FLOOR:
a Bool consumed at the moment it is produced, with nothing bound. It is
honest sugar over the two-arm Bool match, and fine for a raw guard — but
a Bool that crosses any distance is boolean blindness. The
doctrine-conformant spellings, in ascending order:

```oak
Ordering: type = Less | Equal | Greater

cmp[T]: (a: T, b: T): Ordering {
  a < b ? .Less | (a == b ? .Equal | .Greater)
}

// evidence-carrying: the match binds WHY, exhaustively
cmp(v, best) ?
  | .Greater => { best = v }
  | .Less => { }
  | .Equal => { }

// domain function: the conditional mutation disappears entirely
best = max(best, v)
```

`cmp` and `max` are written once, generically (`20-types.md` §11.2), and
the Bool sugar bottoms out the tower — some primitive comparison must
exist, and everything above it is constructed evidence. The standard library
supplies both: `Ordering` is a core type and `cmp.compare`, `cmp.max`, and
their relatives are the `cmp` package (`84-cmp.md`), so a program that imports
the library uses those instead of declaring its own.

## 3b. Bitwise and shift operators

The register-bitfield vocabulary: `&` (and), `|` (or), `^` (xor), `<<`,
`>>`, and prefix `^` (complement — Go's spelling; there is no `~`).
Integer literals admit `0xFF` and `0b1010` sugar beside the canonical
radix form (`16rFF`, `2r1010`).

```oak
hcr: u64 = hcrVM | hcrFMO | (u64(1) << 27)
cleared: u64 = hcr & ^hcrFMO
field: u64 = (hcr >> 3) & 0x3
```

Rules:

- **Unsigned-only, same-width.** Both operands are the same unsigned
  fixed-width type; literals infer through the operator (the left
  operand types the right, so `hcr & 0x19` and `v << 3` need no
  annotations). No signed bitwise, no C promotion rules: bitwise on a
  signed value is a modeling smell — convert explicitly
  (`u32_bits_i32`).
- **Precedence is Go's**: `<< >> &` bind at the multiplicative level,
  `| ^` at the additive level. `x & mask == 0` parses as
  `(x & mask) == 0`, not C's famous trap.
- **Shifts are never UB.** A constant count is statically checked
  against the operand width (`x << 32` on `u32` is a compile error); a
  variable count that reaches the width traps at runtime (`oak_shl_u32`
  and friends — the bounds-check doctrine; constant counts fold the
  check away under optimization).
- **The arm rule.** Inside a bare-expression `?`-match arm body, `|` is
  the arm separator; parenthesize to use bitwise or there
  (`cond ? (a | b) | c` — first arm `(a | b)`, second arm `c`). Every
  bracketed construct restores `|` as an operator for its extent —
  parentheses, call arguments, index brackets, array and record
  literals, and brace blocks, however deeply the arm nests them
  (`cond ? f(a | b) | c` calls `f` with `a | b`; a block arm's
  statements read `|` as the operator); everywhere else, bare `|` is
  bitwise or. A Bool conditional has two arms, so a third
  bare `|` after them is a **parse error** (`OAK-P1012`) that names the fix
  (`cond ? a | b | c` used to parse as `(cond ? a | b) | c`, an or over
  the whole conditional — the F16 misreading; it no longer parses).

## 3c. Function literals

A function literal is a function value written in expression position. Its
typed shape carries the same annotations a declaration does, and it is
checked exactly like one: each parameter has its declared type and the body
must produce the declared result.

```oak
inc := fn(x: u32): u32 = x + 1
add: (u32, u32) -> u32 = fn(a: u32, b: u32): u32 { a + b }
total: u32 = 3
total = apply(fn(x: u32): u32 = x * 2, total)
say := fn(): () = {}
```

Rules:

- The typed shape is recognized by `name :` right after the opening
  parenthesis, or by `()` followed by a return annotation. The return
  annotation uses `:` or `->`, the body is `{ block }` or `= expression`
  (`= {` opens a block, as for declarations). A literal takes no variadic
  parameter.
- The untyped shape `fn(a, b) { ... }` remains for the REPL and legacy
  tests; its parameters default to `i32`. Annotate to get anything else.
- A literal is a code pointer, never an environment: capturing an enclosing
  local is rejected (`OAK-T0401`, `60-effects-allocation.md` §11) unless
  the capture has justified storage. One shape does today: a literal
  passed (directly, or bound to a local used once) to a top-level,
  non-generic function whose function parameter only flows into calls —
  its own, or those of functions it forwards the parameter to — capturing
  scalar, string, view, span, or plain-data record and sum-type parameters
  (generic instantiations included) or annotated locals it does not rebind, is specialized away — the callee
  chain is cloned for the call site and the captured values travel as
  arguments (`60-effects-allocation.md`
  §11, `compiler/closures.go`). A typed literal lowers
  to a plain top-level C function (`90-backend.md` §9); the expression is
  that function's address — no closure object, no allocation, no indirect
  dispatch beyond the pointer the program itself asked for.
- A literal in a generic function is specialized with it, and its
  parameters, its result and its body may name the type parameters
  (`20-types.md` §11.2). It may not capture a binding that is declared
  with a type parameter (`OAK-T1007`).

Motivation recorded in `docs/notes/roadmap-authority-resources.md` (asks,
tier 2): resource fixtures needed literals whose parameters are handles.

## 3d. Evaluation order

Within one expression, evaluation is left to right: the operands of an
operator, the arguments of a call (after its receiver, for a method call),
the elements of an array literal, the fields of a record literal in the
order written, the operands of an index (`a[i]`: `a`, then `i`) and the
bounds of a slice. An operand is evaluated completely — every call and
every effect inside it — before the operand to its right begins. The
only exceptions are the conditional constructs: `&&` and `||` evaluate
their right operand only when the left one has not decided the result,
and a conditional evaluates only the arm it selects, after its condition.

An indexed assignment evaluates the receiver, then the final index, then
the value to store. It checks the final index against the selected
receiver when it performs the store. In `rows[pick()].words[j()] = rhs()`,
Oak calls `pick` once and checks the row before calling `j`. If the row
exists, Oak evaluates `j()` and `rhs()` in that order before checking the
word index. A field assignment such as `rows[pick()].tag = rhs()` also
selects and checks its receiver before evaluating the value.

This is the order the interpreter follows, the order the Lean extraction's
`let` chains spell, and the order Zig fixes for the programs the
differential tests compare against. It is a rule about observable
behavior. An implementation may move an operand if it preserves the
effects that occur, the values observed by other operands, and which
trap is reached first.

C leaves every one of these orders unspecified, and compilers differ (gcc
on x86-64 evaluates a call's arguments right to left), so the C backend
realizes the rule itself: it evaluates such operands into temporaries at
statement position, in source order, and the statement reads the
temporaries (`90-backend.md` "Evaluation order"). A program whose result
depends on the order therefore has one meaning on every target, and
`compiler/e2e_evaluation_order_test.go` holds the interpreter and the
compiled C to it.

## 3e. Bounded quantifiers

```oak
Color: type = Red | Green | Blue

all_wrap: (): Bool = forall (x: u16) { x + u16(1) - u16(1) == x }
has_pair: (n: u8): Bool = exists (a: u8, b: u8) { a < b && u16(a) + u16(b) == u16(n) }
some_blue: (): Bool = exists (c: Color) { c == .Blue }
```

`forall (binders) { body }` and `exists (binders) { body }` are `Bool`
expressions. The binders use the parameter grammar (§3) and are in scope
in the body only. Names in one binder list must be distinct. A binder may
reuse an outer name, which becomes visible again after the body. Every
binder's type annotation resolves in the enclosing scope. The body is
a `Bool` block. `forall` is the conjunction
of the body over every assignment of the binders, `exists` the
disjunction. Every binder type must be finite and small enough to
enumerate: `Bool`, `u8`, `i8`, `u16`, `i16`, or a sum type whose variants
carry no data (at most 65536 values per binder). A constructor declared
with an explicit `()` argument contributes one value with that argument
set to unit; a refined integer is
stated by its base with the refinement in the body, and anything else is
a type error naming the binder.

The words are contextual: `forall` or `exists` followed by `(`, a name,
and `:` opens a quantifier, and the words are ordinary identifiers
everywhere else (the library has a local named `exists`). At statement
level the quantifier form takes precedence over the colon-less
definition form, so no function is named `forall` or `exists` that way.

Evaluation is the enumeration: the binders in declaration order, values
ascending (`false` before `true`, variants in declaration order), the
last binder fastest, stopping at the first assignment that decides the
result — a false body under `forall`, a true one under `exists`. The
body's effects happen for the assignments visited, in that order, so a
body that traps for an assignment past the deciding one does not trap.
The theorem decider may summarize a quantifier symbolically when it can
establish that the body and its calls preserve state and evaluate without
trapping. Otherwise it uses ordered execution when available. A claim
that exceeds the supported execution or proof budget stays open.
The C backend realizes the enumeration as a loop per binder around the
body; the native lanes leave a body with a quantifier to C. A quantifier
compiles as the loop it is — over `u16` that is 65536 evaluations of the
body — so it belongs in a theorem, a test, or a check, not in a hot path.

## 4. Blocks and layout

Statement/expression blocks may be delimited by indentation or explicit braces. Both normalize to the same structural token stream and AST.

```oak
while ready
  work()
  advance()
```

is equivalent to:

```oak
while ready {
  work()
  advance()
}
```

`break` leaves the innermost enclosing `while` (`85-discipline.md` §3a):
legal only in a loop body, it runs the block's pending deferred statements
(§4b) and continues after the loop. A scan that has found its answer
breaks rather than carrying a done flag into the condition:

```oak
while i < count {
  hit ? { found = i; break } | {}
  i = i + u32(1)
}
```

A function leaves early with `return` (§2e), a value-position match's arm
(§3a), or `try` (§2d).

There is no file-wide syntax mode. Explicit braces dominate indentation inside the explicit block.

Data-construction braces remain explicit:

```oak
Point { x: 1, y: 2 }
```

Layout indentation never changes a record literal into a statement block or vice versa.

### 4a. Line breaks end calls, indexes, and subtractions

A call or an index never continues across a line break: a line that begins
with `(` or `[` begins a new statement (F18). `f(x)` followed by a line
`(a + b) == c ? ...` is two statements, not `f(x)(a + b)`. The same holds
for `-`: a line that begins with a minus negates what follows, it does not
subtract from the line above — `x := 1` followed by a line `-x == 0 - 3 ? ...`
is a negation, not `1 - x`. (`!` has no infix reading and always starts a
statement.) Inside parentheses and brackets nothing changes (they are
continuation contexts), and an operator at the end of a line still
continues the expression: `50 -` followed by a line `8` is one subtraction.
This is Go's rule without the semicolon insertion; `;` remains available to
put two statements on one line. `Oak.StatementBoundary`
(`spec/lean/Oak/StatementBoundary.lean`) models the rule — the decision reads
only the next token's kind and the two lines; a token on the same line never
begins a statement; a boundary kind on a later line always does; other kinds
never do — and checks the three examples above by evaluation.

## 4b. Deferred statements

`defer` schedules a statement to run when the enclosing block ends:

```oak
process: (path: string): u32 {
  h: Handle = open(path)
  defer close(h)
  read(h)
  count(h)
}
```

The rules, all static:

1. `defer` is a keyword and takes one statement — a call, an assignment,
   or a discard (`defer _ = f()`; the discard rule of `85-discipline.md`
   §6 applies to a deferred call as anywhere).
2. The deferred statement runs when the **enclosing block** ends — a brace
   or layout block, a `?` arm, a `while` body, the function body — after
   the block's value has been computed and before the block yields it. In
   a loop body it runs at the end of every iteration. Several `defer`s in
   one block run in reverse order of appearance.
3. `break` runs the pending deferred statements of every block it leaves,
   innermost first, before leaving.
4. The deferred statement is **evaluated when it runs**, not when it is
   written: `defer close(h)` closes whatever `h` names at the block's end.
   Nothing is captured and nothing is allocated.
5. `defer` outside a block is an error.

`defer` is a reordering the compiler performs on the syntax tree before
any analysis: the block above is checked, borrow-checked, executed, and
lowered exactly as if it were written with `close(h)` after the tail
expression has been bound to a temporary. Every later phase therefore
sees the deferred call where it runs, which is why `defer close(h)`
discharges a terminal-state obligation (`50-borrowing.md` §9) and a use of
`h` after the block is a use after consumption. The canonical formatter
keeps `defer` where the programmer wrote it.

## 4c. Bare block statements

A `{ ... }` on its own in statement position is a **block statement**: a
scope of its own, whose bindings end with it, so sibling blocks may reuse a
name and a resource borrowed inside is released at the closing brace
(`50-borrowing.md` §9: suspension and dependency are lexical). Assignments
inside reach the declaring scope.

```oak
x: u32 = 1
{
  y: u32 = 41
  x = x + y
}
{
  y: u32 = 100
  _ = y
}
```

Every brace block is a scope in the same way: function bodies, `while`
bodies, the arms of a `?`, and a `defer` (§4b) runs at the end of the block
that holds it, so a bare block bounds deferred cleanup too. In statement position the brace is a block unless
it reads as record syntax — `{ x: 1, y: 2 }` (a field list reaching `,` or
`}` before any `=`), or `{ r | ... }` (an extensible record type) — which
the REPL evaluates as an expression. The C backend emits the block as a C
compound statement, so the scopes agree.

A block statement has no value: its last expression is evaluated and
dropped, and a body that ends at one ends without a value (§2d). A
`return` in it leaves the function all the same (§2e).

A record literal that stands as a statement is an expression statement
like any other: it is evaluated and its value is dropped
(`85-discipline.md` §6). What it does is evaluate its fields, each
completely and in the order written (§3d), on every lane. The literal
names no type, and its value, an anonymous record, is one the compiled
lanes do not lay out (`90-backend.md` §5b); a value that is dropped needs
no layout, so they evaluate the fields and lay nothing out.

**Not settled:** braces that hold one declaration without a value,
`{ q: u32 }`. By the rule above they are record syntax, a name and a colon
and then the closing brace before any `=`, and the field's value is the
name of a type. The checker reads such a field as the type, which is how a
session shows a shape, and no compiled lane has a value for it, so a
compilation that generates code refuses the field (`OAK-T1001`,
`90-backend.md` §5b). As a block the braces would declare `q`. Which of
the two the form is, and what the name of a type means where a value
stands, is not decided.

## 5. Separators

Commas delimit elements inside data/parameter/type argument lists:

```oak
f(a, b, c)
Point { x: 1, y: 2 }
Result[T, E]
```

A trailing comma may be allowed for multiline delimited data/lists when the corresponding grammar production explicitly permits it. The parser uses one delimited-sequence cursor contract regardless of the element kind.

Semicolons may separate statements in explicit single-line blocks, but normal Oak formatting uses line structure and does not require semicolons after ordinary statements.

## 6. ADTs

Canonical inline declarations put the first variant immediately after `=`.
The parser also accepts a leading pipe. A colon introduces a variant's
payload type.

```oak
Case: type = Upper | Lower | Title | Modifier | Other
Shape: type = Circle: i32 | Square: i32 | Empty
```

In multiline layout the leading pipe is canonical, exposing the closed set
of alternatives down the margin:

```oak
Option[T]: type =
  | Some: T
  | None
```

The declaration `Some: T` gives the constructor its argument type.
A value expression such as `.Some(x)` supplies that argument.

An indexed constructor writes its explicit result after `=>`:

```oak
Expr[T]: type =
  | Int: i64  => Expr[i64]
  | Flag: Bool => Expr[Bool]
  | Id: T     => Expr[T]
```

The result must be the enclosing ADT applied to exactly its declared type
indices. Omitting the result is equivalent to returning the enclosing ADT with
its parameters unchanged. This `=>` is declaration punctuation; match arms
use the same token in expression context.

Constructors:

```oak
x: Option[i32] = Option.Some(42)
y: Option[i32] = .None
```

## 7. Pattern matching

```oak
value ?
  | .Some(x) => x
  | .None    => fallback
```

Explicit braces:

```oak
value ? {
  | .Some(x) => x
  | .None    => fallback
}
```

The leading `|` is canonical in multiline form because it visually exposes the closed set of alternatives. Inline formatters may omit redundant whitespace but not change semantics.

## 8. Records and structs

Oak deliberately separates **semantic record shape** from **runtime struct representation**.

A record type describes named product semantics without promising a byte layout:

```oak
XY: type = {
  x: f32
  y: f32
}
```

Such a type may participate in compile-time reasoning, constraints, schemas, proofs, and tooling even when no concrete runtime representation is required.

A struct type selects concrete ordered storage representation as part of the declaration:

```oak
Point: type = struct {
  x: f32
  y: f32
}
```

`struct` is therefore a representation-bearing type form, not a synonym for `{ ... }`.

The default `struct` policy is the natural ordered representation specified in `40-records.md`: declaration order is layout-significant, fields receive aligned non-overlapping storage, and final size is tail-padded to record alignment. Future packed/extern/explicit-offset policies must be selected explicitly rather than changing plain record semantics.

Named value construction remains:

```oak
p := Point { x: 1.0, y: 2.0 }
```

The value-construction braces do not themselves select a representation; the value's type does.

Anonymous record values/types may be supported where context makes the type unambiguous, but named construction is preferred at boundaries because it preserves nominal intent.

## 9. Generics and constraints

Generic parameters follow the function name in the canonical declaration.
Unconstrained calls may infer the type arguments or supply them explicitly
(`20-types.md` §11.2):

```oak
identity[T]: (value: T): T = value
inferred: u32 = identity(u32(7))
explicit: u32 = identity[u32](7)
```

The accepted compatibility form is `fn [T] identity(value: T): T = value`: its
binders precede the name. Generics do not require `fn`.

Constraints use `:`; `&` means “satisfies both requirements.” Requirements
name declared semantic record shapes or interfaces. For example:

```oak
XY: type = { x: f32, y: f32 }
Tagged: type = { tag: u32 }

length2[T: XY]: (value: T): f32 = value.x * value.x + value.y * value.y
tag_of[T: XY & Tagged]: (value: T): u32 = value.tag

Point: type = struct { x: f32, y: f32, tag: u32 }
p: Point = Point { x: 3.0, y: 4.0, tag: 7 }
squared: f32 = length2(p)
tag: u32 = tag_of(p)
```

Here `T` must expose the required semantic fields. It need not share the
runtime layout of `XY`, and there is no runtime interface object or vtable.
The body is checked against the named requirements at declaration, and the
inferred calls above check the concrete argument's fields (`20-types.md`
§11.2). For the shape-constrained functions shown, use inferred calls:
explicit type-argument calls currently reject in the checker. This is a named
shape/interface requirement mechanism, not a general predicate-constraint
language; record composition remains a separate definition-time operation.

## 10. Unsafe

Unsafe code is visibly scoped. In the implemented language, `unsafe { ... }`
guards explicit low-level operations such as foreign buffer borrows
(`c.borrow`, `c.borrow_mut`, `c.borrow_string`; see `92-ffi.md` §2.7). Raw
pointer types (`*T`) and pointer dereference (`p.*`) are **direction** and are
not yet parsed:

```text
// Direction (unimplemented pointer dereference sketch):
unsafe {
  p.* = value
}
```

or an explicitly unsafe function/operation where the syntax is later finalized. `unsafe` does not disable normal typing; it marks a boundary where additional assumptions are admitted.

## 11. Canonical formatting

`oak fmt` is responsible for choosing canonical whitespace while preserving semantics. It should support at least:

```text
--style=layout
--style=explicit
```

Both styles format the same AST. The formatter should not preserve obsolete punctuation aliases merely because the parser temporarily accepts them for migration.


## 12. Pipeline and field-accessor expressions

Oak admits the left-associative pipeline operator `|>`. `value |> f` is equivalent to `f(value)`; `value |> f(a, b)` is equivalent to `f(a, b, value)`. It binds more loosely than Boolean, comparison, and arithmetic operators and more tightly than a match expression, and introduces no allocation.

A leading-dot lowercase identifier is a structurally polymorphic field accessor: `.name(record)` is equivalent to `record.name`, and `record |> .name` selects `record.name`. Leading-dot uppercase identifiers remain inferred ADT constructors (`.Ok`, `.Some(value)`). The accessor requires exactly one argument and works for every record or struct whose type guarantees that field; it captures no environment and causes no record boxing.

An accessor is also a first-class function when a concrete unary function type supplies its layout: `getter: (Person) -> string = .name` and `map(.name, people)` specialize `.name` to the selected struct at that use site. Generic-call inference first learns the record type from the other arguments, then learns the accessor result from that record's field. A bare inferred binding such as `getter := .name` is rejected because it supplies no concrete layout (`OAK-T1005`). Native lowering uses a typed static field-projection function and an ordinary function pointer; it introduces no closure environment, dispatch table, allocation, or boxing.

**Not settled:** an accessor that no position types and that is no such binding: one evaluated for nothing (`.name` on a line of its own, `_ = .name`, a field of a record that stands as a statement), one a match inspects, and a binding inferred from an array of accessors. The interpreter has a value for the accessor, so a session and `oak prove` run these. The compiled lanes have no function to lower it to and refuse it (`OAK-T1005`, `90-backend.md` §5b). Whether the rule of the binding holds for them on every command is not decided.

## 13. Uniform call syntax

`recv.f(args)` is a call of `f` with `recv` as its first argument whenever
`recv` is a value (not a package alias) and its type has no method or field
named `f`. It is syntax, not dispatch: the callee is fixed at compile time,
named by `f`, and the form lowers to the plain call `f(recv, args...)` in
every backend and in the interpreter — no vtable, no thunk, no allocation.

```oak
Vec: type = struct { x: f32, y: f32 }
scale: (v: Vec, k: f32): Vec = Vec { x: v.x * k, y: v.y * k }
norm1: (v: Vec): f32 = v.x + v.y

n: f32 = v.scale(2.0).norm1()      // norm1(scale(v, 2.0))
h: u32 = view(&xs).first()         // first[u32](view(&xs)): generics infer as usual
```

Resolution of `recv.f(args)`, in order:

1. If `recv` is an ADT and a method `fn (r: T) f` is declared, the call is
   that method (`83-modules.md` §6.5).
2. If `recv`'s type has a field `f`, the form is an error: fields are read,
   never called through this syntax, so `p.callback(1)` cannot silently
   change meaning when a function named `callback` appears.
3. Otherwise `f` is a function visible at the call site — the enclosing
   package's own, a selective or open import, the prelude — or, when
   `recv`'s type is declared by an imported package, an **exported**
   function `f` of that package, as if written `alias.f(recv, args)`.
   Unexported functions of other packages are not reachable: the `pub`
   boundary is the same as for a qualified call. An instance of a generic
   type (`Box[u8]`, `Maybe[u8]`) is declared by the package that declares
   the generic type, and `f` may be a generic function
   (`get[T]: (b: Box[T]): T`).
4. Nothing found is an error naming `f` and the receiver's type
   (`OAK-T1001`): the label names the function the call is a call of, and
   the plain call `f(recv, args...)` the form stands for is refused for a
   name with no binding. Where the receiver is written as the name of a
   compiler-known library that a declaration of the program has taken
   (`arm64.rev32(x)` under a record type `arm64`), the diagnostic says so
   (`92-ffi.md` §2).

The rewritten call is then checked exactly as `f(recv, args...)`: arity,
argument types, generic inference, borrow and effect rules, and the
discipline profile all apply to the plain call, and their diagnostics name
it. Chaining is left-associative because `.` binds tightest (§1):
`x.matmul(w).relu()` is `relu(matmul(x, w))`.

The receiver is the **first** argument. The pipeline operator of §12 puts
its value **last** (`v |> f(a)` is `f(a, v)`); both conventions are stated
so that `x.f(a)` and `x |> f(a)` are never confused — the former matches
method calls, the latter a data-last pipeline.

Only the dotted form is a method call or a uniform call. A callee written
with brackets is one of two things, by what stands before the bracket. A
generic function is that function at the type arguments in the brackets,
`max[u32](2, 40)` (§9). Any other value is indexed, and the call is a call
of the element: `fs[i](x)` calls the function at `i` in `fs`, whatever the
index is, a literal, a name or an expression, and the index is evaluated
before the arguments (§3d). A name in the brackets is an index as well.

One shape is **not settled**: a name in brackets after a value of a sum
type that declares a method of that name, `h[merge](g)`. Every command
read a name in brackets in callee position as a method before the tree
told a dot from a bracket, and for this shape the reading worked. A sum
type has no elements, so it is no index. A command that generates no code,
a session or `oak prove`, still calls the method. The compiled lanes never
lowered that reading, and a build of a program `oak vet` accepted stopped
in the C compiler; they refuse the shape as the index it is written as
(`OAK-T1104`, `90-backend.md` §5b). A name in brackets that is no method
of the type is an index for every command, and is refused where the value
cannot be indexed.

Three declarations with a receiver are **not settled** either. This
section resolves a method call for a value of a declared sum type, and
says nothing of a method declared for another type, `fn (v: []u8)
total()`, which no call can name; of a method that declares a type
parameter; or of a method declared inside a body, which the checker binds
in the body's scope, where it hides the method the package declares for
the receiver as a function declared in a body hides a function (§3). The
checker takes all three, and a session and `oak prove` call the body's
method. The compiled lanes have no function for them and refuse them
where they are declared (`OAK-C0304`, `90-backend.md` §5b and §13): the
first and the second always, the third when a call names it.
## 14. Operator definitions

An `operator(SYM)` marker before a function declaration binds the symbol
`SYM` for a left operand of the function's first parameter type:

```oak
Vec: type = struct { x: f32, y: f32 }
operator(+) add: (a: Vec, b: Vec): Vec = Vec { x: a.x + b.x, y: a.y + b.y }
operator(*) scale: (v: Vec, k: f32): Vec = Vec { x: v.x * k, y: v.y * k }
operator(==) same: (a: Vec, b: Vec): Bool = a.x == b.x && a.y == b.y

c: Vec = a + b * 2.0          // add(a, scale(b, 2.0))
```

The function keeps its name: it is called, exported, and found by that
name, and `a + b` is exactly `add(a, b)` — a statically bound call with
the same arity, argument, borrow, effect, and discipline checking as the
spelled-out call, whose diagnostics name `add`. Nothing is dispatched and
nothing is hidden: every `+` on a `Vec` names one function a reader can
find in the package that declares `Vec` (`00-constitution.md`, no hidden
work).

The function may be named like a compiler builtin, where a declaration
of the package may take such a name (`83-modules.md` §3.4): `operator(+)
fma: (a: Vec, b: Vec): Vec`. `a + b` is then the call of that function
and never of the builtin, in every lane, as `fma(a, b)` written there by
the program is. The call the elaboration writes carries what the checker
resolved the operator to, a function of the package or the function's
own call, like a call the checker typed (`90-backend.md` §5b), so no
stage behind the checker reads it by its spelling. The name of a
primitive type is not such a name: a function `u32` is refused
(`OAK-T1003`), bound to an operator or not.

Rules:

- **Symbols.** `+ - * / % == != < <= > >=` may be bound. `&& || ! & | ^ <<
  >>` keep their fixed Bool and bitwise meaning (§3b) and are not
  bindable; there are no unary bindings, no new symbols, no user-defined
  precedence, and no compound assignment. A bound symbol keeps its grammar
  precedence, so `a + b * 2.0` groups as it always did.
- **Left operand type.** The first parameter must be a declared record or
  ADT type. Primitives, strings, arrays, views, and spans keep their
  built-in operators and cannot be rebound. The second parameter may be
  any type: `Vec * f32` is `scale`.
- **Home package.** The declaration must live in the package that declares
  the left operand's type (`83-modules.md` §6.5, the same rule as for
  methods): a call's meaning never depends on which unrelated package is
  compiled. A binding on an imported type is an error.
- **One binding per type and symbol.** A second `operator(+)` for the same
  left type is an error naming the first.
- **Comparisons return Bool.** `== != < <= > >=` bindings must have a
  `Bool` result. Nothing requires them to be consistent with one another;
  `derive.equal` (`40-records.md`) remains the structural equality.
- **Resolution.** In `a SYM b`, if the checked type of `a` is a declared
  type with a binding for `SYM`, the expression is the bound call: `b` is
  checked with the second parameter's type as its expected type (so a
  literal takes it), and the result is the function's return type. A
  declared type without a binding for `SYM` keeps today's error. Operands
  evaluate left to right, as call arguments do.
- **Generics.** v1 bindings are monomorphic: the left operand type is a
  concrete declared type, not a generic instance or type parameter.

Lowering: the checker records the callee of each bound infix expression,
and an elaboration pass after type checking rewrites it into the ordinary
invocation, so the borrow checker, discipline, lowering, both backends,
and the interpreter never see an operator (`compiler/operators.go`). The
bound function is the package's, whatever a body binds under its name:
`a + b` under a function `add` declared in the body, or under a binder
`add` of an arm, a quantifier or a literal, is the package's `add(a, b)`,
since the operator names the function and the function's spelling is not
written where the operator stands. A binder of a body that is spelled like
a bound function and has that operator in its scope is given a spelling
of the compiler's before the program is checked (`90-backend.md` §17), so
neither the checker nor the rewrite finds it. The
declared operator properties of `docs/notes/ml-feedback-2026-09.md` item
7.3 (`associative`, `commutative`, `neutral`) are a later refinement over
these bindings and are not part of this section.

### 14a. Operator laws

A binary function — an operator definition, or a plain function of two
parameters of one type — may declare, on the author's authority, the
algebraic properties its operation has:

```oak
operator(+) add: (a: Vec, b: Vec): Vec laws { associative, commutative } = ...
plus: (a: f32, b: f32): f32 laws { associative, commutative, identity(0.0) } = a + b
```

The second form is the claim on a reducing function over a builtin type,
which no operator definition can carry (operators are declared over records
and ADTs): the ml pilot's `add with associative, commutative, neutral(0.0)`
(RFC 0004) is this line, with `identity` the spelling of the neutral element.

`laws { ... }` follows the effect clauses and names any of `associative`
(`(a + b) + c = a + (b + c)`), `commutative` (`a + b = b + a`),
`identity(e)` (`e + a = a` and `a + e = a`, where `e` is an expression of
the operand type — a nullary function call such as `hist_zero()` or a
named constant), and `idempotent` (`a + a = a`). Every law needs two
parameters of one type; all but `commutative` need the result to be that
type too, and `identity` needs its element to be of that type — an
`identity` without an element, or an element on any other law, is a
diagnostic. `associative` with `identity(e)` is the declaration of a
monoid; adding `commutative` makes it commutative, and `idempotent` a
join-semilattice (`docs/notes/algebraic-semantics-2026-09.md` §3). An
established law is a **permission, not an optimization hint**: it is the
only ground a backend or a library has to regroup or reorder applications
of the operator (`55-parallelism.md` section 4). Without a declared law,
the grouping a program names is the grouping computed — floating-point `+`
declares nothing, so `reduce.tree` over floats yields the same bits on every
target.

A generic function declares no law (`OAK-T1008`, `20-types.md` §11.2): a
specialization is an ordinary function and would not carry it. The law is
declared on a function written at the type.

**The consumer.** A block declares the order once with `order tree { }`,
`order left { }`, or `order bounded { }` for the `reduce.reduce` calls
inside it (`55-parallelism.md` §4). Inside `order bounded` a
`reduce.reduce(xs, zero, f)` whose `f` has an established `associative`
law is lowered to `reduce.chain(xs, zero, f)` — the left fold from the
first element, `zero` only for the empty view, no stack of partials — by
`Oak.Reduce.tree_eq_chainFold`: under associativity the binary-counter
tree and the chain are one value on every input. `bounded` is refused when
`f` declares no law; a declared but unproved or refuted law keeps the
exact tree with a diagnostic, or fails closed under the strict and
verified profiles, and there is no unchecked order. The lowering is a
rewrite of the call site in the type checker, so the C backend, the
interpreter, and the extraction all compute the chain, and the semantic
model lists every resolved site (`LawLowerings`: the combine, the call
lowered from and to). An explicit `reduce.tree` or `reduce.left` is the
grouping it names wherever it stands, law or no law, and so is a kernel's
reduction (`56-kernels.md` §7): the grouping named is the grouping
computed, and the law is consumed only where a block asks.

Laws are declared by the author, but a transformation consumes only one
the compiler has established for the exact operator semantics: a
declaration is a claim, not a proof. `oak vet` lists declared laws with
their elements. `oak prove` (`125-verification.md` §3) states each law as a
theorem named `law_<function>_<law>` — `law_merge_associative`,
`law_merge_identity_left`, `law_merge_identity_right`,
`law_merge_idempotent` — over the operand type, for operators and plain
functions alike, wherever `==` on the operand type is the equality the law
means: a fixed-width integer or `Bool`, or a declared record of those. It
runs the discharge ladder on each: an operand small enough for `--cases`
is decided exhaustively, a larger one at the bit level, a false law is
refuted with the counterexample operands (`minus` over `u32` declared
associative: `counterexample a=0, b=1, c=1`), and one the ladder does not
settle stays open for Lean. The compiler runs the same bit-level decider
on the laws a program declares before it consumes one. A float operand's
laws, and a record's with a float or view field, are not stated: IEEE `==`
is no equality of values (a NaN equals nothing), so a float law is
unproved, and the REPL's `:lean` states it. The REPL's `:lean` states the
same theorems over the extracted definition (`95-extraction.md`), each
with the shape its law fixes (`identity` binds the element through the
fuel monad before the application), so the claim can be proved rather than
repeated.

A refuted or unproved law never drives a rewrite. `order bounded` over a
combine whose associative law is not established keeps the exact named
order in an ordinary build and records an `OAK-T1602` diagnostic; the
strict and verified profiles fail closed on that diagnostic
(`compiler/e2e_laws_consumer_test.go`). `order bounded` over a proved law
still lowers to `reduce.chain`. Declaring a false law therefore cannot
change a reduction's grouping: floating-point addition declared
associative keeps the tree's `2^24 + 2` rather than the chain's `2^24`
over `[2^24, 1, 1, 1]` unless the law is established. The bound on the
difference an established float permission allows is `Oak.FloatBounds`
(`55-parallelism.md` §4).

### 14b. Processor-feature realizations

```oak
count: (xs: []u8) -> u32 dispatch { sve: count_sve, rvv: count_rvv } = ...
```

`dispatch { feature: function, ... }` follows the effect and laws clauses,
at most once. Each slot names a feature of the closed catalog (`sve`,
`sve2`, `crc`, `sha2`, `rvv`) and a top-level function of the identical
signature, which may be a definition-less declaration an `.oakasm` unit
provides. The
body is the meaning; the slots are realizations the program selects once
at startup when the processor has the feature (`93-simd.md` §6).

## 15. The parser's limits

The parser reads a file by recursion, one call for each construct that
stands inside another, and every pass behind it walks the tree the same
way. A file could therefore ask for more stack than a process has, and
running out of stack is not an error a program recovers from: two megabytes
of `[` ended `oak vet` and the language server. A file of nothing but
mistakes was told about every one of them, 100,000 diagnostics for 400 KB
of `try`. Four numbers bound what one file asks of the front end.

**None is a rule of the language.** The language does not say how deep a
program nests, how much may stand in a row or how many mistakes a file may
hold, and whether it should is not settled. They are limits of this
implementation, chosen far above what a program needs: the deepest source
of the repository nests 66 levels, and the longest row in one adds 40
nodes to the depth of its tree.

| Code | Rule |
| --- | --- |
| `OAK-P1008` | No construct of a file is nested more than 1024 levels deep (`parser.MaxNestingDepth`). The error is at the token that passes the limit, and nothing is reported after it: `nesting is deeper than 1024 levels here, the limit of the parser, which reads no further`. |
| `OAK-P1008` | No more than 100,000 operators follow one another (`parser.MaxOperatorChain`), and no function chains its early returns deeper than 32768 guard clauses in a row do (`parser.MaxReturnChain`). The error is at the operator or the statement that passes the limit, and nothing is reported after it: `more than 100000 operators, calls and accesses follow one another here, the limit of the parser, which reads no further`, or `the early returns of this function nest what follows them deeper here than 32768 in a row would, the limit of the parser, which reads no further`. |

**What a level is.** The first limit is on what the source nests: the
constructs that stand inside one another, which the parser reads by
recursion.

- A statement, an expression, a type and a pattern each count one level
  where they stand inside another construct: a statement of a block; an
  operand, an element, an argument, a parenthesized expression, a branch of
  a conditional and the value of a declaration; the element of an array
  type, an argument of a generic type, a parameter and the result of a
  function type and the field of a record type; the payload of a variant
  pattern. `pub`, an operator marker and `defer` hold the declaration or
  the statement they stand before.
- What stands in a row is not nested, and no length of it is a level: the
  terms of a line of operators, the statements of a block, the arguments
  of a call and the elements of a list. `a + b + c` is `(a + b) + c`, a
  tree as deep as the line is long, and a `return` puts the statements
  after it into the branch that did not return (§2e); neither is nesting
  the source wrote. A row has the limits below. String literals joined by
  `+` are one literal (§2a) and add nothing to the tree, so a literal may
  be split over any number of lines.

**What stands in a row.** Every pass behind the parser descends the tree
by recursion, so a row costs those passes stack for each of its terms,
flat as it is written. The other limits are on the depth a row adds to the
tree, in nodes:

- An operator holds what stands on its left one node down, and so does
  each `.field`, call, index and `?` after an expression, each `&` of an
  intersection of types, and each argument after the first of a generic
  application. 100,000 of them may follow one another.
- An early return puts the statements after it five nodes down when the
  returns of its function are lowered: the statement, the conditional, the
  arm that did not return, the block expression of that arm and its block.
  The statements after a return may stand 163,840 nodes below the body of
  their function, which is where 32768 guard clauses, `c ? { return e }`
  one after another, put the last of them. A return that stands deeper
  inside its statement puts what follows it deeper and reaches the limit
  sooner, and so do returns in the operands of one call or the elements of
  one array literal, which the lowering chains in the same way. A function
  over the limit is reported once, at the statement that stands too deep,
  and its body is left empty.
- The tree of a function that returns early is measured when the lowering
  has built it, with the lines of operators and the function literals in
  it, and may be as deep as that chain and the 4096 nodes the first limit
  allows the statements at its end. A file in which a line of operators
  stands over such a function is measured as a whole and held to the same
  depth.
- A conditional that holds a return and has more than one arm that goes
  on has the statements after it in each of those arms, a copy in every
  one but the last (§2e), and a copy holds the conditionals after it,
  which copy in turn. What the conditionals of one body copy is held to
  the size of the body: all the copies together may hold as many nodes
  as the body does when the first of them is asked for, so a lowered body
  is at most twice what was written. The conditional whose copies would
  pass that is joined through the function's flag and cell instead, and
  so is every such conditional the lowering reaches after it in the body.
  The test of the flag that follows a joined conditional takes what
  follows as a guard clause does, five nodes down, and is held to the
  limit above with the guard clauses of its function. This bounds a
  function without a value and one whose declared result is a scalar.
  **For a function with any other result nothing bounds the
  copies**: n conditionals of two such arms, one after another, are 2^n
  copies of the end of the body, and eighteen of them take `oak vet` a
  minute and 5.7 GB. Bounding them means joining them, which refuses a
  function whose result has no zero value or borrows; that is not
  settled (§2e).

**What the passes behind the parser may rely on.** The tree of a file is at
most 4096 nodes deep where nothing stands in a long row, four for each
level: a conditional whose branch is a block holds the block's statements
four nodes down. A line of operators makes it at most 100,000 nodes deeper
and the returns of a function at most 163,840, and no tree is deeper than
172,032 nodes in all. A pass that walks the tree by recursion is bounded
by that. `parser/limits_test.go` holds the parser to it for every
construct that nests and everything that stands in a row, for every Oak
file of the repository and under `FuzzParse`, on a stack of 16 MiB for
nesting and of 128 MiB for a row as long as its limit, and
`parser/recursion_test.go` requires every function of the parser that can
reach itself to count a level or to follow a tree that is already
bounded. The pass before the parser, which turns indentation into braces,
does not recurse.

**The number of errors.** The parser reports at most 20 syntax errors for
one file (`parser.MaxSyntaxErrors`). The twentieth carries the note `20
syntax errors is the limit for one file: the parser stops here and reports
nothing after it`, and the parser stops. The note has no code of its own,
as the count of the statements a file is told about has none
(`15-diagnostics.md` §2); that count, ten statements at the top level of a
file (`OAK-P1007`), is taken when the parse is done and is separate.

When the parser stops, at any of these limits, the rest of the file reads
as its end. The tree holds what was complete before that. The file has an
error, so nothing compiles it, and a tool that reads the tree of a file
with errors, as the language server does, reads one that is bounded.

The limits hold for every command that reads source, a file of a package
as for a single file: `oak build`, `vet`, `run`, `test`, `prove`, `fmt`,
`doc`, the REPL for each input, and the language server for each document.
