# Diagnostics and Error Experience

This document is normative for Oak compiler diagnostics.

Diagnostics are part of the programming language user experience. They are not
an afterthought of parsing or type checking and they are not merely strings
printed when compilation fails.

Oak's rule is:

> **The compiler is the constraint solver. Diagnostics explain the result in
> programmer concepts.**

The programmer should not have to reconstruct the compiler's constraint graph
from internal terminology, anonymous type variables, or a cascade of secondary
failures.

## 1. First-class diagnostic values

Every compiler diagnostic is a structured semantic value with at least:

- severity;
- stable diagnostic code;
- semantic category;
- short human-facing title;
- exactly one primary source cause;
- zero or more secondary source labels;
- zero or more explanatory notes;
- zero or more actionable help messages.

CLI text, LSP diagnostics, editor hyperlinks, JSON output, tests, documentation,
and future debugger/tooling views are projections of the same diagnostic value.
No renderer is the semantic source of truth.

Compatibility APIs may temporarily accept plain strings while old compiler
phases migrate, but new load-bearing diagnostics should be structured at the
point where the semantic failure is known.

## 2. Stable codes

Diagnostic wording may improve. Diagnostic identity must remain stable.

Codes use the `OAK-<category><number>` family. Initial category prefixes are:

| Prefix | Category |
| --- | --- |
| `P` | parsing / syntax |
| `T` | types / inference / constraints |
| `B` | borrowing / ownership / lifetime authority |
| `E` | effects / capabilities |
| `R` | representation / layout / ABI |
| `S` | source / encoding / location |
| `C` | compiler pipeline / configuration |
| `I` | internal compiler invariant failure |
| `F` | foreign interface (`92-ffi.md`) |
| `D` | discipline profile (`85-discipline.md`) |
| `M` | modules / packages / imports / visibility (`83-modules.md`) |

`0000` is the migration fallback for an otherwise structured diagnostic whose
specific stable code has not yet been assigned. User-facing production errors
should migrate toward specific nonzero codes.

**Core type codes.** The type errors a program most often meets carry these
codes wherever they arise; the message names the position (a variable, an
argument, a return, an array element). They are asserted by
`compiler/type_codes_test.go`, and the constants live in
`typechecker/diagnostics.go`.

| Code | Condition |
| --- | --- |
| `OAK-T1001` | A name has no binding in scope. |
| `OAK-T1002` | A type position names no type. |
| `OAK-T1003` | A binding repeats a name already in scope; Oak has no shadowing. A function declared under the name of a primitive type repeats one: the type is in scope in every package (`83-modules.md` §3.4). |
| `OAK-T1004` | A type is applied to arguments its declaration does not take: too many, too few, none for a generic type, any for a type that takes none, a type where a constant is declared or a constant where a type is (`20-types.md` §11.0a). |
| `OAK-T1101` | A value's type is not the type its position requires. |
| `OAK-T1102` | A condition (`if`, `while`, `assert`, `static_assert`) is not `Bool`; there is no truthiness. |
| `OAK-T1103` | An operator's operands are outside its domain, such as mixed widths, signed bitwise operands or non-`Bool` logic. |
| `OAK-T1201` | A call passes the wrong number of arguments. |
| `OAK-T1202` | A call's callee is not a function. |
| `OAK-T1301` | A field access names a field the record lacks. |
| `OAK-T1302` | A record literal omits a required field. |
| `OAK-T1401` | A variant the ADT does not declare. |
| `OAK-T1402` | A payload given to a bare variant, or missing from one that needs it. |
| `OAK-T1501` | A literal lies outside its type's range. |
| `OAK-T1502` | An array literal's element count differs from its type's length. |
| `OAK-T1503` | A constant shift count is at or beyond the operand's width. |

Each core type code also has a public-pipeline case in
`compiler/testdata/diagnostics`.

**Core syntax codes.** The parser's common errors carry these codes, asserted
with and without layout by `parser/codes_test.go`; the constants live in
`parser/diagnostics.go`.

| Code | Condition |
| --- | --- |
| `OAK-P1001` | The grammar requires a different token next. |
| `OAK-P1002` | An expression is required and none begins here: a missing operand, initializer or condition, or a token that cannot start an expression. |
| `OAK-P1003` | A token cannot begin a statement, such as one closing brace too many. |
| `OAK-P1004` | A block is still open at the end of the input. |
| `OAK-P1005` | The scanner could not form a token, such as an unclosed string or an illegal character. |
| `OAK-P1006` | A numeric literal does not parse or is out of range. |
| `OAK-P1007` | A statement stands at the top level of a source file, which holds imports and declarations (`83-modules.md` §2). |

`OAK-P1007` is a rule of the file, not of the grammar a block and the REPL
share. The parser reports it when asked to
(`Parser.RejectTopLevelStatements`), and `Compilation.Parse` and the package
loader ask for every file they parse. It is asserted by
`parser/top_level_test.go` and, on each route, by
`compiler/top_level_test.go`. A file of nothing but statements is told about
the first ten and the number of the rest.

A syntax error reaches the user as the parser recorded it. `Compilation.Parse`
and the package loader return the parser's diagnostics, each with its code,
its range and the file it was found in, as a `DiagnosticError` of phase
`syntax`; no stage reduces one to its message. So every command that compiles
source (`oak build`, `vet`, `run`, `test`, `prove`) prints
`error[<code>]: <path>:<line>:<column>: <message>`, for a single file and
for a package directory. `<path>` is the path the source was given under for
a single file and the file's absolute path in a package build, as for any
other diagnostic of that build; `oak test` names the assembled source of a
package without clauses (`110-testing.md`). An error from a parser site that
has no specific code yet carries the fallback `OAK-P0000` and the same
position. `compiler/syntax_codes_test.go` asserts the codes, positions and
files on each route and `syntax_diagnostics_cli_test.go` the output of each
command; each core syntax code also has a public-pipeline case in
`compiler/testdata/diagnostics`.

Two lowering-shape conditions carry the `M` prefix for stability although
they are not module conditions: `OAK-M0301` (protocol declaration shape,
`112-protocols.md` §1) and `OAK-M0401` (the propagation form, `10-syntax.md`
§2d). A lowering that refuses a form reports it once, at the form, with a
position; every node that carries a token has that token's range in the
position projection (`diagnostic.NodeToRange`), whatever kind of node it is
(§10).

Severity is not encoded into the code. A code identifies the semantic condition,
not how one particular compiler mode chooses to display it.

## 3. Primary and secondary causes

A diagnostic has exactly one **primary** source cause: the place where the
compiler needs the programmer's attention.

Other relevant source ranges are **secondary** labels. They answer questions
such as:

- where a conflicting type came from;
- where a borrow began;
- where backing storage ends;
- where a generic requirement was declared;
- where an inferred effect was introduced;
- where a concrete representation was selected;
- where a resource was consumed;
- where a symbolic extent or region fact originated.

The compiler should prefer causal explanations over proximity. The token nearest
the final failure is not necessarily the most useful primary label.

For example, a view escape should conceptually read:

```text
error[OAK-B....]: view escapes its backing storage

  primary: returned view escapes here
  secondary: backing storage ends here
  note: the view does not own the referenced bytes
  help: return an owned value or keep the backing storage alive
```

The message should not require the programmer to understand an internal region
variable unless that variable is genuinely part of an explicit public contract.

## 4. Explain programmer concepts, not solver internals

Oak may internally solve:

- unification constraints;
- ownership and exclusivity constraints;
- resource consumption and alias-class constraints;
- region containment;
- symbolic extent/range propositions;
- effect/capability requirements;
- GADT/refinement propositions;
- record-shape predicates;
- representation/layout obligations.

Diagnostics translate those failures into the abstraction the programmer used.

Prefer:

```text
view escapes its buffer
```

over:

```text
region r17 does not outlive region r23
```

Prefer:

```text
`Point3` does not satisfy `Position`
missing required field `y: f32`
```

over a raw failed predicate dump.

Prefer:

```text
this call inferred `T = Packet`
`Packet.payload` is writable, but the function requires a read-only view here
```

over anonymous unification-variable output.

For symbolic extent failures, explain the programmer-visible origins of the
length facts rather than only printing fresh solver names. For example:

```text
input has length N from parameter `input`
output has length M from parameter `output`
this operation requires N = M, but Oak cannot prove that relationship
```

An expanded "explain" view may expose internal normalized propositions for
compiler engineers and advanced users, but ordinary diagnostics lead with
source-level semantics.

A message that names two types says that they differ, so it never gives two
different types one spelling. Two different types can be spelled alike: an
instance of a generic record is spelled by its symbol (`Box[u8]` is
`Box_u8`), and a type position that writes that symbol where nothing
declares the name is another type. A type checker message that names such a
pair follows each spelling with what tells it apart:

```text
argument 1: expected Box_u8 (a type name with no declaration), got Box_u8 (the instance Box[u8])
```

Where the name sits inside the type, the note names it
(`[2]Box_u8 (Box_u8 is the instance Box[u8])`). Where nothing nameable
tells the two apart, as with two type parameters called `T`, the message
still says that they are different types
(`T (type 1 of the 2 spelled this way)`). Types are told apart by the
checker's identity judgment, never by comparing their spellings, and a
message whose types are spelled apart is unchanged.

A message that names one type spells it as the source writes it. An
instance of a generic record, sum type, refinement or function is the
application of its template to its arguments, at any nesting and under an
array, a view or a span (`Opt[u8]`, `[4]Opt[Box[u8]]`, `IrqId[4]`,
`size[string]`), where the type itself prints the symbol of its
specialization (`Opt_u8`). The spelling comes from the checker's record of
the instantiation, because no text tells `Opt_u8` the instance from
`Opt_u8` a declared type: `TypeChecker.SourceSpelling` for a type, and
`SourceSpellingOfName` and `SourceSpellingOfTypeExpression` for a stage
that knows a type by its name or by a type expression of a declaration
(`typechecker/type_spelling.go`). The equality refusal (`OAK-T0601`), the
errors of the layout builtins, the claims and refusals of the layout
model with its reasons (`OAK-R0302`, `OAK-R0303`), the borrow inside a
packed record (`OAK-R0304`), with its notes and its help line, and the
record without a layout (`OAK-R0305`) take it:

```text
static_assert failed: size_of[Opt[u8]]() == u32(9) is false: the left side is 8 and the right side is 9
size_of[Opt[string]]() has no value in Oak's layout model: tagged union Opt[string] has no layout: variant Some: the type string has no established placement
cannot take a view of w.words: the packed record Wire[u32] aligns it to 1 byte, and its u32 elements need 4-byte alignment
record Ring[Box[u8], 0] has no layout: field buffer: the array [0]Box[u8] has no elements, and so no placement
```

A template is written once and reported once for each instantiation, at
the same line and column, so a diagnostic of the layout stages that is
about one instantiation names it: `static_assert in f[u64] failed: …`, and
`size_of[string]() in size[string] has no value in Oak's layout model: …`.

The type checker's other messages do not take it yet. A mismatch
(`OAK-T1101`) prints the symbol, `expected type Box_u8, got u8`, with what
tells it apart where two types are spelled alike (above), and a function
type, a union or an anonymous record shape that mentions an instance
prints the symbol inside it wherever it is named.

A declared semantic record is spelled by its shape, which another
declaration with the same fields shares. A mismatch between two declared
records names each by its declaration. Where the flow is refused because
the C backend does not lower it and the language has not decided it
(`90-backend.md` §5b, `20-types.md` §5.1), the message says so, and gives
the forms that every lane accepts:

```text
argument 1: expected u8_ab, got AB
  = note: AB and u8_ab are separate declared records, and the C backend converts neither to the other: the flow is refused for every command held to the code generator, until the language decides it (docs/spec/90-backend.md section 5b)
  = help: build the u8_ab from the fields, `u8_ab { ... }`, or accept every record with those fields through a constraint on a type parameter, [T: u8_ab]
```

Such a rejection is reported by the `values` phase, and a program the
language refuses by `typecheck` (`90-backend.md` §5b): the first line a
command prints, `values failed:`, says that the program is Oak and that a
lane cannot build it.

A message never prints a name the program cannot write. A name with two
adjacent underscores is the compiler's (`83-modules.md` §7), and every
renderer spells it as the source does (`modules.DemangleText`): a
declaration of another package as `path.name`, and an instance whose
customary symbol is taken by another declaration (`20-types.md` §11.2) as
the application the source writes:

```text
argument 1: expected Idx[Thread], got Idx_Thread
```

Here `Idx_Thread` is a record the program declares, and the instance's own
symbol, `__oak_spec__Idx__Thread__`, is not printed. One such name is still
printed as the compiler spells it: the customary symbol of an instance of
another package's generic declaration (`sort__sort_upartition_Key` for
`sort.sort_partition` at `Key`), which decodes only with the checker's
table of instances.

A syntax error names a token by its text (`found '-'`) and a kind of token
by its spelling or by what it is (`'{'`, `an identifier`, `an integer
literal`, `end of input`), never by the name the compiler gives the kind
(`INT`, `IDENTITY`, `EOF`).

A message has words for whatever it names. A value the compiler does not
have, such as the type of an expression that did not check, is not handed
to the formatter: `expected Fail, got %!s(<nil>)` is the formatter's text,
not a diagnostic's (§9 has the rule for that case).

## 5. Inference diagnostics

Because Oak intentionally minimizes routine annotations, inference failures are a
major part of the language interface.

An inference diagnostic should report the smallest useful conflict:

1. the value/expression whose type could not be established;
2. the strongest useful facts the compiler inferred;
3. the two requirements that conflict, when applicable;
4. the smallest annotation or program change that can resolve ambiguity safely.

Do not respond to an inference failure by demanding a fully annotated expression
tree when one local annotation is sufficient.

If inference has multiple valid semantic answers and no principal/stable answer,
Oak asks for an annotation rather than guessing.

Indexed ADT diagnostics use stable identities:

- `OAK-T0301` — a constructor result does not name the enclosing ADT with the
  declared number of indices;
- `OAK-T0302` — a constructor's result equations cannot inhabit the expected
  indexed ADT application.

The latter should name the constructor, its declared result, and the expected
application without exposing internal unification variables.

## 6. Borrowing and ownership diagnostics

Borrow diagnostics should describe ownership operations and storage relationships:

- owner;
- view/span creation;
- mutable/read authority;
- overlap;
- escape;
- move/consume;
- alias/provenance chains relevant to consumption;
- backing storage lifetime.

Views and spans exist partly so ordinary code does not need explicit lifetime
syntax. Diagnostics must preserve that abstraction: users should normally see
"view", "span", "owner", "buffer", and the relevant source expressions rather
than solver-generated lifetime names.

When two writable spans overlap, show both ranges. When storage ends before a
view, show both endpoints. When a resource was consumed, show the consume site,
the later use, and any intervening alias/provenance relationship needed to explain
why the later name lost authority.

The first stable borrow-conflict family is:

| Code | Meaning |
| --- | --- |
| `OAK-B0101` | a view/span binding is reassigned while it still carries borrowed access |
| `OAK-B0102` | an owner is used directly while a writable span has exclusive access |
| `OAK-B0103` | an owner is mutated while read-only views are active |
| `OAK-B0104` | a read-only view is requested while writable span access is active |
| `OAK-B0105` | a writable span is requested while read-only views are active |
| `OAK-B0106` | writable span regions overlap or cannot be proved disjoint |
| `OAK-B0109` | a view/span escapes the lifetime currently established for its owner |
| `OAK-B0110` | unsafe code assumes mutable-region disjointness that safe analysis could not prove |
| `OAK-B0111` | a resource or alias is used after its authority was consumed |
| `OAK-B0112` | a resource call requires exclusive authority but two mode-marked arguments alias the same resource |
| `OAK-B0114` | a callee forwards one of its own mode-marked resource parameters beyond its entry authority (borrowed to borrowed-mut or consumed, borrowed-mut to consumed), or retains a borrowed one by returning it or storing it in a record or array |
| `OAK-B0115` | a resource is passed through a callable whose resource contract is unknown (a function-typed parameter, a closure, or a reassigned function value) |
| `OAK-B0116` | a function value passed for a function-typed parameter does not carry the callable contract that parameter requires (a consuming function for a borrowed requirement, an uncontracted or unknown value for any mode) |
| `OAK-B0117` | a function body does not produce its declared result identity: a fresh-return body returns a parameter or an alias of one, an alias-return body returns anything but the declared parameter's authority on some path, or a borrow-return body returns authority derived from a parameter outside its declared origin set or of unknown provenance, or widens a shared borrow into a declared mutable reborrow; not raised for a callable whose result identity is trusted (`via unsafe`, `112-protocols.md` §5.1), where the claim is a recorded assumption |
| `OAK-B0118` | a borrowed result's dependency is violated: its owner is mutated, consumed, or rebound while it lives; the result itself is mutated (unless it is a mutable reborrow), consumed, stored in an array, stored in a record whose binding outlives an owner, or returned without a contract tying it to the parameter it depends on; a record holding a borrowed field is passed to a call or returned; or a rebinding would let the result outlive its owner or its scope |
| `OAK-B0121` | a literal of a typestate-indexed resource is constructed in a state that is neither the protocol's initial state nor a state the enclosing via callable's transition enters |
| `OAK-B0120` | an owned resource whose protocol declares terminal states leaves scope, or is rebound, without having reached one on every path and without passing its custody on by return, consumption, or a surviving alias |
| `OAK-B0119` | a resource is used — read, projected, passed in any position, rebound, or returned — while a live mutable reborrow of it (or of an alias) suspends it, until the reborrow's scope ends |
| `OAK-B0113` | a region-indexed signature is invalid (its return region names no parameter or two, or a view from a span region), its body returns a borrow outside the region, or a call's region argument is not a traceable borrow |

For `OAK-B0106`, known regions use half-open interval semantics. The diagnostic
should show the requested region and one earliest causal conflicting span. If a
region is unknown, Oak fails closed and explains that it could not prove the two
writable regions disjoint. It must not describe this conservative rejection as a
proven overlap.

For `OAK-B0111`, the primary label is the invalid later use. The consume site is
a secondary label. If the later name is not the syntactic name consumed directly,
the diagnostic must include the shortest useful programmer-visible alias or
provenance chain connecting it to the consumed authority. It should not dump an
internal alias-set identifier.

For `OAK-B0112`, the primary label is the argument (or the receiver, labeled
"receiver") whose semantic parameter mode requires exclusive authority. The conflicting argument is a secondary label.
When the two arguments use different names, include the shortest useful alias or
provenance chain showing why they identify one resource authority class. A call
rejected for this conflict has not occurred semantically, so the diagnostic must
not trigger a derivative use-after-consume error merely because one of its
parameters was marked consuming.

For `OAK-B0114`, the primary label is the argument forwarded beyond its entry
authority (or the returned or stored identifier, for retention), the parameter
declaration is a secondary label, and an alias chain
is included when the argument is not the parameter's own name. The rejected
call has not occurred semantically: it consumes nothing and must not cascade
into `OAK-B0111`.

For `OAK-B0115`, the primary label is the resource argument; the note names the
callable and says why its contract is unknown. The call is not analyzed
further, so it neither consumes nor borrows.

For `OAK-B0116`, the primary label is the function-valued argument; the title
states the required callable contract and the contract the argument carries
(or that it is unknown). The rejected call has not occurred.

For `OAK-B0117`, the primary label is the returned name (or the function
name when the result is not a named resource); the title states the
declared identity and what the body returns instead, and the help asks for
the declaration to match the body or the body to match the declaration.

For `OAK-B0118`, the primary label is the offending argument, returned
value, stored value, or rebound name; a secondary label marks the binding
that created the dependency and names the owners it depends on, and the
note states the rule (owner readable but not mutable, consumable, or
rebindable; result not mutable, consumable, storable, or longer-lived than
its scope).

For `OAK-B0119`, the primary label is the suspended use; a secondary
label marks the binding of the mutable reborrow that suspends the owner,
and the help suggests finishing with the reborrow in an inner scope or
borrowing as shared.

For `OAK-B0121`, the primary label is the literal; the note names the
initial state, and the help names the transition that may construct the
state.

For `OAK-B0120`, the primary label is where the name took custody (its
declaration, or the parameter); the title names the resource type and its
terminal states and says whether the terminal state is missing on every
path or on some only; the note lists the closers.

For `OAK-B0113` (`50-borrowing.md` section 8c), the primary label is the returned expression in the callee, or the region argument at the caller. A note names what the returned view borrows instead (a local owner, another parameter, a temporary) or why the source cannot be traced, and the help names the parameter the signature commits to.

When several active borrows or aliases could explain the same conflict, the
compiler should choose causal context deterministically, preferring the earliest
relevant source operation and shortest useful provenance explanation. Map
iteration order, allocation order, or internal pointer identity must never select
the explanation.

## 7. Parallelism and proposition diagnostics

Explicit parallel operations rely on ownership, effect, extent, range, and
algebraic propositions. A rejection should name the missing fact rather than
collapse to a generic "cannot parallelize" message.

Examples include:

```text
cannot prove writes from distinct iterations are disjoint
input and output extents are not proven equal
callback may perform Thread.Block, which this operation forbids
reduction operator is not known to permit reassociation
resource consumed in one iteration may be used by another iteration
```

For a failed symbolic extent/range proof, diagnostics should show the normalized
programmer-facing relationship being requested and trace each symbolic operand to
the source expression or contract that introduced it. Internal fresh-variable
numbers are suitable only for an expanded debug/explain projection.

## 8. Help must be safe and mechanically credible

A `help` message is actionable advice, not speculation.

The compiler must not recommend a transformation that:

- weakens type safety;
- inserts a hidden runtime cast;
- changes ownership unexpectedly;
- introduces allocation without saying so;
- changes ABI/layout silently;
- broadens effects/capabilities unexpectedly;
- relies on `unsafe` merely to silence the checker.

When several repairs are possible, prefer describing the semantic choices rather
than pretending one rewrite is universally correct.

## 9. Suppress cascades

One root cause should not produce a wall of derivative errors.

Compiler phases should mark poisoned/unknown facts after a primary error and avoid
reporting consequences that add no new information. A later diagnostic is useful
only if it is independently actionable or explains a distinct cause.

The quality target is not "maximum number of detected inconsistencies". It is
"minimum set of diagnostics that lets the programmer understand and repair the
program".

A mismatch is not reported against a type that did not check. The payload of
`.Err(.Missing)`, where the payload type has no variant `Missing`, is one
error at the payload; "variant Err payload: expected Fail, got ..." after it
would report the same cause again, with no type to print.

## 10. Exact locations and links

Diagnostics use Oak's canonical UTF-8 byte spans and source identity internally.
Editor coordinates are derived exactly as UTF-16 positions.

All human-facing source locations should be able to project to:

- `filename:line:column` terminal links;
- `vscode://file/...:line:column` links;
- exact LSP ranges;
- source excerpts/code frames.

A renderer must not estimate a range from byte length when exact source spans are
available.

An error about something the source says names its line and column. Line
1, column 1 is a position like any other: an error at the first token of a
file prints `1:1`, as the same error one line down prints `2:1`. Only a
diagnostic built without a range names no place (`Diagnostic.HasPosition`):
one about a file or a build as a whole, such as a root package without
`main` (`OAK-C0201`), which names the file. A node a compiler pass built
carries a token without a line, and a diagnostic at it names no place
either, never line 0. `compiler/diagnostic_hygiene_test.go` holds every
error of the diagnostic corpus to this, apart from the codes it lists with
their reason. The module loader's errors (`83-modules.md` §8) name their
file in the message and do not carry a range yet.

The parser never drops source text. A statement or an expression it cannot
finish is a syntax error at the token where it stopped, never an absent
node: `return ,` is `OAK-P1002` at the comma, not a block that lacks the
`return` and builds as a different program. A source the parser accepts
without a diagnostic is therefore whole in its tree: every statement is
there, and no node lacks a child its grammar requires. Each production
reports its own failure; a statement that parses to nothing without an
error is reported by the statement list that holds it (`OAK-P1001`), and
`;`, the empty statement, is the one statement without a node. A tree built
beside a diagnostic is partial, but a tool can still walk and print it: a
node whose required child did not parse is left out, not kept without the
child (`parser/dropped_input_test.go`, and `FuzzParse` on arbitrary input).
No later stage drops source text either. A statement at the top level of a
file is one no backend would emit, so it is `OAK-P1007` where it stands
(`83-modules.md` §2), not a statement that is checked and then never run.

The parser owns the position of every syntax error. A token that cannot
begin a statement — an extra `}` after a function body, a stray `)` — is
reported at that token by the parser (`unexpected '}': no block is open
here`), and no statement without an expression reaches a later phase: the
checker's "nil expression encountered (parser error)" is an internal
inconsistency (§13), never the first report of a syntax mistake. Found
when an unbalanced brace in a standard-library module surfaced only as
that positionless message in the lowering stage
(`parser/unbalanced_brace_test.go`).

Every syntax error names a place in its source. A token the grammar
requires beyond the end of the input is reported at the end of the input,
whatever the token source answers with there: no diagnostic names a line 0
(`parser/truncated_input_test.go`; `compiler/syntax_codes_test.go` cuts every
accepted-syntax case at every character and checks each error of each
prefix).

A syntax error is about the token it is reported at. Where the parser
stands on a token the grammar does not allow there, the error is at that
token and names it: `expected an identifier, found '5'`. Where the grammar
requires a token after the one the parser stands on, the error is at the
token that follows and says so: `expected next token to be ')', received
'2'`. An error never describes one token at the position of another
(`parser/token_spelling_test.go`).

## 11. Determinism

Given the same source, compiler version, target options, and diagnostic mode,
diagnostic ordering and semantic contents are deterministic.

Map iteration order, pointer addresses, internal fresh-variable numbering, and
other unstable implementation details must not leak into user-facing output.

This is required for reproducible builds, golden tests, editor stability, and
useful bug reports.

## 12. Testing policy

Important diagnostics should have two kinds of tests:

1. **structural tests** — stable code, category, severity, labels, notes/help,
   source ranges and machine-readable data;
2. **presentation tests** — concise rendering snapshots for representative human
   output.

Structural assertions are authoritative. Wording snapshots may change when the
new wording is demonstrably better, without changing the diagnostic code.

Tests should include Unicode source positions, layout syntax, nested inference,
borrow/region failures, resource-consumption aliases, symbolic extent/range
failures, parallel legality failures, record-shape failures, and multi-source
context where applicable.

Two tests check what every diagnostic owes its reader, whatever it reports,
over the diagnostic corpus (`compiler/testdata/diagnostics`): an error names
a line and a column (§10), and no diagnostic, rendered as the commands print
it, contains a name with two adjacent underscores, a formatting verb
without its value, or the symbol the checker chose for an instance of a
generic declaration in that case (§4). A case added to the corpus for one
diagnostic is held to both.

## 13. Internal compiler errors

A compiler invariant failure is not a user program error.

Internal failures use the internal diagnostic category and should identify:

- the violated compiler invariant;
- the compiler phase;
- relevant source location if known;
- enough structured context to file a reproducible compiler bug.

The compiler must not disguise an internal invariant failure as a type error or
encourage the programmer to rewrite valid source to avoid it.

### 13.1 A compiler panic (`OAK-I0001`)

An invariant the compiler does not check shows up as a panic in its
implementation. No command shows that panic as the implementation's stack
trace, and none exits on it with the status of a usage error. Every command
reports it the same way (`internal/ice`, `internal/cliapp`):

- **One line** on standard error, the diagnostic `OAK-I0001` of the internal
  category:

  ```text
  error[OAK-I0001]: internal compiler error in <phase>: <what failed> (oak <version>, <os>/<arch>); this is a bug in the compiler, not in your program: please report it at https://github.com/SCKelemen/oak/issues with the command and the source that produced it (OAK_BACKTRACE=1 prints the Go stack)
  ```

  `<what failed>` is the value of the panic on one line, `<version>` is what
  `oak version` prints, and the platform is the host's.
- **The phase** is the stage the compiler had most recently entered: module
  loading, parsing, elaboration (the rewrites between parsing and checking),
  inlining, type checking, optimization, native lowering, borrow checking,
  discipline and effect analysis, lowering, code generation, linking, C
  compilation, running tests, or theorem proving. Before the first of them
  and between them it is the command driver, the command's own code.
- **Exit status 70** (`115-tooling.md` §1), whatever the command. `oak
  prove` and `oak test` exit 2 when a package does not compile; an internal
  error says nothing about the package, so it is not that status.
- **The Go stack only on request.** With `OAK_BACKTRACE` set to anything but
  the empty string or `0`, the stack of the goroutine that panicked follows
  the line (`115-tooling.md` §3).
- **Cleanup.** The command unwinds before it reports, so the temporary
  directories it created are removed, as on any other failure.
- **Goroutines.** A panic on a goroutine a command starts (a prover
  worker, a variable order racing in the verifier, an optimizer analysis,
  a test case worker) continues on the goroutine that waits for it and is
  reported the same way.
- **The language server** keeps serving. A panic while it analyzes a package
  is an `OAK-I0001` diagnostic on an open document of that package; a
  request that panics is answered with a JSON-RPC internal error
  (`-32603`); either way the line goes to the server's log.

`OAK-I0000` remains the fallback for an invariant failure that a phase
detects and reports as a diagnostic. The boundary is in the commands: a
program that calls the compiler's packages directly sees their panics.

## 14. Design test

For every new checker feature ask:

> Can a programmer understand this failure from the diagnostic without manually
> becoming the compiler's constraint solver?

If not, the feature is not complete from Oak's user-experience perspective.
