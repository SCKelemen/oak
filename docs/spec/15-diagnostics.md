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
| `K` | kernels (`56-kernels.md`) |
| `V` | verification: theorems (`125-verification.md`) |

`0000` is the migration fallback for an otherwise structured diagnostic whose
specific stable code has not yet been assigned. User-facing production errors
should migrate toward specific nonzero codes. Section 2.1 lists every code,
and section 2.2 says how a new one is taken.

**Core type codes.** The type errors a program most often meets carry these
codes wherever they arise; the message names the position (a variable, an
argument, a return, an array element). They are asserted by
`compiler/type_codes_test.go`, and the constants live in
`typechecker/diagnostics.go`.

| Code | Condition |
| --- | --- |
| `OAK-T0902` | A type stores itself by value, directly or through the types it stores, and so has no finite size (`40-records.md` §13a). For the compiled lanes: a type declared as its own name, `X: type = X`, which a command that generates no code keeps (`90-backend.md` §5). |
| `OAK-T1001` | A name has no binding in scope. The label of a uniform call that finds no function is one: `v.norm()` names `norm` as the plain call `norm(v)` does (`10-syntax.md` §13). For the compiled lanes: the name of a type where a value is evaluated or assigned, which a command that generates no code takes as it did (`90-backend.md` §5b). |
| `OAK-T1002` | A type position names no type. For the compiled lanes: the name of a value where a type is written, which a command that generates no code reads as the type of the value (`90-backend.md` §5b). |
| `OAK-T1003` | A binding repeats a name already in scope; Oak has no shadowing. A function declared under the name of a primitive type repeats one: the type is in scope in every package (`83-modules.md` §3.4). A type parameter of a sum type that is spelled like a type in scope repeats one where a payload applies a record template to it, since the record's instance is named by its arguments' spelling and the parameter cannot be told from the type there (`20-types.md` §11.0b). So does a declaration under a name of the standard library that is spliced into the program unqualified (`83-modules.md` §9). The rule is the same in a function that holds an early return, whose lowering spells bindings apart (`10-syntax.md` §2e). |
| `OAK-T1004` | A type is applied to arguments its declaration does not take: too many, too few, none for a generic type, any for a type that takes none, a type where a constant is declared or a constant where a type is, and a type, a constant or another declaration's parameter where a view or a span takes its region (`20-types.md` §11.0a). |
| `OAK-T1101` | A value's type is not the type its position requires: a binding, an argument, a return, an assignment, a match arm, an element, an index, a field of a literal, a literal pattern. |
| `OAK-T1102` | A condition (`if`, `while`, `c ? a \| b`, `assert`, `static_assert`) is not `Bool`; there is no truthiness. |
| `OAK-T1103` | An operator's operands are outside its domain, such as mixed widths, mixed signedness, signed bitwise operands or non-`Bool` logic. |
| `OAK-T1104` | A value is indexed or sliced, or a field of it is named, read or assigned, and its type has neither elements nor fields. |
| `OAK-T1105` | A conversion between numeric types is not one that its form performs: a constructor that would narrow or change signedness, a narrowing whose source is not wider, a reinterpretation at another width, a rounding that would widen (`20-types.md` §11.1, §11.3.4). For the compiled lanes: a call the checker types as a builtin constructor they have no lowering for, of `int`, `uint`, `ptr`, `uptr` or `string` (`90-backend.md` §5b). |
| `OAK-T1106` | For the compiled lanes: a store is made into a value that has no name. The root of its place is a call, a conditional, a match, a block or a literal, and no step from it to the stored element or field selects through a span, so the store reaches no binding (`90-backend.md` §5b). |
| `OAK-T1107` | A checked conversion or a checked arithmetic function stands where the type the program calls `Result` lacks the variant `Ok` or `Err` that the form is made of, or the type it calls `Overflow` its variant `Overflow` (`20-types.md` §11.1). |
| `OAK-T1201` | A call passes the wrong number of arguments. |
| `OAK-T1202` | A call's callee is not a function. |
| `OAK-T1301` | A field access or a record literal names a field the record lacks. |
| `OAK-T1302` | A record literal omits a required field. |
| `OAK-T1401` | A variant the ADT does not declare. |
| `OAK-T1402` | A payload given to a bare variant, or missing from one that needs it. |
| `OAK-T1501` | A literal lies outside its type's range. |
| `OAK-T1502` | An array literal's element count differs from its type's length. |
| `OAK-T1503` | A constant shift count is at or beyond the operand's width. |
| `OAK-T1601` | A `break` stands outside a loop body (`85-discipline.md` §3a). |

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
| `OAK-P1008` | A construct is nested deeper than the parser's limit, or more stands in a row, operators or early returns, than the parser's limits on a row allow (`10-syntax.md` §15). The parser stops there. |
| `OAK-P1010` | A type is required and none begins here: a token that cannot start a type, or the definition of a type declaration that is no record, alias or variant list. |
| `OAK-P1011` | A `return` that the rules of early return refuse (`10-syntax.md` §2e): outside a function body, with a value in a unit function or without one in a valued function, or with a value from inside a loop or a quantified iteration of a function whose return type is not annotated. |
| `OAK-P1012` | A bare `\|` follows the two arms of a Bool conditional, where it would begin a third (`10-syntax.md` §3b). |

`OAK-P1007` is a rule of the file, not of the grammar a block and the REPL
share. The parser reports it when asked to
(`Parser.RejectTopLevelStatements`), and `Compilation.Parse` and the package
loader ask for every file they parse. It is asserted by
`parser/top_level_test.go` and, on each route, by
`compiler/top_level_test.go`. A file of nothing but statements is told about
the first ten and the number of the rest.

`OAK-P1008` is a limit of the implementation and not a rule of the grammar:
the parser accepts 1024 levels of nesting and reports the token that
passes them, once, and nothing after it (`10-syntax.md` §15). What stands
in a row is not nesting, a line of operators as little as the statements
after an early return; it has limits of its own under the same code,
100,000 operators one after another and 32768 guard clauses in a row,
reported at the operator or the statement that passes them.
The parser stops in the same way after 20 syntax errors, whatever their
codes; the twentieth carries a note that says so, and the note, like the
count of statements above, has no code. All of them are asserted by
`parser/limits_test.go` and `parser/error_limit_test.go`, and on each
command by `nesting_limit_cli_test.go`.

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
§2d). `OAK-M0402` stands beside the second: the type checker reports it
for the match the propagation form is lowered to, where the function's
result or the operand is no type the form propagates through. A lowering
that refuses a form reports it once, at the form, with a
position; every node that carries a token has that token's range in the
position projection (`diagnostic.NodeToRange`), whatever kind of node it is
(§10). `OAK-S0401` carries the `S` prefix in the same way: it is the
locality rule of scalable vectors (`93-simd.md` §4), not a condition of
the source text.

Severity is not encoded into the code. A code identifies the semantic condition,
not how one particular compiler mode chooses to display it.

### 2.1 The code registry

A code is `OAK-`, the letter of its family and four digits: two for a block
of the family, which holds the codes of one subject, and two for the number
in the block, from `01`. `0000` is the fallback of a family and the only
code that ends in `00`.

The table below lists every code the compiler has. A code has one row, one
meaning and one constant; the row names the constant that carries the code
and the chapter that states the rule (a section number alone is a section
of this chapter). In place of a constant, `reserved` holds the number of a
code that the specification plans or that a change in review has taken, and
`retired` holds the number of a code the compiler no longer prints, so that
it is not given out again.

`diagnostic/registry_test.go` reads this table and parses the Go source of
every package of the module; it imports none of them, so it sees every
package's codes. It fails on:

- a code with two rows or with two constants, which is a code with two
  meanings;
- a constant without a row, a row without a constant, and a row that names
  another constant than the one that carries the code;
- a code that a string of the source names and the table lacks, such as a
  code written into a message;
- a code that the table lacks and that a chapter of the specification,
  the book, a checklist or a case of the diagnostic or regression corpus
  names (the dated notes under `docs/notes` record what a code was on
  their day, and are not held);
- a constant, or a whole string, that is written like a code and is not
  one (`OAK-0000`, `OAK-LSP`);
- a code of a family the table above does not declare, rows out of order,
  and a number that is not the next of its block (section 2.2);
- a diagnostic built without a code from a source that belongs to no
  family, and a fallback printed by a package that the test does not list
  for it, with the reason.

`TestCodeRegistryRefuses` holds the test itself to this list: each of its
cases is a small tree with one of these defects.

| Code | Constant | Meaning | Chapter |
| --- | --- | --- | --- |
| `OAK-B0000` | `diagnostic.CodeBorrowGeneric` | Fallback of the family: a borrow error that has no code of its own yet. | §2 |
| `OAK-B0101` | `borrowchecker.CodeBorrowReassign` | A view or span binding is reassigned while it still carries borrowed access. | §6 |
| `OAK-B0102` | `borrowchecker.CodeOwnerUsedDuringSpan` | An owner is used directly while a writable span has exclusive access. | §6 |
| `OAK-B0103` | `borrowchecker.CodeOwnerWrittenDuringView` | An owner is mutated while read-only views are active. | §6 |
| `OAK-B0104` | `borrowchecker.CodeViewConflictsWithSpan` | A read-only view is requested while writable span access is active. | §6 |
| `OAK-B0105` | `borrowchecker.CodeSpanConflictsWithView` | A writable span is requested while read-only views are active. | §6 |
| `OAK-B0106` | `borrowchecker.CodeSpanOverlap` | Writable span regions overlap or cannot be proved disjoint. | §6 |
| `OAK-B0107` | `borrowchecker.CodeBorrowSuspended` | A span is used while a reborrow of it that a call returned is live. | `50-borrowing.md` §8c |
| `OAK-B0108` | `borrowchecker.CodeReborrowOverlap` | One writable span is passed to two parameters of a call, or a reborrow may overlap a live reborrow of the same span. | `50-borrowing.md` §8c |
| `OAK-B0109` | `borrowchecker.CodeBorrowEscape` | A view or span escapes the lifetime established for its owner. | §6, `50-borrowing.md` §5 |
| `OAK-B0110` | `borrowchecker.CodeUnsafeAssumption` | The recorded assumption of an `unsafe` block: writable regions that the safe analysis could not prove disjoint, or the contract of a foreign buffer. | §6, `92-ffi.md` §2.7 |
| `OAK-B0111` | `typechecker.CodeResourceUsedAfterConsume` | A resource, or an alias of it, is used after its authority was consumed. | §6, `50-borrowing.md` §9 |
| `OAK-B0112` | `typechecker.CodeResourceCallAliasConflict` | A call requires exclusive authority over a resource that two of its mode-marked arguments alias. | §6 |
| `OAK-B0113` | `borrowchecker.CodeReturnedBorrowRegion` | A region-indexed signature is invalid, its body returns a borrow outside the region, or a call's region argument is not a traceable borrow. | §6, `50-borrowing.md` §8c |
| `OAK-B0114` | `typechecker.CodeResourceParameterForwarded` | A callee forwards a mode-marked resource parameter beyond its entry authority, or retains a borrowed one. | §6 |
| `OAK-B0115` | `typechecker.CodeResourceUnknownCallable` | A resource is passed through a callable whose resource contract is unknown. | §6 |
| `OAK-B0116` | `typechecker.CodeResourceCallableContractMismatch` | A function value does not carry the callable contract that its function-typed parameter requires. | §6 |
| `OAK-B0117` | `typechecker.CodeResourceResultContract` | A function body does not produce its declared result identity. | §6 |
| `OAK-B0118` | `typechecker.CodeResourceDependentResult` | The dependency of a borrowed result on its owner is violated. | §6 |
| `OAK-B0119` | `typechecker.CodeResourceSuspendedOwner` | A resource is used while a live mutable reborrow suspends it. | §6 |
| `OAK-B0120` | `typechecker.CodeResourceUnclosed` | An owned resource with terminal states leaves scope without having reached one or passed its custody on. | §6 |
| `OAK-B0121` | `typechecker.CodeResourceTypestateConstruction` | A literal of a typestate-indexed resource is built in a state that is neither initial nor entered by the enclosing transition. | §6, `112-protocols.md` §5a |
| `OAK-B0122` | `borrowchecker.CodeForeignFunctionAssumption` | The recorded assumption of `c.fn_at` and `c.msg_send`: the pointer is a function of the annotated signature. | `92-ffi.md` §2.10.3, §2.12.3 |
| `OAK-B0123` | `borrowchecker.CodeMachineRegisterAssumption` | The recorded assumption of an `unsafe` block that makes a machine register from an address (`arm64.mmio_unsafe_*`). | `96-aarch64-mmio.md` §2 |
| `OAK-B0124` | `typechecker.CodeMmioConstructionPlacement` | A machine register constructor (`arm64.mmio_unsafe_*`) stands outside an `unsafe` block. | `96-aarch64-mmio.md` §2 |
| `OAK-C0000` | `diagnostic.CodeCompilerGeneric` | Fallback of the family: a report of the build pipeline that has no code of its own yet, such as those of the assembler stitcher and the native backend. | §2 |
| `OAK-C0101` | `compiler.CodeCodecLayout` | The layout report of a derived Binary codec; information, never a rejection. | `71-codecs.md` §22 |
| `OAK-C0201` | `compiler.CodeEntryPointMissing` | The root package of an executable declares no function `main`. | `90-backend.md` §3a |
| `OAK-C0202` | `compiler.CodeEntryPointSignature` | `main` takes parameters or type parameters, or binds a C symbol instead of having an Oak body. | `90-backend.md` §3a |
| `OAK-C0203` | `compiler.CodeEntryPointResult` | The result of `main` is not a type the entry code returns as the exit status. | `90-backend.md` §3a |
| `OAK-C0301` | `compiler.CodeMatchShapeNotLowered` | A match arm binds a name under a nested variant pattern, which the code generator does not lower yet. | `90-backend.md` §5a |
| `OAK-C0302` | `typechecker.CodeUnitBinding` | A value of type `()`, or an array of it, where a compiled lane would need storage for it: a binding, a parameter, the value a match inspects, an argument made by a conditional of blocks or by a match. | `90-backend.md` §5b, `20-types.md` §3.2 |
| `OAK-C0303` | `compiler.CodeBodyTypeNotLowered` | A type is declared inside a body and the program names it: a declaration the compiled lanes have no place for. | `90-backend.md` §5b |
| `OAK-C0304` | `typechecker.CodeMethodNotLowered` | A method the compiled lanes have no function for: its receiver type is not the name of a declared type, it declares a type parameter, or a body declares it and a call names it. | `90-backend.md` §5b, §13 |
| `OAK-C0305` | `compiler.CodeWasmNotLowered` | A program the checker accepts has a form the `core/wasm32` lane does not lower. The diagnostic carries the lane's words and stands at the form, at the clause of a call in generated code, at the declaration the lane was lowering, or at the file alone for a refusal about the module as a whole. Its evidence is the test of the lane's door over the regression corpus, `TestWasmRefusalsOfTheCorpusCarryACodeAndAPlace` (`compiler/wasm_refusal_test.go`): the diagnostic corpus compiles through `EmitC`, which never reaches the lane. | `91-wasm.md` §2 |
| `OAK-C0401` | `compiler.CodeMissingDefinition` | A function is declared without a definition and no asm unit provides its body. | `94-assembler.md` §2 |
| `OAK-C0501` | `outpath.CodeOutputOverInput` | A path that a command would write, replace or remove is one of the files the command reads, or a directory that holds one. | `115-tooling.md` §1b |
| `OAK-D0101` | `discipline.CodeStackRecursion` | A call cycle consumes stack frames without a static bound. | `85-discipline.md` §2 |
| `OAK-D0102` | `discipline.CodeTailRecursionObligation` | The recorded obligation of a tail-only cycle that the backend does not lower to a loop yet. | `85-discipline.md` §2 |
| `OAK-D0103` | `discipline.CodeUnboundedLoop` | The recorded obligation of a loop without a statically evident bound. | `85-discipline.md` §3 |
| `OAK-D0104` | `reserved` | Planned: a result that is neither used nor discarded. | `85-discipline.md` §6 |
| `OAK-E0000` | `diagnostic.CodeEffectGeneric` | Fallback of the family; nothing prints it. | §2 |
| `OAK-E0101` | `compiler.CodeEffectForbidden` | A forbidden effect is reachable from the function that forbids it. | `60-effects-allocation.md` §2 |
| `OAK-E0102` | `compiler.CodeEffectContradiction` | A function declares an effect that it also forbids. | `60-effects-allocation.md` §2 |
| `OAK-E0103` | `compiler.CodeEffectUnknown` | A forbidding function reaches code whose effects the compiler cannot know. | `60-effects-allocation.md` §2 |
| `OAK-E0104` | `compiler.CodeSteadyAllocation` | A steady-state entry point reaches an allocation, or code whose effects cannot be known. | `85-discipline.md` §4 |
| `OAK-E0105` | `compiler.CodeEffectRow` | A function value does not fit the effect row of the function type it is passed or bound to. | `60-effects-allocation.md` §2a |
| `OAK-E0106` | `compiler.CodeEffectUndeclared` | A `forbids` clause or an effect row names an effect that nothing in the build declares. | `60-effects-allocation.md` §2c |
| `OAK-E0107` | `compiler.CodeEffectBody` | A function with an Oak body reaches an effect that its `effects` clause omits. | `60-effects-allocation.md` §2 |
| `OAK-F0101` | `typechecker.CodeExternSignatureNotC` | The signature of an extern binding names a type that does not cross the C boundary. | `92-ffi.md` §2.3 |
| `OAK-F0102` | `typechecker.CodeExternSymbolInvalid` | An extern symbol is not a C identifier. | `92-ffi.md` §2.3 |
| `OAK-F0103` | `typechecker.CodeExternOutsideDefinition` | `c.extern` anywhere but as the whole definition of a declaration, or a boundary argument form anywhere but as an extern argument. | `92-ffi.md` §2.3, §2.5 |
| `OAK-F0104` | `typechecker.CodeSpanElementNotABI` | The element type of a boundary span or of an inbound buffer has no single meaning on both sides of the C boundary. | `92-ffi.md` §2.5.1 |
| `OAK-F0105` | `typechecker.CodeSpanParameterPair` | `c.span_of` or `c.span_mut_of` does not line up with a `c.Ptr, c.Size` parameter pair. | `92-ffi.md` §2.5.1 |
| `OAK-F0106` | `typechecker.CodeCStringNotLiteral` | `c.String` over anything but a string literal. | `92-ffi.md` §2.5.3 |
| `OAK-F0107` | `typechecker.CodeForeignBorrowPlacement` | The placement rule of the `c` forms that take foreign memory or a foreign function pointer on trust: `c.borrow`, `c.borrow_mut`, `c.borrow_string`, `c.own` or `c.fn_at` outside an `unsafe` block, or not as the initializer of a named binding. | `92-ffi.md` §2.7.3, §2.8, §2.10.1 |
| `OAK-F0108` | `typechecker.CodeExportSymbolConflict` | Two C ABI exports would share one symbol. | `92-ffi.md` §2.9.3 |
| `OAK-F0109` | `typechecker.CodeExportInvalid` | An `export` whose symbol is not a C identifier, or whose function has no single C ABI shape. | `92-ffi.md` §2.9.3 |
| `OAK-F0110` | `typechecker.CodeCStringArgument` | A `c.cstr` argument that does not stand for a `c.String` parameter, whose operand is not a named `[]u8` view or a string literal, or whose literal is not NUL-terminated. | `92-ffi.md` §2.5.3 |
| `OAK-F0111` | `typechecker.CodeArgvArgument` | A `c.argv_of` argument that does not stand for a `c.Ptr` parameter, or whose operands are not a named `[]u8` view and a named `[*]c.Ptr` span. | `92-ffi.md` §2.5.6 |
| `OAK-F0112` | `typechecker.CodeOutArgument` | A `c.out` argument that does not stand for a `c.Ptr` parameter, or whose operand is not a local binding of a boundary type. | `92-ffi.md` §2.5.7 |
| `OAK-F0113` | `typechecker.CodeForeignFunctionType` | A `c.Fn` type or a `c.fn_at` outside the one form that admits them, or a `c.Fn` signature that is not made of boundary types. | `92-ffi.md` §2.10.1 |
| `OAK-F0114` | `typechecker.CodeTargetConstant` | A `c.const` that is not the initializer of a top-level binding of a `c.*` scalar type, or whose identifier or header is malformed. | `92-ffi.md` §2.11.1 |
| `OAK-F0115` | `typechecker.CodeMessageSend` | A `c.msg_send` whose bracket is not a boundary function type, that stands outside an `unsafe` block, or that is not the callee of a call. | `92-ffi.md` §2.12.1 |
| `OAK-F0116` | `typechecker.CodeExternCustody` | An extern binding moves a `Buffer` without the shape of a custody transition. | `92-ffi.md` §2.8.5 |
| `OAK-F0117` | `typechecker.CodeExternVariadic` | An extern binding of a variadic C function that no call can make correctly: its parameters are not exactly the function's fixed ones, or the function needs a variable argument on every call. | `92-ffi.md` §2.3 |
| `OAK-I0000` | `diagnostic.CodeInternalGeneric` | Fallback of the family: an invariant failure that a phase detects and reports as a diagnostic. | §13 |
| `OAK-I0001` | `diagnostic.CodeInternalPanic` | A compiler panic, reported at a command boundary. | §13.1 |
| `OAK-K0101` | `compiler.CodeKernelSubset` | A kernel, or a function it reaches, is outside the kernel subset. | `56-kernels.md` §2 |
| `OAK-K0102` | `compiler.CodeKernelLoop` | A kernel reaches a loop without a statically evident bound. | `56-kernels.md` §2 |
| `OAK-K0103` | `compiler.CodeKernelEffect` | A kernel reaches an effect, or code whose effects the compiler cannot know. | `56-kernels.md` §2 |
| `OAK-K0104` | `compiler.CodeKernelIndependence` | A span access of a kernel cannot be proved disjoint across grid positions. | `56-kernels.md` §6 |
| `OAK-M0101` | `compiler.CodeImportPathInvalid` | An import path is outside the grammar of import paths. | `83-modules.md` §3.1 |
| `OAK-M0102` | `compiler.CodeImportUnresolvable` | An import path names no package the build can see. | `83-modules.md` §8 |
| `OAK-M0103` | `compiler.CodePackageClause` | A package clause is missing, invalid, at odds with another file of the directory, or not the directory's import-path segment; or a type, an interface or a tag schema is declared under a name the package has already declared, in a directory, a session or a file given alone. | `83-modules.md` §2 |
| `OAK-M0104` | `compiler.CodeImportCycle` | The package graph has an import cycle. | `83-modules.md` §5 |
| `OAK-M0105` | `compiler.CodeNoSuchMember` | `alias.name` where the package declares no such name. | `83-modules.md` §6.1 |
| `OAK-M0106` | `compiler.CodeMemberNotExported` | `alias.name` where the declaration is not `pub`. | `83-modules.md` §6.1 |
| `OAK-M0107` | `compiler.CodeImportAlias` | An import alias is misused: used as a value, redeclared, bound to two paths, colliding with a declaration, or unused. | `83-modules.md` §3.3 |
| `OAK-M0108` | `compiler.CodeReservedIdentifier` | An identifier contains `__` or ends in a native vector-ABI suffix; both are reserved. | `83-modules.md` §7 |
| `OAK-M0109` | `compiler.CodeSignatureMismatch` | A sealed import whose package lacks a signature member of the demanded kind, or an access through it to a member outside the signature. | `83-modules.md` §6.3 |
| `OAK-M0110` | `typechecker.CodeOpaqueProjection` | A `pub(opaque)` type is constructed, destructured, matched or read outside its package. | `83-modules.md` §6.2 |
| `OAK-M0111` | `compiler.CodeImportPlacement` | `import(...)` anywhere but a top-level import statement or binding initializer, or an import after a declaration. | `83-modules.md` §3.2 |
| `OAK-M0112` | `compiler.CodeManifest` | `oak.mod` is unreadable or malformed, a dependency module cannot be located, or a module's manifest disagrees with the path it is required under. | `83-modules.md` §4.1 |
| `OAK-M0113` | `typechecker.CodeSignatureType` | A member of a sealed import has another type than the signature promises. | `83-modules.md` §6.3 |
| `OAK-M0114` | `compiler.CodeMethodOrphan` | A method is declared outside the package of its receiver type. | `83-modules.md` §6.5 |
| `OAK-M0115` | `compiler.CodeOpenCollision` | An `open import` binds a name that is already bound. | `83-modules.md` §3.2 |
| `OAK-M0116` | `compiler.CodeNestedModule` | A nested module is ill-formed: an invalid or reserved name (that of a compiler-known library is reserved), a name declared twice, or one a subdirectory package also claims. | `83-modules.md` §3.5 |
| `OAK-M0117` | `compiler.CodeUnqualifiedMember` | A name is used unqualified that is in scope only as a member of an imported package. | `83-modules.md` §3.4 |
| `OAK-M0118` | `compiler.CodeSugarImport` | Library sugar (a fluent builder call, a derived codec, a typed text literal) resolves to a member of a standard library package that the program does not import. | `83-modules.md` §9 |
| `OAK-M0119` | `compiler.CodeBareSource` | A source that is compiled without the package loader imports a package by path or declares a nested module: the files of a package without a package clause that `oak test` and `oak prove` join into one source, and the one file of `oak prove --certify`, `--synthesize` and `--solver self`. A file given to a command by itself is loaded as a package and may hold both. | `83-modules.md` §2 |
| `OAK-M0201` | `compiler.CodeDeriveUnknown` | `derive.<kind>` for a kind the compiler does not implement. | `83-modules.md` §6.6 |
| `OAK-M0202` | `compiler.CodeDeriveSignature` | The signature of a derived declaration does not match its kind. | `83-modules.md` §6.6 |
| `OAK-M0203` | `compiler.CodeDeriveUnsupported` | A derivation over a type the generator cannot traverse. | `83-modules.md` §6.6 |
| `OAK-M0204` | `compiler.CodeDeriveOrphan` | A derivation outside the package that declares the type. | `83-modules.md` §6.6 |
| `OAK-M0301` | `compiler.CodeProtocolShape` | A protocol declaration does not describe a machine, or a `via` clause or a typestate-indexed resource of one is ill-formed. | `112-protocols.md` §1, §5 |
| `OAK-M0302` | `compiler.CodeGenericPackageArgument` | An argument of a generic package does not resolve to a type or a constant. | `83-modules.md` §6.7 |
| `OAK-M0303` | `typechecker.CodeParameterConstraint` | An argument of a generic package does not satisfy the declared constraint of its parameter. | `83-modules.md` §6.7 |
| `OAK-M0304` | `compiler.CodeLiteralsShape` | A `literals` declaration does not describe a scannable set. | `113-literals.md` §1 |
| `OAK-M0305` | `compiler.CodeGenericPackageArity` | A generic package is imported without arguments or with the wrong number of them, a package that is not generic is imported with arguments, or a generic package is the root of a build. | `83-modules.md` §6.7 |
| `OAK-M0401` | `compiler.CodeTryShape` | A `try` that the lowering cannot give a meaning. | `10-syntax.md` §2d |
| `OAK-M0402` | `typechecker.CodeTryType` | A `try` whose function's result, or whose operand, is no type the `try` propagates through. | `10-syntax.md` §2d |
| `OAK-P0000` | `diagnostic.CodeParserGeneric` | Fallback of the family: a syntax error from a parser site that has no code of its own yet. | §2 |
| `OAK-P1001` | `parser.CodeUnexpectedToken` | The grammar requires a different token next. | §2 |
| `OAK-P1002` | `parser.CodeExpectedExpression` | An expression is required and none begins here. | §2 |
| `OAK-P1003` | `parser.CodeStrayToken` | A token cannot begin a statement, such as one closing brace too many. | §2 |
| `OAK-P1004` | `parser.CodeUnclosedBlock` | A block is still open at the end of the input. | §2 |
| `OAK-P1005` | `parser.CodeMalformedToken` | The scanner could not form a token. | §2 |
| `OAK-P1006` | `parser.CodeMalformedNumber` | A numeric literal does not parse or is out of range. | §2 |
| `OAK-P1007` | `parser.CodeTopLevelStatement` | A statement stands at the top level of a source file. | §2, `83-modules.md` §2 |
| `OAK-P1008` | `parser.CodeNestingLimit` | A construct is nested deeper than the parser's limit, or more stands in a row than its limits on a row allow; the limits are the implementation's, and the parser stops there. | §2, `10-syntax.md` §15 |
| `OAK-P1009` | `retired` | Never printed. It was held for the parser's limit on the number of syntax errors of a file, whose line is a note on the last error and has no code. | §2, `10-syntax.md` §15 |
| `OAK-P1010` | `parser.CodeExpectedType` | A type is required and none begins here. | §2 |
| `OAK-P1011` | `parser.CodeReturnRule` | A `return` that the rules of early return refuse: outside a function body, with a value in a unit function or without one in a valued function, or with a value from inside a loop or a quantified iteration of a function whose return type is not annotated. | §2, `10-syntax.md` §2e |
| `OAK-P1012` | `parser.CodeConditionalThirdArm` | A bare arm separator follows the two arms of a Bool conditional, where it would begin a third. | §2, `10-syntax.md` §3b |
| `OAK-R0000` | `diagnostic.CodeReprGeneric` | Fallback of the family; nothing prints it. | §2 |
| `OAK-R0301` | `compiler.CodeLayoutClaim` | The declared layout claim of a record does not hold. | `40-records.md` §6a |
| `OAK-R0302` | `compiler.CodeStaticAssert` | A `static_assert` is false, or cannot be evaluated at compile time. | `40-records.md` §6b |
| `OAK-R0303` | `compiler.CodeLayoutQuery` | A layout builtin, outside a claim, asks about a type that the layout model cannot place. | `40-records.md` §6b |
| `OAK-R0304` | `compiler.CodePackedBorrow` | A view or span is taken over an array of a packed record that the record's layout does not align for the array's elements. | `40-records.md` §6a, §13 |
| `OAK-R0305` | `compiler.CodeRecordLayout` | A declared record, or an instantiation of a record template, has a field with no established placement, so the code generators cannot lay it out. | `40-records.md` §6 |
| `OAK-R0306` | `compiler.CodeTypeSize` | A type the program lays out is larger than the largest type the compiled lanes lay out for the target. | `90-backend.md` §6b |
| `OAK-R0307` | `compiler.CodeArrayLength` | `len`, a view, a span or a slice takes the length of an owned array of more elements than the `u32` a compiled lane holds a length in. | `90-backend.md` §6d |
| `OAK-R0401` | `compiler.CodeSectionSpelling` | The section name of a static is not spelled for the object format of the target. | `65-machine-memory.md`, "Placement of statics" |
| `OAK-R0402` | `compiler.CodeAtomicExtension` | An atomic cell in a build for a RISC-V processor that does not have the A extension. | `69-riscv-memory-refinement.md` §3 |
| `OAK-S0000` | `diagnostic.CodeSourceGeneric` | Fallback of the family; nothing prints it. | §2 |
| `OAK-S0401` | `typechecker.CodeScalableLocality` | A scalable vector or an active extent is not block-local: it is a record field, a global, a parameter, a result or an array element. | `93-simd.md` §4 |
| `OAK-S0501` | `compiler.CodeSourceEncoding` | A source file is not valid UTF-8. | `70-strings.md` §8 |
| `OAK-T0000` | `diagnostic.CodeTypeGeneric` | Fallback of the family: a type error that has no code of its own yet. | §2 |
| `OAK-T0101` | `typechecker.CodeConstraintRequirementMissing` | A generic constraint refers to a requirement that nothing declares. | `20-types.md` §8 |
| `OAK-T0102` | `typechecker.CodeConstraintRequirementInvalid` | A generic constraint names something that is neither a record shape nor an interface. | `20-types.md` §8 |
| `OAK-T0103` | `typechecker.CodeConstraintInferenceFailed` | A type argument that a constraint requires cannot be inferred. | `20-types.md` §11.2 |
| `OAK-T0104` | `typechecker.CodeConstraintUnsatisfied` | An inferred type argument does not satisfy its constraint. | `20-types.md` §11.2 |
| `OAK-T0201` | `typechecker.CodeMatchNonExhaustive` | A match does not cover every case. | `35-pattern-analysis.md` §10 |
| `OAK-T0202` | `typechecker.CodeMatchRedundantArm` | A match arm is covered by the arms before it. | `35-pattern-analysis.md` §10 |
| `OAK-T0203` | `typechecker.CodeMatchImpossibleArm` | A match arm that a refinement makes impossible or unreachable. | `35-pattern-analysis.md` §10 |
| `OAK-T0301` | `typechecker.CodeGADTResultInvalid` | A constructor result does not name the enclosing ADT with the declared number of indices. | §5, `30-adts-patterns.md` §9 |
| `OAK-T0302` | `typechecker.CodeGADTResultMismatch` | The result equations of a constructor cannot inhabit the expected indexed ADT application. | §5 |
| `OAK-T0303` | `typechecker.CodeZeroExcludedVariant` | Storage declared without a value would hold a variant its type excludes: the first variant of an instance of an indexed ADT whose result does not inhabit that instance. | §5, `30-adts-patterns.md` §9 |
| `OAK-T0304` | `typechecker.CodeIndexedPayloadLayout` | For the compiled lanes: an instance of an indexed ADT has a variant whose payload is one type by the equations of its result and another in the instance's layout, and a compiled lane lays out one. Since an instance is laid out by its results, that is a payload that names a parameter the result does not bind. | §5, `90-backend.md` §5b |
| `OAK-T0401` | `typechecker.CodeClosureCaptureStorage` | A function literal captures a local in a shape that has no justified storage. For the compiled lanes: a function declared inside a body reads a binding of the function around it, or a literal reads such a binding that holds a function value. | `60-effects-allocation.md` §11, `90-backend.md` §5b |
| `OAK-T0501` | `typechecker.CodeGlobalInitializerNotConstant` | A top-level initializer is not a compile-time constant: an error for the compiled lanes, which run no initializer at load, and a warning of a check that generates no code. For the compiled lanes also: a top-level binding without a written type whose type they have no width for, `k := 42`, and a constant initializer that has no value, `q: u32 = u32(7) / zero` with `zero: u32 = 0` (`90-backend.md` §5b, §6a). | `60-effects-allocation.md` §10a, `90-backend.md` §5b |
| `OAK-T0502` | `typechecker.CodeMeasuredConstant` | A measured constant is malformed: a range that is not an integer type's, a pinned value outside it, or an assignment to it. | `60-effects-allocation.md` §10b |
| `OAK-T0601` | `typechecker.CodeEqualityUndefined` | `==` or `!=` on a type without an equality. | `30-adts-patterns.md` §14.1 |
| `OAK-T0602` | `typechecker.CodeRefinementShape` | A refinement declaration is outside the shape: a base that is not a machine integer, or a predicate that is not `Bool`. | `20-types.md` §12 |
| `OAK-T0603` | `typechecker.CodeRefinementLiteral` | An integer literal stands where a refined type is expected and the predicate is not proven of it. | `20-types.md` §12 |
| `OAK-T0604` | `typechecker.CodeRefinementStorage` | A refinement names storage that a form fills at the base type. | `20-types.md` §12 |
| `OAK-T0605` | `typechecker.CodeAssertOperands` | The operands of `assert_eq` or `assert_ne` are not two values of one fixed-width integer, float or `Bool` type. | `85-discipline.md` §5 |
| `OAK-T0701` | `typechecker.CodeGuardWrap` | Unsigned arithmetic inside an ordering comparison wraps before the guard sees it; information, never a rejection. | `85-discipline.md` §6a |
| `OAK-T0801` | `typechecker.CodeCallableInitializer` | Storage that holds a function value has no initializer; there is no callable zero value. | `60-effects-allocation.md` §10a |
| `OAK-T0901` | `typechecker.CodeNotValueType` | A type that has no runtime representation is written as the type of a value. | `20-types.md` §3.2, `90-backend.md` §5b |
| `OAK-T0902` | `typechecker.CodeRecursiveValueType` | A type stores itself by value, directly or through the types it stores, and so has no finite size. For the compiled lanes: a type declared as its own name (`90-backend.md` §5). | `40-records.md` §13a |
| `OAK-T1001` | `typechecker.CodeUndefinedName` | A name has no binding in scope. For the compiled lanes: the name of a type where a value is evaluated or assigned. | §2, `90-backend.md` §5b |
| `OAK-T1002` | `typechecker.CodeUnknownType` | A type position names no type. For the compiled lanes: the name of a value where a type is written. | §2, `90-backend.md` §5b |
| `OAK-T1003` | `typechecker.CodeRedeclared` | A binding repeats a name already in scope. | §2 |
| `OAK-T1004` | `typechecker.CodeTypeArguments` | A type is applied to arguments that its declaration does not take. | §2, `20-types.md` §11.0a, `90-backend.md` §5b |
| `OAK-T1005` | `typechecker.CodeUndeterminedTypeParameter` | A type parameter of an inferred type is not determined: a generic sum type that a binding, a match or a statement takes without its arguments, which is a restriction of the compiled lanes; or a generic function named as a value where no position gives it a function type, which no lane has an instance for; or a field accessor where no position gives it a function type, in a binding inferred from it alone for every command, and elsewhere for the compiled lanes. | `90-backend.md` §5b, `30-adts-patterns.md` §2, `20-types.md` §11.2, `10-syntax.md` §12 |
| `OAK-T1006` | `typechecker.CodeConstParameterNotTaken` | A const parameter on a declaration that does not take one: a sum type's. The compiled lanes refuse the declaration, and every command refuses an application that gives the parameter an argument. | `20-types.md` §11.0, `90-backend.md` §5b |
| `OAK-T1007` | `typechecker.CodeNotSpecialized` | A generic function has no specialization for a call, for a reason that is specialization's and not the function's: the same function written at the type is not refused for it. The declaration or the body holds something the copy of a specialization does not carry (a function declared inside the body, a binding with the name of a type parameter, a function literal's capture of a binding declared with a type parameter, a type parameter where the syntax holds a type by one name and the argument is an application), or the call gives a type argument no specialization is named by (an array, a view, a span, a function type, a record shape no declaration names). The same code refuses an import of a generic package for what the copy of an instance cannot keep: a parameter of the package written as a callee, or as a type argument in brackets after a callee, inside the scope of a value that a function of the package binds under the parameter's spelling. | `20-types.md` §11.2, `83-modules.md` §6.7 |
| `OAK-T1008` | `typechecker.CodeMarkerOnGeneric` | A generic function declares what no specialization carries: a `(kernel)` marker, a `dispatch` clause or a `laws` clause. Or a `dispatch` clause names a generic function as a realization. | `20-types.md` §11.2, `56-kernels.md` §1, `93-simd.md` §6, `10-syntax.md` §14a |
| `OAK-T1101` | `typechecker.CodeTypeMismatch` | The type of a value is not the type its position requires. | §2 |
| `OAK-T1102` | `typechecker.CodeConditionNotBool` | A condition is not `Bool`. | §2 |
| `OAK-T1103` | `typechecker.CodeOperandTypes` | The operands of an operator are outside its domain. | §2 |
| `OAK-T1104` | `typechecker.CodeNotIndexable` | A value is indexed or sliced, or a field of it is named, and its type has neither elements nor fields. For the compiled lanes: a method named in brackets after a value of a sum type (`90-backend.md` §5b). | §2 |
| `OAK-T1105` | `typechecker.CodeConversion` | A conversion between numeric types is not one that its form performs. For the compiled lanes: a builtin constructor they have no lowering for (`90-backend.md` §5b). | §2, `20-types.md` §11.1, §11.3.4 |
| `OAK-T1106` | `typechecker.CodeStoreIntoValue` | For the compiled lanes: a store whose place is not rooted in a name and crosses no span, so that it reaches no binding. | §2, `90-backend.md` §5b, §8 |
| `OAK-T1107` | `typechecker.CodeCheckedResult` | A checked form stands where the type the program calls `Result` lacks the variant `Ok` or `Err`, or the type it calls `Overflow` its variant `Overflow`. | §2, `20-types.md` §11.1 |
| `OAK-T1201` | `typechecker.CodeArgumentCount` | A call passes the wrong number of arguments. | §2 |
| `OAK-T1202` | `typechecker.CodeNotCallable` | The callee of a call is not a function. | §2 |
| `OAK-T1301` | `typechecker.CodeUnknownField` | A field access or a literal names a field the record lacks. | §2 |
| `OAK-T1302` | `typechecker.CodeMissingField` | A record literal omits a required field. | §2 |
| `OAK-T1401` | `typechecker.CodeUnknownVariant` | A variant that the ADT does not declare. | §2 |
| `OAK-T1402` | `typechecker.CodeVariantPayload` | A payload given to a bare variant, or missing from one that needs it. | §2 |
| `OAK-T1501` | `typechecker.CodeLiteralRange` | A literal lies outside the range of its type. | §2 |
| `OAK-T1502` | `typechecker.CodeArrayLength` | The element count of an array literal differs from the length of its type. | §2 |
| `OAK-T1503` | `typechecker.CodeShiftCountRange` | A constant shift count is at or beyond the width of the operand. | §2 |
| `OAK-T1601` | `typechecker.CodeBreakOutsideLoop` | A `break` stands outside a loop body. | §2, `85-discipline.md` §3a |
| `OAK-V0001` | `typechecker.CodeTheoremShape` | A theorem declaration is outside the statable shape. | `125-verification.md` §2 |
| `OAK-V0101` | `prove.CodeTheoremRefuted` | A theorem or protocol property is refuted by a counterexample. | `125-verification.md` §2 |
| `OAK-V0102` | `prove.CodeTheoremOpen` | A theorem or protocol property could not be decided within the proof ladder. | `125-verification.md` §2 |

### 2.2 Taking a new code

Three codes once had two meanings each (`## Changes`): each of two changes
took "the next free number" from its own copy of the source, and the two
merged without a textual conflict. The rule that prevents it:

1. **The number is the next one.** A new diagnostic of a subject that has
   a block takes the number after the last row of that block, `reserved`
   and `retired` rows included. A new subject takes the block after the
   last one of its family and starts at `01`. The numbers of a block run
   from `01` without a gap, so there is one number a change can take.
2. **The row comes with the constant.** The change that adds the constant
   adds its row to the table of section 2.1, at its place in the order of
   the codes. Two changes that take one number then add a line at the same
   place of one file: the second to merge has a conflict to resolve, and
   takes the number after. If the two merge all the same, the test fails
   on the tree that holds both.
3. **One definition.** A code is written once in Go, as the value of its
   constant. A package that needs a code another package defines refers to
   that constant (`borrowchecker.CodeResourceUsedAfterConsume` is
   `typechecker.CodeResourceUsedAfterConsume`), and no message spells a
   code.
4. **A number that is spoken for has a row.** A change in review whose
   number other work must not take is given a `reserved` row that names
   it, and replaces that row with its own when it lands. A code the
   specification plans is `reserved` in the same way.
5. **A code keeps its meaning.** A diagnostic whose condition becomes
   another one takes a new code. A code the compiler stops printing keeps
   its row, as `retired`. A change of a code's number, or of the code a
   diagnostic prints, is listed under `## Changes`.
6. **A new diagnostic has a code.** A diagnostic built without one
   (`diagnostic.NewDiagnostic` and its relatives) prints the fallback of
   the family of its source. Only the packages that
   `diagnostic/registry_test.go` lists for a fallback, each with its
   reason, may print it, and that list is there to shrink. It shrinks by
   lowering the number of sites that `diagnostic/fallback_sites_test.go`
   records for a package and holds the package's count to, until a package
   at zero leaves the list.

The test holds one tree to this rule. Two changes that are both still open
are held apart by the table, as item 2 describes, and by a `reserved` row
where one of them is known to the other.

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
packed record (`OAK-R0304`), with its notes and its help line, the
record without a layout (`OAK-R0305`), the type over the size limit
(`OAK-R0306`) and the length a lane does not hold (`OAK-R0307`) take it:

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

Every other message of a check takes it in one place. The phases after
the checker read a program in which each instance has become a declaration
under its symbol, and a message that names what they found there carried
the symbol: `loop in spin_u64 has no statically evident bound`, `hot ->
gmid_u32 -> sys`, `expected Tagged_A, got Tagged_B`. For an instance of
another package's declaration the symbol was worse than unreadable:
`sort__sort_uspan_u64` is also the internal name that a member
`sort_span_64` of `sort` would have, so the renderer printed a function
that does not exist, `loop in sort.sort_span_64`. A check finishes its
diagnostics with the checker's record of its instances
(`compiler/diagnostic_names.go`): at each gate, and once more when the
check returns, the symbol of an instance is replaced, wherever it stands
as a whole name in a title, a label or a note, by the application the
source writes:

```text
warning[OAK-D0103]: <stdlib>/sort.oak:27:3: loop in sort.sort_insertion[u64] has no statically evident bound
error[OAK-E0101]: 5:24: hot forbids Os.Syscall, which sys performs: hot -> gmid[u32] -> sys
error[OAK-T1101]: 9:10: [type error] argument 1: expected Tagged[A], got Tagged[B]
```

Two things are left as they are. A symbol that the program itself spells
(a local named `Box_u8` beside `Box[u8]`, or the undeclared type name of
the pair above) is the program's name wherever it is printed, because no
text tells the two uses apart. And the reports of the assembler stitcher
and of the native backend name the units they emit by the symbols the
object file has.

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
symbol, `__oak_spec__Idx__Thread__`, is not printed. The customary symbol
of an instance of another package's generic declaration
(`sort__sort_upartition_Key` for `sort.sort_partition` at `Key`) decodes
only with the checker's record of its instances, and a check spells it
from that record, as it spells every instance (above).

The decoder reads a text, and a text does not say who wrote a name in it.
Three things a diagnostic prints are the program's, read like internal
names, and are printed as they are:

- **The place.** The file is a name of the file system, and a file or a
  directory may be called `a__b`. A renderer decodes the texts of a
  diagnostic, its title, its labels, its notes and its help, and never
  its place (`diagnostic.Diagnostic.Rendered`). The decoder used to be
  run over the whole rendered line, so every diagnostic of the file
  `a__b.oak` named `a.b.oak`, a file that does not exist.
- **A name the diagnostic quotes because the program may not write it.**
  The identifier that `OAK-M0108` refuses holds the sequence by
  definition, and `utf8__valid` is also the internal name of `valid` of
  `utf8`: the diagnostic said `identifier "utf8.valid" contains the
  reserved sequence .`. The same holds for an import path outside the
  grammar (`OAK-M0101`) and for a name that is no package name, of a
  nested module (`OAK-M0116`) and of a package clause (`OAK-M0103`). Such
  a diagnostic says that its texts are the program's
  (`Diagnostic.AsWritten`), and no renderer decodes them.
- **A word with nothing before the separator, or nothing after it.** A
  package has a path and a member has a name, so `__` alone, a C symbol
  `__error` and a section `__DATA` are no internal names.

```text
error[OAK-M0108]: utf8__valid.oak:1:1: identifier "utf8__valid" contains the reserved sequence __
```

A copy of a helper that the source inliner put into a caller holds names
of the expansion's (`__inl<N>_…`, `90-backend.md` §12). A diagnostic about
the copy spells a local of the helper by the helper's own name for it, and
the temporary of an argument or of a result, which the program did not
name, by what it holds (`argument 1 of an inlined call`); a check finishes
them with the instances (`compiler/diagnostic_names.go`). The same holds
for a binding that the lowering of early returns spelled apart
(`return__binding_<n>`, `10-syntax.md` §2e): the diagnostic that refuses
it for repeating a name names it as the program wrote it.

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
  indexed ADT application;
- `OAK-T0303` — storage declared without a value would hold a variant its
  type excludes;
- `OAK-T0304` — for the compiled lanes, an instance lays a variant out with
  another payload type than the equations of its result give: a payload
  that names a parameter the result does not bind.

`OAK-T0302` should name the constructor, its declared result, and the expected
application without exposing internal unification variables.

`OAK-T0303` is at the declaration. It names the binding, the instance, the
variant the zero value would be and, when the instance is inside the
binding's type, the way to it (`b.e`, `a[]`, `h::Has`), and says to write an
initializer; a note gives the rule that makes the zero value that variant
(`30-adts-patterns.md` §2) and the variant's declared result, and the help
line lists the variants the instance has. It is an error of the language,
for every command: the interpreter builds the same zero value.

A binding of the package is told to be declared in a function, and not to
write an initializer: a variant of a sum type is no constant initializer
for the compiled lanes (`OAK-T0501`), so that advice sent the program from
one refusal to the other, and the advice of `OAK-T0501`, to give the
binding its value at the top of `main`, sent it back. Both refusals of
such a binding name the other, say that the compiled lanes have no
top-level declaration of its type, and give the same two things to write
(`30-adts-patterns.md` §9.2). `OAK-T0501` at a binding whose type has its
zero value reads as it did.

`OAK-T0304` is where the program first writes the instance. It names the
instance, the variant, both payload types and where each comes from, and
a note names the parameter the result of the variant does not bind. It is
a restriction of the compiled lanes (`90-backend.md` §5b), so a program
whose only errors are of this kind fails the `values` phase, and `oak
prove` and a session run it.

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

A borrow written directly as an argument has no name in the program, and
the checker keeps its loan under a name of its own, made of the argument's
index and the address of the call. That name is not printed, and no
diagnostic carries it: the payload of a recorded assumption
(`borrowchecker.UnsafeAssumptionData`) names the borrow as the message
does. A conflict
names the argument by its position, as it names the value a `match`
inspects `(matched value)`:

```text
error[OAK-B0105]: 11:48: writable span "(argument 2)" cannot be created while "data" has read-only views
```

A binding that borrows from one of several sources, `v: []u8 = flag ?
view(&a) | view(&b)`, holds a loan of each, which the checker also keeps
under names of its own. A conflict with one of them names the binding,
which is the view the program has: `read-only view "v" is still active`.

The checker's diagnostics leave it in one place, which writes the name
this way in every title, label and note (`borrowchecker/diagnostics.go`),
so no reporting site can print the checker's name, and with it an address
that differs from one run to the next (section 11).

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

The checker keeps a record of the expressions that did not check
(`typechecker/failed.go`): an expression has failed when it has no type
and either reported an error or holds an expression that failed, and a
block has failed when the expression that is its value has. What depends
on a failed expression has nothing to hold it to, and does not report the
cause again in its own words:

- a form that knows its callee and refuses the call (a conversion, a
  narrowing, a checked arithmetic function) is the call's meaning, and the
  callee is not then looked up as a function;
- a function or a function literal whose body failed is not told that its
  body yields `()`;
- a declaration that is refused still introduces its name, with the type
  it declares, so a use of the name is checked against that type.

`i32(s.n)` for a `u32` field is the one error `cannot widen u32 to i32`.
It was followed by `undefined variable: i32` and by `function main:
expected return type i32, got ()`. An error that has a cause of its own is
still reported: a body with no value at all, a value of the wrong type
beside an unrelated mistake.

A generic function is one text. Every phase after the parser walks its
specializations (`20-types.md` §11.2) and meets a line of the template once
in each, and what is wrong with that line is one diagnostic however often
the function is instantiated. Two diagnostics that agree in severity, code,
file, range, message, labels, notes, help and data are one: the gate of
every phase applies this to what the phase found, and the semantic model to
the list a command prints for a program it accepts
(`compiler/diagnostic_once.go`). A diagnostic that depends on the
specialization says which one it is about (`static_assert in claim[u8]
failed`) and is reported for each. A diagnostic without a position names no
text and is never taken for another.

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
`main` (`OAK-C0201`), which names the file. `compiler/diagnostic_hygiene_test.go`
holds every error of the diagnostic corpus to this, apart from the codes it
lists with their reason. `compiler/diagnostic_places_test.go` holds the
refusals of the regression corpus, each case compiled as `oak vet` reads
it, to a file, a line, a column and a code that is not the fallback of a
family (§2.1), apart from the cases it lists with their reason.

A check that has no syntax in hand still names a place. The type checker's
checks on types (the merge of an intersection's fields, a constraint looked
up by name) and an invariant of the borrow checker's own state are reported
at the statement or expression being checked (`typechecker/placed.go`,
`borrowchecker.reportBorrow`); a check of a builtin borrow form is reported
at the call, or at the argument it names:

```text
error[OAK-T0000]: 3:13: [type error] intersection type: field x has conflicting types i32 and u8
error[OAK-B0000]: 6:35: view_as() argument must be a view variable
error[OAK-K0104]: 2:4: kernel: span y is accessed at 0, which is neither the grid position nor ...
```

The module loader names a place in one of four ways, and each report goes
through the helper of its kind (`compiler/modules.go`). A defect in a
source file is at a node of that file, and the file is the diagnostic's
own, not a part of its message: `main.oak:5:21: package example.com/l/util
has no member nope`, also for a field tag, which is a string and has no
node of its own. A defect of a manifest is at the directive that states
it, in that `oak.mod` (`modules.Manifest.Lines`): a module that cannot be
found is at the `replace` directive that says where it is, or else at the
`require` directive; a `steady` or `link` entry is at its own line; a
directive the parser refuses is at its line. A file that cannot be read,
or that is not UTF-8, is the diagnostic's file, with the first offending
byte as its place. Only what is about the build as a whole names no file:
a root directory that is not a package, a module that nothing provides
when there is no manifest to point at.

```text
error[OAK-M0112]: app/oak.mod:4:1: module example.com/lib v0.1.0: /src/lib has no oak.mod
```

Code the compiler generates for a clause of the program (a derived body, a
codec, the machine of a protocol, the tables of a literal set) is in no
source file. A diagnostic about it is at the clause that asked for the
code, says what was generated, and names a generated function by what it
was generated for and not by its internal name:

```text
error[OAK-T1105]: 2:23: [type error] cannot widen i32 to u64 (...)
  = note: in the code the compiler generated for derive.hash of S
warning[OAK-D0103]: 5:53: loop in the JSON reader of Inner has no statically evident bound
  = note: in the code the compiler generated for the JSON reader of Inner
```

A generator says what it generates and for which clause when it makes its
builder (`compiler/generated.go`); every token of the generated syntax
carries that record (`token.Generated`), and the projections every
diagnostic takes its place from read it (`diagnostic.TokenToRange`,
`diagnostic.TokenOrigin`), so no phase has to know that the code it found
a defect in was generated. Errors of one generated body that say the same
thing are one diagnostic, since they are at one clause. The kernel of a
literal set is the text of `stdlib/literals.oak`: a diagnostic in it names
that file and its own line there, as any cause inside the standard library
does (below).

A diagnostic about the kernel as a whole is at the clause all the same. A
name the kernel declares that the program declares too (`OAK-M0304`,
`113-literals.md` §1) is reported at the first `literals` declaration of
the program, which brings the kernel in for every one of them, and a note
says where the program declares the name. It was reported at the program,
which has no place, and so was the one error of `oak vet` and of a build
that named no file, line or column:

```text
error[OAK-M0304]: words.oak:1:1: the literals kernel declares LiteralsCarry, which the program already declares
  = note: the program declares LiteralsCarry at words.oak:3:1
```

A copy of a helper that the source inliner put into a caller
(`90-backend.md` §12) is the helper's text, and a diagnostic about it is
at the helper's line, in the helper's file. In a source that is compiled
without the package loader a token names no file (a file given alone was
such a source until it was loaded as its directory is, `115-tooling.md`
§1), and the number of the expansion used to stand where a file's name
stands: `inline:check:2:3:12`. The build's own messages read
the same token: an assertion that failed in a copy stopped the program
with `assertion failed at inline:check:2:2`, and `--lines` wrote `#line 2
"inline:check:2"` (`90-backend.md` §10).

The refusal of a top-level initializer that has no value (`OAK-T0501`:
`does not fold`), which is made in the code generator's words
(`90-backend.md` §5b), is at the binding, in the file that declares it,
and names a member of a package as the program wrote it; the code
generator named `main_sgeo__next` at a line of no file.

A cause inside the standard library names the library's file,
`<stdlib>/<file>`, and the line and column of that file, whether the
library was loaded as a package (`import("sort")`) or spliced into the
program (`import(std)`, and the core that a library package builds on).
The spliced text is one text made of the library's files, most of them
with their names flattened, and it is parsed as one file. A cause inside
it had a line of that text, under the name `stdlib.oak`, a file nobody
has, or under no name at all, in which case the language server published
it in the user's own document. The splice knows the file and the line each
of its lines came from (`stdlib.Splice`), and a check places every such
diagnostic there, with its labels (`compiler/diagnostic_names.go`):

```text
info[OAK-T0701]: <stdlib>/json.oak:753:60: unsigned `+` on u32 inside an ordering guard wraps before the comparison
warning[OAK-D0103]: <stdlib>/std.oak:845:5: loop in id_pool_allocate has no statically evident bound
```

The message names a declaration of the prelude as the program that
imports it does (`bytes_prefix_len` for `prefix_len` of `bytes.oak`).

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
other unstable implementation details must not leak into user-facing output,
nor into the payload of a diagnostic, which a tool reads and a command may
print (the session's `:lean` states a recorded assumption from its payload).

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

One such failure had the form of a type error. A build expands calls of
small helpers into their callers and checks the expanded program again
(`90-backend.md` §12). The program as written was accepted first, by the
same checkers, so an error that only the expanded program has says that
the expansion is wrong, not the program. It was printed as `typecheck
failed`, with a type error at a line of a helper that is right, under a
name of the expansion's (`undefined variable: __inl1_l_min`), from `oak
build` and `oak run`, after `oak vet` had accepted the program. It is an
internal error of the inlining phase now (§13.1), and the report holds the
first of the errors as the program reads them.

A second had the same form one stage later. A build removes identity
operators from the checked program and checks the result once more
(`90-backend.md` §16a). A program that this check refuses was accepted by
the first, so the rewrite is wrong and the program is not. It was printed
as `optimizer failed`, with the checker's diagnostic about text the
program did not write (`literal -1 does not fit in type u8` for `-(0 +
1)`), from `oak build`, `oak build --native` and `oak run`, after `oak
vet` had accepted the program. It is an internal error of the
optimization phase now (§13.2).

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

### 13.2 A rewritten program that the second check does not confirm

The check a build makes of the program its rewrites left
(`90-backend.md` §16a) can fail in two ways, and each is the compiler's:
the checker refuses the rewritten program, or it gives an expression of a
rewritten declaration another type than the first check gave it. Either
is reported as §13.1 says, in the optimization phase, and `<what failed>`
is one of:

```text
the optimizer rewrote the program into one that the type checker refuses, and the program as written is accepted: <rewrites> in <declaration>, refused at <place> with <code>
the optimizer rewrote the program into one that the type checker types otherwise, and the program as written is accepted: <rewrites> in <declaration>, the expression at <place> was checked as <type> and is <type> in the rewritten program
```

- `<rewrites>` are the transforms and their rules, as the optimization
  report names them: `source.canonical.integer.v1 (add-zero, mul-one)`.
- `<declaration>` is the declaration that was rewritten and holds the
  place, by the name the program gave it. Where the place is in no
  rewritten declaration, the first three of them are named.
- `<place>` is where the program reads it: the file, where the source has
  one, the line and the column.
- `<code>` is the code of the first diagnostic of the check, and ` (and N
  more)` follows when there are more. The words of that diagnostic are
  not printed: they are about the rewritten text, which the program does
  not hold.

No program of the regression corpus, of the result differential or of
the table of rewrites reaches this report: the two suites fail a build
that ends on an internal error whatever their recorded files say
(`regressions/differential_run_test.go`), and
`TestNoRowOfTheRewriteTableReachesTheOptimizersFailure` holds the table.
`oak vet` makes no rewrite and cannot reach it.

## 14. Design test

For every new checker feature ask:

> Can a programmer understand this failure from the diagnostic without manually
> becoming the compiler's constraint solver?

If not, the feature is not complete from Oak's user-experience perspective.

## Changes

A code is part of the compiler's interface: `admit` in `oak.mod` names one
(`85-discipline.md` §7), and tests, editors and scripts match on one. Every
change of a code's number, or of the code a diagnostic prints, is listed
here, newest first (section 2.2, item 5).

### 2026-12-05: a line of a protocol bounds an index where the index is read

A line bounds its indexes in its guard (`112-protocols.md` §1; requests
note, D102). The bound of an index of the effect was written in front of
the guard as the effect spells the index. A name of the effect was read
there, where it is another binding's or none; what the index read of the
record was the record before the effect, where the statements before it
had stored; and its arithmetic was evaluated outside the guard. The bound
is written for where the index is read, and the effect is read in order
by the model-checker module as by the program. A statement of an effect
is read by its kind, wherever it stands, and a name that the line binds
is read as the line's (`112-protocols.md` §1 lists the kinds). No code is
new and none is renumbered.

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-T1001`, `undefined variable: k`, phase `typecheck` | accepted, and built | An index of the effect that is a local of the effect whose value is said over the payload and the record: declared with its type, at the top of the effect or in a branch, and assigned where it is declared. |
| `OAK-T1001`, the same words | `OAK-M0301`, `transition set: the index k of the effect names k, which the effect assigns in a branch or a loop; a line bounds its indexes in its guard, …`; `… which the effect gives a value that the line's guard cannot say: the value names k, which an arm of the effect binds; …`; `… which a statement before it stores into; …`; `… which the effect declares with no value; …` | An index that names a local of the effect whose value is not said so: one a branch or a loop assigns, one given a value that names what an arm binds or calls a function of the effect, a local array a statement stores into, one declared with no value. A local that a loop does not assign is its value in the loop and after it. |
| `OAK-T1001`, the same words | `OAK-M0301`, `transition set: the index k of the effect names k, which an arm of the effect binds; a line bounds its indexes in its guard, which is evaluated before the effect: write the index over the payload and data, or give the case a line of its own with its condition as the guard`, phase `protocol`; `… calls at, which the effect declares; …`; `… names j, which a function declared in the effect takes as a parameter; …` | An index of the effect that names what an arm of the effect binds, calls a function the effect declares, or names a parameter of one, with or without a type parameter. |
| accepted, and built: `name_legal` said yes and `name_next` trapped | `OAK-M0301`, the same words | The same beside a global of the program under the name. |
| `OAK-T1001`, `undefined variable: k` | accepted, and built | An index of the guard that reads a name an arm of the guard binds, where the arm's body is a Bool by its form. Beside a global under the name it was accepted with the bound read off the global. |
| `OAK-T1001`; beside a global under the name accepted, and built | `OAK-M0301`, `transition set: the index k stands under an arm of the guard that yields no Bool, so its bound cannot stand with the arm: write the comparison inside the arm` | The same where the arm's body is a call or a nested match. |
| accepted, and built: `name_legal` said yes and `name_next` trapped | `OAK-M0301`, `transition step: index 9 is out of range for a field of 4 elements: the index ((data.cells)[0]) is 9 as the statements before it leave it` | An index that the statements before it make a constant out of range (`data.cells[0] = 9; data.cells[data.cells[0]] = 7`). For a local, `k := 4; data.cells[k] = v`, it was `OAK-T1001`. |
| accepted, and built, with the bound read off the record before the effect | `OAK-M0301`, `transition set: the index (data.pos) of the effect reads data.pos, which a statement before it may store into: it stands in a branch, in a loop or in a block of a value; …`; `… reads data.cells[], which is a part of what a statement before it stores whole; …`; `… reads data.reps, which a statement before it stores a part of; …`; `… reads data.n, which a statement before it gives a value that the line's guard cannot say: the value …; …` | An index that reads a path a statement before it may have stored, where no later statement at the top of the effect stores the path itself: in a branch (an arm before the conditional's end is no statement before an index of another arm), in a loop (the body's own stores, for an index of the body, of the condition and after the loop), in a block that a value holds (for the statements after it in the block and for what the expression evaluates after the block); a part of a path stored whole, or the whole of one stored in part; and a path given a value no bound can say. |
| `OAK-T1001`, `undefined variable: i`; under an outer name of the binder's spelling accepted, and built: `name_legal` said yes and `name_next` trapped | `OAK-M0301`, `transition set: the index u32(i) of the effect names i, which a quantifier of the effect binds; …` | An index of the effect that names a binder of `forall` or `exists`, or the binder of a quantifier form's predicate (`any(data.reps, r, data.cells[r.pos] == 9)`). |
| the same | `OAK-M0301`, `transition set: the index u32(i) of the guard names i, which a quantifier of the guard binds; a line bounds its indexes in front of its guard, where the name is not the quantifier's: write the index over the payload and data` | The same in a guard: `when forall (i: u8) { u32(i) >= 4 \|\| data.cells[u32(i)] == 0 }`. Where the bound of such an index should stand is not decided. |
| accepted by the checker, with the bound read off the record before the effect (the compiled lanes refuse the function, `OAK-T0401`) | `OAK-M0301`, `transition set: the index (data.pos) of the effect reads data.pos, which a statement of the effect stores into, and the function it stands in reads it when the function is called; …`; `… names k, which a statement of the effect assigns, and the function it stands in reads it when the function is called; …`; `… reads data.pos, which a function the effect declares stores into when it is called; …`; `… names k, which a function the effect declares assigns when it is called; …` | An index in the body of a function the effect declares and names again, where it reads a path some statement of the effect stores or a local some statement assigns; and an index that reads what such a function stores into, or assigns, outside itself. |
| accepted, and built, with the bound read off the record before the effect | `OAK-M0301`, `transition set: the index (data.n) of the effect reads data.n, which a statement before it gives a value that the line's guard cannot say: the value reads through count what a statement before it stored, and count is evaluated over the record whole; …` | An index that reads the value of a quantifier form (`count`, `all`, `any`, `none` over a field) where a statement before the form stored the field or what its predicate reads. |
| accepted, and built | `OAK-M0301`, `transition set: the index … of the effect reads data.pos, which a statement before it may store into through a reference to the record; …`; `… names k, which a statement before it takes a reference to; …` | An index that reads the record, or a name, after a reference that can be stored through was taken to it (`span(&data.cells)`, `span(&k)`): what is done through it is not followed. A view, `view(&data.cells)`, is a read of the place, and the record is said after it as before. |
| accepted, and built: the call that is handed the reference was made in the bound and again where the index stands (`data.more[swap(span(&data.cells), to)] = 1`, with a `swap` that stores through the span: `name_legal` said yes and `name_next` trapped) | `OAK-M0301`, `transition set: the index … of the effect takes a reference to the record, and what is done through a reference the line's guard cannot follow; …`; `… reads data.other, which a statement before it gives a value that the line's guard cannot say: the value takes a reference to the record, …`; for an index of the guard, `transition set: the index … of the guard takes a reference: its bound would take it before the guard takes it again, and what a call does through it would be done twice: write the call outside the index` | An index whose own expression takes a reference that can be stored through to the record or to a name the expression does not declare itself, in an effect or a guard; and an index of the effect that reads a stored value, or names a local, whose value takes one. A reference to a local the expression declares itself stays as written, and so does a view of a place. |
| `OAK-T1001`, `undefined variable: v` | `OAK-M0301`, `transition set: the index (v[0]) of the effect names v, which the effect gives a value that the line's guard cannot say: the value takes a view of a place, and a view is that place where it is read; …` | An index that reads through a local of the effect that was given a view (`v: []u32 = view(&data.cells)`): the local is the place, and no value. A local of a number or a Bool that a call gave its value through a view is that value. |
| accepted, and built: the statement was made in the guard and again where the index stands (`data.cells[c ? { data.n = data.n + 1; u32(2) } \| { to }] = v` added two to `n`) | `OAK-M0301`, `transition set: the index … of the effect holds a statement that stores or assigns, which the line's guard cannot follow; …`; for an index of the guard, `transition set: the index … of the guard holds a statement that stores or assigns: its bound would make it before the guard makes it again: write the statement outside the index` | An index whose own expression holds a statement that stores into the record or assigns a name the expression does not declare itself. |
| — | `OAK-M0301`, `transition set: the index to of the effect stands in a statement of a kind the projection does not read (*ast.DeferStatement); …`; `… reads data.pos, which a statement before it may store into: it is of a kind the projection does not read (…); …` | A statement or an expression of a kind the projection has no rule for. No kind the parser makes in a body is one today. |
| accepted, and built, with the bound read before the effect | `OAK-M0301`, `transition set: the index g of the effect names g, which the effect assigns, and that is no local of the effect; …` | An index that names a global, or the payload, that the effect assigns before it. |
| accepted, and built, with the bound read off the record before the effect | `OAK-M0301`, `transition set: the index first(data) of the effect reads the record whole, which a statement before it stores into; …` | An index that reads the record as a whole after a store into it. |
| accepted, and built, with the bound read off the record before the effect | `OAK-M0301`, `transition set: the index … of the effect reads data.mode, and the value a statement before it gives it (.On) has its type from where it is given; …` | An index that reads a stored value whose type is given by its place and that has no construction to say it (a variant in a field of a declared type; a literal in a field of `int`, `uint`, `ptr` or `uptr`), unless the index is that constant. For a literal in a local declared with no type it was `OAK-T1001`. |
| `oak protocol: protocol Gate: step from Idle: effects assign a twice`; `… effects assign cells whole and by element`; `… effects: only data.field = expr and data.field[i] = expr translate` | the module | `oak protocol --tla` of a protocol whose effect stores a field twice, whole and then by element, or through a local that a store reads. An effect with any other statement is told `… effects: only data.field = expr, data.field[i] = expr and a local that such a store reads translate`. |
| `oak protocol: … expression *ast.MatchExpression does not translate` | the module, with `IF c THEN a ELSE b` | A conditional over expressions that translate, in a guard or a right-hand side. One whose arms are blocks is told `expression *ast.BlockExpression does not translate`, and a match that is no conditional `a match does not translate`. |
### 2026-12-05: a protocol's theorems are read in the program

`oak protocol --tla --cfg` and `--conform` read the program that `oak
prove` reads for the same argument, and find the protocol's invariants
there (`112-protocols.md` §4; requests note, D105). They read the parsed
file they were given. No code is new and none is renumbered; the lines
below are the command's own.

| Was | Is | Condition |
| --- | --- | --- |
| `oak protocol: theorem bounded states an invariant of m.Name from outside the module; this command writes the invariants declared in the module`, exit status 1 under `--tla` and 2 under `--conform` | the module, with `Invariant_bounded`, and the configuration that lists it | A theorem of the file states an invariant of `m.Name` from outside the module `m`. |
| the module without the invariant, exit status 0 and no word | the module with it | The theorem stands in another file or a test file of the protocol's package, in the package that imports it or in another package, and the command is given the program that holds it: the package's directory, or the root. |
| `oak protocol: read d: is a directory` | the module | The argument is a package directory. |
| the module, and no word | the module, and on standard error `oak protocol: f.oak does not check (OAK-T1001 at f.oak:13:17): the invariants are those declared beside the protocol alone, and no other module, file or package was read for one` | A file whose program does not check: it is written from its parsed declarations, as it was. |
| the refusal of the first row, for one of the two | `oak protocol: two invariants of m.Name are named bounded (example.com/app/m.bounded and bounded): the module would state both as Invariant_bounded`, exit status 1 under `--tla` and 2 under `--conform` | Two packages each state an invariant of one name over one protocol. |

### 2026-12-05: what a protocol and a `literals` declaration project are members of their package

A protocol and a `literals` declaration project "in the declaring package",
and `pub` on the declaration exports what it projects (`112-protocols.md`
§2, `113-literals.md` §2; requests note, D89). The projections were named
after the module pass by the declaration's source name, and stood in the one
flat program for every package. They are members of the declaring package
now (`83-modules.md` §6.1), and a concurrent test is a declaration of its
package. No code is new and none is renumbered.

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-M0105`, `package example.com/m has no member virtual_irq_legal` | accepted, and built | A projection of a `pub` protocol or `literals` declaration, named through the import's alias; bound by a selective import; and, where an open import binds it, `OAK-M0107` (`import … is unused`) the same. |
| `OAK-M0105` | `OAK-M0106`, `virtual_irq_legal is not exported by package example.com/m` | The same of a declaration without `pub`. |
| accepted, and built | `OAK-M0117`, `virtual_irq_legal is not in scope: the imported package example.com/m exports it; write m.virtual_irq_legal`; `OAK-T1001` or `OAK-T1002` where the declaration has no `pub` | An importer writes a projection of another package with no qualifier, beside an import that binds the alias alone. |
| accepted, and built | `OAK-T1001`, `OAK-T1002` | A package writes, with no qualifier, what a protocol or a `literals` declaration of the root projects. |
| `OAK-M0301`, `protocol VirtualIrq projects VirtualIrqState twice …`; `OAK-T1003`, `http_count already declared in this package` | accepted, and built | A protocol, or a `literals` declaration, of one name in two packages. |
| `OAK-T1003`, `__oak_concurrent_Race__thread0 already declared in this package`, phase `typecheck` | accepted, and built | A concurrent test of one name in two packages. |
| `OAK-T1003`, the same words | `OAK-M0103`, `Race redeclared (first in f.oak)`, phase `modules` | A concurrent test declared twice in one package. |
| `oak protocol: f.oak declares no protocol m.Name` | the module | `oak protocol --tla m.Name` of a protocol of the module `m` nested in the file. |
| `oak protocol: f.oak declares no protocol m.Name` | `oak protocol: theorem bounded states an invariant of m.Name from outside the module; this command writes the invariants declared in the module`, exit status 1 under `--tla` and 2 under `--conform` | The same where a theorem of the file states an invariant of the protocol from outside the module `m`: in the enclosing package through the module's name, or in a module beside it through its import (`112-protocols.md` §4). The command writes the invariants the module declares, and leaves none out in silence. |

### 2026-12-05: a derive reads the declaration its request's result names

`derive.compare`, `derive.test_decode` and `derive.format` take a type
from the result of their request: its `Ordering`, its `Option`, the
strings library's `TextError` (`83-modules.md` §6.6; requests note, D87).
Each read the name by its text and none in the scope of the request: the
`Ordering` was the one whose internal name sorts first among those of
every package, the `Option` was the name as the root spells it, and the
`TextError` was any declaration under the name. The name is read from the
declaration the module pass resolved the identifier to. No code is new and
none is renumbered.

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-M0202`, `derive.compare requires the signature (a: T, b: T): Ordering, with Ordering: type = Less \| Equal \| Greater in scope`, from `oak vet`, every build, `oak run` and the session | accepted, and built | A request whose result is an `Ordering` of its own package, or one the package imports, beside an `Ordering` of another package whose internal name sorts before it: the root's, the library's, or that of a package whose path sorts first. The root's request over its own `Ordering` or over the library's, beside that of a package whose path begins with a digit. A second request over one type under another `Ordering`. |
| `OAK-M0202`, `derive.test_decode requires the signature (command: TestCommand): Option[T]` | accepted, and built | A request whose result is an `Option` that a package other than the root declares: its own, or one it imports. |
| `OAK-M0202`, the same words | `OAK-T1002`, where the name is written | A package that binds nothing under `Option` and writes it as the result of a decoder, beside a root that declares an `Option`: what the package is told beside a root that declares none. |
| `OAK-T1101`, `function point_format: expected return type Result[u32, TextError], got Result[u32, strings.TextError]`, phase `typecheck` | `OAK-M0202`, `derive.format requires the signature (v: T, dst: [*]u8): Result[u32, TextError] (the strings library's TextError)`, phase `derive`, at the request's name | A request for a formatter whose result names a `TextError` that the program declares, in the root, in a nested module and in a package. |
| `OAK-M0202`, `derive.format requires the signature …` | `OAK-M0117`, `TextError is not in scope: the imported package strings exports it; write strings.TextError` | A package that imports `strings` under its alias and writes `TextError` alone as the result of a formatter, beside a root that declares a `TextError`: what the package is told beside a root that declares none. |

### 2026-12-05: an instance of a generic package holds what the importer meant

An instance of a generic package was a copy made of spellings: the
argument was written where the parameter stood as the importer resolved
its name, and every pass behind read that spelling as the package's own
text (requests note, D91). No code is new. `OAK-M0108` is no longer said
of an argument, and `OAK-T1007`, `OAK-T1501`, `OAK-T0101` and `OAK-M0114`
are said of a generic package where they were said of a generic function,
a call or a method alone (`83-modules.md` §6.7).

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-M0108` | accepted | An import of a generic package at a type of a package that is not the root: the importer's own, in a nested module, a package of the module or one two imports from the root; at an imported type (`[geo.Point]`), in any importer; at a type of a module nested in the importer. The reserved-spelling check read the type's internal name in the instance as a name the generic package wrote. |
| `OAK-M0302` | accepted | An argument that a selective or an open import binds, and one named through an alias whose import stands below the import that takes it, or in another file. |
| `OAK-M0101` | accepted | A generic package that declares a nested module. |
| `OAK-M0108` | `OAK-M0105`, `OAK-M0106` | An argument that names what its package does not declare, or keeps private. The diagnostic stands at the argument. |
| `OAK-M0108` | `OAK-M0302` | An argument that is a function, a binding, an interface or a tag schema of the importer where the importer is not the root, and a constant or a function of another package in any importer: no type, and no argument. An argument named through a sealed import, which is not settled. |
| accepted | `OAK-T1501` | A value parameter's argument outside the parameter's kind: `package g[N: u8]` at `[300]`. The words are a generic function's (`literal 300 does not fit in type u8 (const parameter N)`), at the argument, with the package's path where a call names the function. The instance read 300. |
| accepted | `OAK-T0101` | A value parameter declared with a builtin type that is no kind of one: `N: Bool`, `N: u128`, `N: string`, a float. The loader read the kinds off its own list of primitive types. |
| accepted | `OAK-T1002`, `OAK-T1001` | The generic package's own text spelling a declaration of the root that is its argument (`size_of[Ow]()` in the package, imported at `[Ow]`): the name is unbound there, as at any other argument. |
| accepted | `OAK-M0114` | A method declared in a generic package on its parameter, at an argument that is a declared type. In a root importer and at a sum type it was declared from another package than the type's, and called. |
| accepted at a builtin; `OAK-T1003` at a type of the root | `OAK-T1007` | A parameter written as a callee (`T(x)`), or as a type argument in brackets after a callee (`f[T](x)`), inside the scope of a local, a parameter or a pattern's binder of that spelling. At a builtin the checker read the type there, and the program built. |
| `OAK-T1003`, `OAK-T1002`, `OAK-M0107`, `OAK-T1105` | accepted | In a root importer, an argument that is a type of the root spelled like a parameter or a local of a function of the generic package (`OAK-T1003`), like a value parameter of it (`OAK-T1002`), like an alias it imports (`OAK-M0107`), or like another parameter of the package where the instance makes a value of it (`OAK-T1105`). |
| accepted, with another value | accepted | In a root importer: an argument spelled like another parameter of the package, like a member of it, or like a type parameter of one of its functions; a parameter of the package named like a builtin, in any importer; an application of a generic type or an array type beside a type whose name was its atom; a field or a method of the package under the parameter's spelling, read after a dot. Each computed with another type than its argument, or with another field. |
| accepted by `oak vet`, stopped in the C compiler | accepted | A function of the generic package with a parameter spelled like the package's value parameter: the parameter was named with the number. |

### 2026-12-05: a type that is another type is made by its name in every package

A type that is another type (`Ow: type = u16`) has one variant, named like
the type. The elaborator gave that variant the declaration's internal name
with the declaration, since the two shared one name in the syntax tree, and
the program's labels found no variant: the forms that make and read a value
by the type's own name were accepted in the root and refused in every other
package (requests note, D88). The variant keeps its written name
(`83-modules.md` §7). No code is new and none is renumbered.

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-T1001` (`undefined variable`) | accepted, as in one file | `Ow.Ow(300)`, and a pattern `Ow.Ow(w)`, in a package that is not the root, in a module declared inside a file, and in a file that imports `Ow` by name or opens its package; `m.Ow.Ow(300)` in a file that imports the package `m` |
| `OAK-T1401` (`variant Ow not found in ADT`) | accepted, as in one file | `.Ow(300)` where the position gives the type (a binding with its type, an argument, a result) and a match on `.Ow(w)`, in the same places |
| `OAK-T1001` (`undefined variable`) | `OAK-T1101` (`variant Ow payload: expected T, got int`), as in one file | `Ow.Ow(300)` of a type with a parameter (`Ow[T]: type = T`), a form that does not give the parameter, in the same places |

### 2026-12-05: a build says of what a helper declares what `oak vet` says

A build copies a small helper into its callers and checks the program
again; `oak vet` reads the program as it is written (`90-backend.md` §12).
The copy took the functions the helper's body declared with it, and a
declaration means what it means by the body it stands in, so a build
printed a code for a program that `oak vet` accepts, or another line than
`oak vet` for one both refuse (requests note, D81). A helper that declares
a function keeps its call. No code is new and none is renumbered.

| Was | Is | Condition |
| --- | --- | --- |
| accepted by `oak vet`; `OAK-D0101` from `oak build`, `oak build --native` and `oak run` | accepted | A cycle of tail calls of functions of the package through an instance of a generic function, with a constraint or without, that a small helper declares and that calls the helper's caller as its last action, or calls a function of the package that does: "recursion through [h h::g[Has]@5:3] consumes stack frames without a static bound", for a function `g[Has]` that the program declares in `f` (`85-discipline.md` §2). |
| accepted by `oak vet`; `OAK-I0001` from every build | accepted | A small helper that declares a function, a generic function among them and one that calls nothing included, called by a generic function with a constraint: "the source inliner expanded a call into code that the type checker refuses" with `OAK-T1007` for the caller's specialization, or "the instances of __inl1_l_g have no place in the body that declares it" (`20-types.md` §11.2). |
| accepted by `oak vet`; `OAK-I0001` from every build | accepted | A small helper that declares a generic function whose type parameter is spelled like a parameter of the helper, `f: (x: u32, n: u32)` with `g[n]: (p: n)`: "cannot infer type parameter argument 2 of an inlined call of g", or `OAK-T1101` where the function has a constraint. The copy bound the helper's parameter to its argument by the spelling, in the type parameter as well. |
| `OAK-D0101` from `oak vet`; `OAK-I0001` from every build | `OAK-D0101` from both | The same helper and caller, where the declared function reaches the caller outside tail position or through a function value, and the cycle is one `oak vet` refuses. |
| `OAK-D0101` that names other functions in a build than in `oak vet` | one line | A cycle both refuse through a function that a small helper declares: `oak vet` named `[f f::g@4:3 h]`, the functions of the program, and a build `[h h::g@4:3]`, those of the program with `f` copied into `h`. |
| a record `OAK-D0102` in `oak vet`; no record in a build, and calls in the emitted C | no record, a loop | A cycle of tail calls of equal signatures through an instance of a constrained generic function that a small helper declares, which reaches the helper's caller through a cycle of two functions of the package. The record was the one of the row "a constrained generic function declared in a body" of the section below; a build, with the helper and then its caller copied onward, saw no cycle, and a deep recursion ended the program on a signal at `--opt 0`, natively and under `oak run`. |

### 2026-12-05: a stage reads a call as the checker bound it

The stages between the checker and the backends, and the interpreter,
read what a call is a call of from the checker's binding
(`ast.CallBinding`), where they read the callee's spelling or asked a
scope of their own (requests note, D76; `83-modules.md` §3.4). No code is
new and none is renumbered.

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-B0000` | accepted | The construction of a refinement declared under `view`, `span` or `subslice`, `view: type = u16 where value > 5` then `view(x)`: the borrow checker read the builtin ("view() argument x must be &owner of an owned array"). |
| `OAK-B0109` | accepted | The same under `str_bytes` or `str_from_utf8`: "string view conversion requires a named, tracked read-only source". |
| `OAK-B0103`, `OAK-B0102` | accepted | The construction of a refinement under a name of its own while a view or a span of a package array is live, where its predicate holds operators, literals, builtins that reach nothing and constructions of other such refinements: "owner table cannot be written while read-only views are active", for a statement that writes nothing (`50-borrowing.md` §2). |
| accepted | `OAK-B0103`, `OAK-B0102` | The same construction of a refinement declared under the name of a builtin, where its predicate holds a member of a library, a function literal, a conditional or an index: it was read as the builtin of its name, which reaches nothing, and is what it is under a name of its own. |
| `OAK-E0105` | accepted | A call through the binder of an arm that carries the name of a function of the package whose parameter has an effect row: the argument was held to that function's row (`60-effects-allocation.md` §2a). |
| `OAK-E0103` | accepted | A conversion beside a value that is named like a primitive type and holds a function, `u8(n)` under `u8: (u32) -> u32`, in a function that forbids an effect: it was charged as a call through the value. |
| a record `OAK-D0102`, and calls in the emitted C | no record, a loop | A constrained generic function declared in a body that reads nothing of the body, whose only call of itself is a tail call; and a tail cycle of equal signatures through its instance. The checker recorded the call of the instance as a call through a value (`83-modules.md` §3.4, "The record is of the callee the stages read"). At `--opt 0`, and natively for the cycle, a deep recursion ended the program on a signal, where the same function without the constraint, or at the package, gives its value (`85-discipline.md` §2). |
| `OAK-B0103` | accepted | A call of an instance of such a function that only reads an array of the package, while a view of the array is live (`50-borrowing.md` §2). |
| `OAK-B0109` | accepted | A view that an instance of such a function returns from the view it is handed, bound to a name: "cannot establish the backing owner of this view or span". A store to the owner while that view is live is `OAK-B0103`, as it is for the function at the package. |

Two kinds of program keep their codes and change what a command says of
them. A member of a compiler-known library called in a function of a
body, in a function literal or in a method of a body, above a local of
the library's name, is the library's in the interpreter as in every
build: `oak prove` decided a theorem by the method of the local's type
that the built program contradicts, and a session printed that value
(`92-ffi.md` §2). And `string(s)` beside a value of that name that holds
a function stops the interpreter, where it called the value: a theorem
that reaches the call is open, as it is without the value.

### 2026-12-05: a build lists what the two checkers record of the program as written

A build that expands a small helper checks the program twice, as written
and expanded (`90-backend.md` §12). What the type checker and the borrow
checker record of the program is what the first check found; the second
is read for its errors, which are the compiler's (requests note, D97). No
code is new and none is renumbered.

| Was | Is | Condition |
| --- | --- | --- |
| accepted by `oak vet --profile strict`; `OAK-T0203` for `oak build --profile strict`, at an arm of the helper, with the help to remove the arm | accepted, and built | A helper that matches its parameter, called in an arm of a match of the argument. The copy of the helper's match stood where the argument is narrowed, and the check of the expanded program found the arm of another variant unreachable there. With calls in two arms, both arms of the helper. |
| one `OAK-B0110` for `oak vet`; two in the model of a build, of one text and place | one | The assumption of an `unsafe` block about a borrow written as an argument, in a program of which a build expands a helper. The payload held the checker's name of the borrow, which ends in the address of the call, and each check reads its own copy of the tree. |
| the checker's name of the borrow, `$argument:1:0x…`, in the Lean statement that `:lean` prints | `(argument 2)`, as the message names it | The same assumption over a symbolic region, in a session. Two sessions over one text printed two statements. |

### 2026-12-05: a value argument is held to its kind

The argument of a value parameter is a constant within the parameter's
kind wherever it is given, and the constant is the number the program
wrote (`20-types.md` §11.0; requests note, D95). A call of a generic
function asked the kind. A type application and the name of a generic
function as a value did not, and the call asked it of the literal's low
64 bits read as signed. No code is new and none is renumbered.

| Was | Is | Condition |
| --- | --- | --- |
| accepted | `OAK-T1501` | A type application that gives a value parameter a value its kind does not hold, `Buf[300]` for `Buf[N: u8]`: in every position a type is written in, and through a parameter that a generic type or a generic function hands on. The instance was a type of 300 bytes on every lane. |
| accepted | `OAK-T1501` | The name of a generic function as a value where the type of its position gives a value parameter such a value: `f: (Buf[300]) -> u32 = cap` for `cap[N: u8]`. The function read 300 on every lane. |
| `OAK-T1501` at the template's line, "literal 300 does not fit in type u8" | `OAK-T1501` where the name stands, "cap: literal 300 does not fit in type u8 (const parameter N)" | The same where the function's body uses the parameter at its kind: the literal's own check refused the instance. |
| accepted by `oak vet`; refused by the C compiler in a build | `OAK-T1501` | A literal of 2^63 and above for a parameter of a signed kind, at a call or in a type application: `count[18446744073709551615]()` for `count[N: i64]`. It was read as -1, `oak prove` decided theorems of that value, and the instance was named with a minus sign. |
| `OAK-T1501`, "literal -1 does not fit in type u8" | `OAK-T1501`, "literal 18446744073709551615 does not fit in type u8" | The same literal at a call for a parameter of an unsigned kind narrower than 64 bits: the words name the number the program wrote. |
| `OAK-T1501` at a call, `OAK-T0602` in a refinement's application; accepted by `oak vet` and refused by the C compiler in a type application | accepted | A literal of 2^63 and above for a parameter of kind `u64`, and of `uptr` or `uint` where the target gives them 64 bits: the kind holds it. The instance is named by the number. |

A diagnostic that names an instance at such a literal spells it by the
number, `Tag[18446744073709551615]`, where it said `Tag_-1`.

### 2026-12-05: a derive reads a builtin type's name as the checker does

A derived function is written from the declaration of a type
(`83-modules.md` §6.6), and the derive asked the program's declarations
for the names of its request before it asked whether a name is a builtin
type's. Where such a name is written alone the checker reads the builtin
(`20-types.md` §11.0c), so the derive wrote a function over the shape of
the declaration for values of the builtin (requests note, D80). No code
is new and none is renumbered.

| Was | Is | Condition |
| --- | --- | --- |
| accepted, and built: the derived function reads nothing of the value | `OAK-M0203`, as without the declaration | `derive.equal`, `derive.hash`, `derive.compare` or `derive.format` whose request writes a builtin type's name that no derive has a rule for (a float, `u128`, `ptr`, `uptr`, and any builtin as the request's own type) as a member, a payload, an argument of an instance or the type itself, beside a struct without fields declared under the name: beside `f32: type = struct { }`, two records that differ in a member `f32` were equal |
| a type error in text the compiler generated (`OAK-T0000`, `OAK-T1104` and others), placed at the derive's clause | `OAK-M0203`, as without the declaration | The same request beside a type that is another type, a refinement, a sum type or a struct with a field, declared under the name |
| `OAK-T1104`, in generated text | accepted | `derive.reserved_zero` over a record with a member of a builtin type, beside a struct declared under that name that has a field named `reserved`: the member has no check of its own |

### 2026-12-05: a generic function is held to the scope it is declared in

The rule against shadowing is asked of a generic function without a
constraint, and of a function with an extensible-record parameter, where
it is declared, as it is of every other function (`83-modules.md` §3.4,
`20-types.md` §11.2; requests note, D82). Such a function is checked as
its instances, and none of them held it to the rule. The change only
refuses. No code is new and none is renumbered.

| Was | Is | Condition |
| --- | --- | --- |
| accepted, and built | `OAK-T1003` at the parameter | A parameter of such a function that repeats a name in scope where the function is declared: a parameter or a local of the function around it, a function of that body, the function around it, a binding or a function of the package, or the function's own name. In a body and at package level, called or not. |
| accepted, and built | `OAK-T1003` at the local | A local of such a function that repeats a parameter or a local of the function around it, a function of that body, or the function's own name. A local under a name of the package, or under a parameter of the function, was refused where an instance was checked, and is. |
| accepted | `OAK-T1003` at the local or the parameter | In such a function that nothing calls: a local under a name of the package or under one of its own parameters, and a parameter of a function declared in its body that repeats a name in scope. |
| `OAK-T1007` | `OAK-T1007` and `OAK-T1003` | A function declared in the body of a generic function that is called, whose parameter repeats a name in scope: the specialization is refused for the declaration, and the declaration for its parameter. |

Not changed: the binder of an arm, the parameter of a function literal,
the name of a function declared in a body and a type parameter may be
spelled like a name in scope in every form of function, as before
(`90-backend.md` §17; `10-syntax.md` §3 and `20-types.md` §11 say what is
not settled). A parameter of a function that is not generic which is
spelled like the function itself is not `OAK-T1003` either: the name is
the function in its body.

### 2026-12-05: a protocol reads a builtin type's name as the checker does

A protocol declaration is read in several forms, and where it writes a
type the forms did not read one thing beside a declaration under a builtin
type's name (requests note, D75). The checker types the projection's
payloads and data as the builtin (`20-types.md` §11.0c). The shape check of
a payload, the typed-command derive and the model-checker module asked the
program's declarations for a refinement or a record of the written name.
No code is new and none is renumbered.

| Was | Is | Condition |
| --- | --- | --- |
| accepted, and built | `OAK-M0301` | A step's payload, or a field of a record payload, annotated with a builtin type's name that is no command scalar (`u64`, `i8`, `int`, a float), beside a refinement of `u8` or `u16`, or beside a struct, declared under the name: `set(to: u64)` beside `u64: type = u8 where value > 5`. The payload is refused without the declaration, and the declaration was a way past that |
| `OAK-R0305`, for the record of the payload | `OAK-M0301`, as without the declaration | A record payload with a field of `int`, `uint`, `ptr` or `uptr` beside a refinement of `u8` declared under the name |
| accepted; `oak protocol --tla` writes a module of another machine | accepted; the module is the one written without the declaration | A payload, a field of a record payload or a field of the data annotated with a builtin type's name, beside a refinement or a struct declared under it: the payload's domain was the refinement's set (`To == {value \in -128..127 : (value > 5)}` for `set(to: u8)` beside `u8: type = i8 where value > 5`), a field of the data was typed as the struct's record set |

### 2026-12-05: a builtin type's name is read in a package as in one file

Written alone where a type stands, a builtin type's name is the builtin,
whatever the program declares under it (`20-types.md` §11.0c). The pass
that elaborates a package took every identifier spelled like a declaration
of the package, or like a name the file imports, for that declaration, so
one text had two meanings by the package it stood in (requests note,
D85). The pass leaves the name as written where a type stands, and where
it is called beside a declaration that is no refinement (`83-modules.md`
§7). The verdict of one file is the one kept. No code is new and none is
renumbered.

| Was | Is | Condition |
| --- | --- | --- |
| a type error of the declaration (`OAK-T1101`, `OAK-T0603` and others) | accepted, as in one file | A text that writes a builtin type's name alone where a type stands and stores a value of the builtin, in a package that is not the root and declares a type under the name, or in a file that imports the name or opens its package: `held: u8` with 3 beside `u8: type = u16 where value > 5` |
| accepted, with the declaration's width | `OAK-T1501`, as in one file | The same text with a value only the declaration holds: `held: u8` with 300 |
| `OAK-T1001` | accepted, as in one file | A call of the name beside a declaration that is no refinement (a struct, a sum type, a type that is another type), in such a package or file: the builtin's conversion |
| accepted, or refused by the declaration's predicate | `OAK-M0107` | A file that imports the name and writes it only where a type stands: nothing of the import is used |
| `OAK-T0602` | accepted | A refinement in such a package or file whose base is written with a builtin type's name that the file imports: the base is the builtin |
| `OAK-T1101`, `OAK-T0102`, `OAK-T0000`, `OAK-M0113` | accepted, as in one file | The name inside a type written in such a package or file: a parameter or the result of a function type (`(u8) -> u8`), the integer kind of a value parameter (`[N: u8]`), a field of a record type written in place (`{ rest \| held: u8 }`), a member of the signature an import is sealed to |

### 2026-12-05: a value of type `()` is refused wherever a compiled lane would store it

`OAK-C0302` was asked of a binding alone (`90-backend.md` §5b). Three
other places need the same storage, for a value that has no bytes, and
were accepted by `oak vet` while every build stopped in the C compiler
(requests note, D78). The code has one meaning, a value of type `()` (or
an array of it) where a compiled lane would need storage for it, and its
message names the place: a binding, a parameter, the value a match
inspects, an argument made by a conditional of blocks or by a match. No
code is new, and no program that was built is refused: a result of type
`()`, a payload of it and an arm of a statement need no storage. `oak
prove` and the REPL are not held to the restriction and decide and
evaluate these programs as before.

| Was | Is | Condition |
| --- | --- | --- |
| accepted by `oak vet`; the C compiler stopped in every build (`'void' must be the first and only parameter if specified`, `argument may not have 'void' type`, `array has incomplete element type 'void'`) | `OAK-C0302`, at the parameter's type | A parameter of type `()`, or of a fixed array or a span of it: of a function, a method, a function literal, a kernel, a theorem; and a function type written with such a parameter. A parameter that is a view of it is a pointer and a length and is built as before. |
| accepted by `oak vet`; the C compiler stopped in every build (`variable has incomplete type 'void'`) | `OAK-C0302`, at the inspected value | A match that inspects a value of type `()`. |
| accepted by `oak vet`; the C compiler stopped in every build (`expected expression`), or the code generator did with no code (`no statement position`) | `OAK-C0302`, at the argument | An argument of type `()`, the payload of a constructor among them, that only statements can make: a conditional whose arm is a block of statements, a match with a pattern that names a variant or binds, a match whose inspected value is held. A call, and a conditional whose arms are calls, is evaluated where it stands and is built as before. |

### 2026-12-05: a `try` means in a package what it means in one file

The lowering of a `try`, and the reading of a protocol's fallible
transition, read the name at the head of a function's result by the text
of the identifier, after the module pass had given the members of every
package but the root their internal names (`10-syntax.md` §2d,
`112-protocols.md` §5a; requests note, D86). One text had two verdicts by
the package it stands in, and where the root refused it the other
packages refused it with another code, in another phase. The name is read
from the declaration the pass resolved the identifier to. No code is new
and none is renumbered: every row is a text that is told, in a package
that is not the root, in a module nested in a file and in a root that
imports the type, what it is told as one file.

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-M0401`, `try here does not return from the function: the function's result is written example.com/m.Result[u32, u32] …`, from `oak vet`, every build, `oak run`, both provers and the session | accepted, and built with the value the text has as one file | A `try` in a function whose result is the `Result` or the `Option` of a package that is not the root: the function's own package, a nested module, or a package it imports by name, opens or names through its alias (`held.Result[u32, u32]`). The same package given alone to a command (`oak vet m/`, `oak prove m/`) was accepted. That includes such a package's own `Result` beside its import of the library: the root's is `OAK-T1003` there, before and after, and a package that is not the root is not held to that check (requests note, D86). |
| `OAK-M0401`, phase `try` | `OAK-M0402`, phase `typecheck`, once, at the `try` | The same where the type under the name cannot propagate (other variants, a third variant, an `Err` that carries nothing, a record, an alias under the name): what the text is told as one file. |
| `OAK-M0401` | `OAK-T1004`, `OAK-T1101`, where the result is written | The same where the function's result is a type parameter under the name with an argument. |
| `OAK-M0401`, `… the function's result is written Result[u32, u32], and a try propagates only from a function whose result is written Result[…] or Option[…]` | `OAK-T1002`, where the name is written and at the `try` | A package that binds nothing under `Result` (or `Option`), beside a root that declares a type of the name. Beside a root that declares none it was `OAK-T1002`, as in one file. |
| `OAK-M0401` | `OAK-T1004` | A package's function with a type parameter under the name and an argument (`wrap[Result]: (…): Result[u32]`), beside such a root. |
| `OAK-M0401` | `OAK-M0110`, once, at the `try` | A `try` in a function whose result is a `pub(opaque)` type of another package under the name: the rule of `83-modules.md` §6.2 for the match the `try` stands for. |
| `OAK-B0112` (`resource argument 1 to "main/m.evict" requires consuming authority, but its resource provenance is not traceable`) | accepted, and built | A fallible transition of a protocol, `Result[Handle[To], Handle[From]]`, over the `Result` of a package that is not the root: the handle an arm of the result binds, given to the next transition. |

### 2026-12-04: a command does not write over what it read

A command wrote the path it was given over a file it had just read: `oak
build -o p.oak p.oak` replaced the source with the executable, with exit
status 0 (requests note, D71). One code is new, the first of a block for
what a command is asked to write. It is a diagnostic of the command line
and has no place in a source: the line names the path as it was given
and the input it is (`115-tooling.md` §1b).

| Was | Is | Condition |
| --- | --- | --- |
| accepted; the input was replaced, with exit status 0 | `OAK-C0501` | A path that `oak build`, `oak install`, `oak prove`, `oak protocol`, `oak mod pack`, the single-file mode or a directive of a session would write is a source, an assembler unit, a manifest or a linked object the command read, or a file another of its flags names, by any spelling of it: `-o p.oak`, `-o ./p.oak`, a symbolic or a hard link to it. The same for a path the command names itself or makes from what it was given: the default output of `oak build prog` for a source named `prog`, `t.oak` for `--link oak -o t.oak.o`. |
| accepted; the input was replaced, and the command then failed on what it had written | `OAK-C0501` | `oak build --header`, `--lean` or `--metal` with such a path: the build went on to read the file again and reported its syntax, with exit status 1. |
| accepted; the directory was removed, with exit status 0 | `OAK-C0501` | The debug map `<output>.dSYM` of `oak build --debug` on macOS is a directory that holds an input: `oak build --debug -o ../prog .` in a package directory named `prog.dSYM`. |
| accepted; a symbolic or a hard link to the input was replaced and the input left | `OAK-C0501` | The executable of `oak build` or `oak install` at such a link. A build delivers its executable by a rename, which replaces a link; the other outputs are written in place, which follows one. The rule does not depend on which. |

### 2026-12-04: a `try` is refused at the `try`, and a value of type `never` is built

Two things the front end said, or did not say, about text the program
did not write (requests note, D69).

A `try` is lowered to a match before it is checked (`10-syntax.md` §2d),
and the arms of that match were read as the program's own: a `try` that
could not propagate was refused with the code and in the words of an arm
the program does not hold. The type checker judges the function's result
and the operand before it reads the arms, and refuses once, at the
`try`, with a code of its own, `OAK-M0402`. `OAK-M0401` stays the
lowering's, for a `try` that stands where its function's value is not
made or in a function whose result is not spelled as one of the two, and
says what the result is written as. No program changes its verdict under
the default profile; two are accepted under the strict profile that it
refused for a warning about an arm the lowering wrote.

A value of type `never` flows into every expected position (`20-types.md`
§3), and the C backend wrote it as a value of a carrier that C converts
to a scalar alone (`90-backend.md` §5d). No code is new for it: every row
is a program `oak vet` accepted and no lane built, which is built.

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-T1401` (`variant None not found in ADT Option`), `OAK-T0201` (`match is not exhaustive`), `OAK-T1402`, `OAK-T0000` (`variant pattern used on non-ADT type`), `OAK-T0302`, `OAK-T1101` (`variant Err payload: expected u8, got u32`), at the `try`, one or two for a `try` | `OAK-M0402`, once, at the `try`, in the program's types | A `try` whose function's result is no sum type with the variant the `try` leaves the function with, or whose operand is no sum type with the two variants and no third, or whose error is not the function's: a program's own `Option` or `Result` with other variants, with a third, with `Err` bare or `None` carrying a payload, a record or an alias under the name, an indexed sum whose instance has no `Err`, an `Option` operand in a `Result` function, a scalar operand. |
| `OAK-M0401`, `try here does not return from the function: propagate only in a block whose value is the function's Result or Option …` | `OAK-M0401`, `try here does not return from the function: the function's result is written Maybe, and a try propagates only from a function whose result is written Result[…] or Option[…] …`, or `the function declares no result` | A `try` in a function whose result is not spelled `Result[…]` or `Option[…]`: an alias, another name, the name without arguments, a type parameter under the name, a scalar. A `try` that stands where the value of a function that does propagate is not made keeps its message. |
| `OAK-T1004`, then `OAK-T1101` twice at the `try` (`match arm: expected type (), got Option[u32]`) | `OAK-T1004` | A `try` in a function whose result does not resolve: the cause is where the result is written. |
| accepted with `OAK-T0203` at the `try` (`match arm is unreachable under the current refinement`, with the help to remove the arm); refused under the strict profile | accepted | A `try` whose arm for `Err` cannot be taken where it stands: the operand is an instance of an indexed sum that excludes the variant, in an instance of a generic function, or an enclosing arm has narrowed the operand to `Ok`. |
| accepted by `oak vet`; the C compiler stopped in every build | accepted, built | A value of type `never` (a call of a function that does not return, a read of a binding of one, a match whose arms make none) where a record, a sum type, an array, a view, a string or a function value is expected: an argument, an element, a payload, a result, an arm, an assignment, a store. The same in the body of a function literal, of a function declared in a body and of an instance of a generic function, in the argument of a helper the inliner expands, of a method and of a deferred call, and in the arm of a match that no position types. |
| accepted by `oak vet`; the code generator stopped in every build, with no code (`this match on a sum type is the value of an expression the C backend has no statement position for`) | accepted, built | A match on a sum type whose value is `never`, in an argument, a field, an element, a payload or a store: a match whose arms are all ruled out, or whose arms each call a function that does not return. |
| accepted by `oak vet`; the C compiler stopped in every build on `oak_never` | accepted, built | A binding of type `never` in a program none of whose functions is declared to return `never`: the binding of a match whose arms are all ruled out and that no position types. |

### 2026-12-04: a builtin type's name is placed as it is checked

Where a type is written, a name of a builtin type is read as the builtin,
whatever the program declares under it (`20-types.md` §11.0c, which states
what the stages do today and decides nothing about the name). The layout
model, the count of the size limit and the C backend's placement of a
field and of a payload asked the program's declarations first: a
refinement of the name, and for the four names of the target's width a
record or a sum type of the name. The
member the backend emitted was the builtin's and the numbers of the
layout agreement were the declaration's, so the C compiler stopped on
programs `oak vet` accepts (requests note, D70). No code is new and none
is renumbered.

| Was | Is | Condition |
| --- | --- | --- |
| accepted by `oak vet`; every build stops in the C compiler (`'oak_layout_size_Record' declared as an array with a negative size`, or `'oak_union_layout_...'`) | accepted | A field, an array field, a payload or an argument of a generic record annotated with a builtin type's name, beside a refinement declared under the name whose base has another size: `held: u32` beside `u32: type = u64 where value > 5`. And a payload annotated `int`, `uint`, `ptr` or `uptr` beside any type declared under the name |
| `static_assert` fails | accepted | `static_assert(size_of[Record]() == 8)` for the record above: the model answered 16 |
| accepted by `oak vet`; every build stops in the C compiler | `OAK-R0305` for the record and `OAK-R0303` for its size, from `oak vet` and every build | A record, or an instance of a generic record, with a field annotated `int`, `uint`, `ptr` or `uptr`, beside a type declared under the name: `int: type = i64`. The record has these codes without the declaration |
| accepted, and built | `OAK-R0305`, `OAK-R0303` | The same record beside a declaration of the size the name is stored at: `int: type = i32 where value > 5`, `uint: type = struct { a: u32 }`. The field was the builtin's, placed by the declaration's numbers, and the declaration was a way past the refusal the record has without it |
| `OAK-R0305` or `OAK-R0303` with nothing about the declaration | the same code and line, with a note that two types are spelled so in the program, where the other is declared, and which of the two the position is read as | Such a record in a program that declares a type under the name |
| `OAK-R0306`, for a type under the limit | accepted | An array whose element is annotated with a builtin type's name, beside a refinement declared under the name over a wider base: `[576460752303423488]u8`, 2^59 bytes, beside `u8: type = u64 where value > 5` was counted as 2^62 |
| accepted, and built with a type over the limit that nothing lays out, or stopped in the C compiler (`array is too large`) | `OAK-R0306` | The same beside a refinement over a narrower base: `[144115188075855872]u64`, 2^60 bytes, beside `u64: type = u8 where value > 5` was counted as 2^57 |
| accepted, and built with another value than both provers decide | builds with that value | The name a match binds to a value whose type is a builtin type's name, beside a refinement declared under the name that cannot hold the value: `k ? n => n` over `k: u64 = 300` beside `u64: type = u8 where value > 5` gave 44 on every lane, since the C backend declared `n` with the refinement's type. The value a local, a parameter, the result of a call, an element, a field or a global |
| accepted by `oak vet`; every build stops in the C compiler (`initializing 'oak_u64' ... with an expression of incompatible type`) | accepted | The same match beside a struct, a sum type or a type that is another type under the name |
| `OAK-T0902`, for a type that does not hold itself | accepted | A record with a field annotated with a builtin type's name, held by value by a type the program declares under the name: `Rec: type = struct { n: u32, m: u16 }` beside `u32: type = First \| Second: Rec`. The search followed the field's name to the declaration, where the field is the builtin. A declaration under a builtin's name that reaches its own name (`u8: type = u8 where value > 5`), and declarations under each other's builtin names, are `OAK-T0902` as before (`20-types.md` §11.0c) |
| accepted by `oak vet`; `oak test` stops in the C compiler (`member reference base type 'u32' ... is not a structure or union`) | accepted | `test_launch` of a kernel with a scalar parameter annotated with a builtin type's name, beside a struct declared under the name: the launch's record wrote the struct's fields of the scalar |
| accepted by `oak vet`; every build stops in the C compiler (`use of undeclared identifier 'uint'`) | accepted, and the built program returns the number the layout model answers | `size_of` or `align_of` of `uint`, `ptr` or `uptr` where the call runs, with or without a declaration under the name: the C backend wrote the query by its Oak spelling, and C has no type of those names (`40-records.md` §6b). `size_of[int]()` built, since C has one of that name |

### 2026-12-04: a call means what the checker bound it to

The checker writes on each call what its callee resolved to, a builtin, a
declaration of the program or the construction of a refinement
(`ast.CallBinding`), and a stage behind it that read the callee's
spelling had a program of its own wherever the two part (requests note,
D58). No code is new and none is renumbered. `OAK-T1105` gains a
condition for the compiled lanes; a code of its own for it is asked of the
maintainer, since the condition is no conversion that its form does not
perform.

| Was | Is | Condition |
| --- | --- | --- |
| accepted; the build stopped in the C compiler | `OAK-T1105`, for the compiled lanes | A call the checker types as the constructor of `int`, `uint`, `ptr` or `uptr`, with no declaration of the name: `y := uint(n)` was `call to undeclared function 'uint'`, and `int(n)` the same of `oak_id_int`. `oak prove` decides a theorem that reaches the call, as it did (`90-backend.md` §5b). |
| accepted; built to the value of the binding | `OAK-T1105`, for the compiled lanes | The same call under a local, a parameter or the binder of an arm of that name that holds a function: `uint := fn(x: u32): u32 = x + 37`, then `uint(5)`. Every build gave 42, the function's value, and `oak prove` decided the theorem that says the call is the conversion, 5 (`83-modules.md` §3.4). |
| accepted; the build stopped in the C compiler | `OAK-T1105`, for the compiled lanes | The same call under a binding of that name that holds a scalar: `called object type 'u32' is not a function`. |
| accepted; built | `OAK-T1105`, for the compiled lanes | An identity over such a call, `x + uint(0)`, `x * int(1)`: a rewrite removed the call before a backend read it. |
| accepted; the build stopped in the C compiler | `OAK-T1105`, for the compiled lanes | `string(s)` over a string: `call to undeclared function 'oak_id_string'`. A theorem that reaches the call stays open, as it did: the interpreter has no builtin of the name. |
| `OAK-T0501`, for the compiled lanes | `OAK-T1105`, for the compiled lanes | A top-level binding whose initializer is such a call, `g: uint = uint(5)`: the call is refused where the checker types it, before the gate of static initializers is asked (`90-backend.md` §5b). |
| accepted; the build stopped in the C compiler | `OAK-K0101` | `lane(G)`, `barrier()` or `simd_shuffle_xor(v, off)` in a program that declares no kernel, for every command: `call to undeclared function 'lane'`. A theorem that reached the call was open (`56-kernels.md` §2a). |
| accepted; the Metal emitter wrote a cast | `OAK-K0101` | The construction of a refinement declared under the name of a builtin type, in a kernel or in a helper it reaches: `u8: type = u16 where value > 5`, then `out[gid] = u16(u8(x[gid]))`. On a device the kernel stored 44 for 300; the host realization stored 300. Under a name of its own the construction was `OAK-K0101` already, as no function of the program; both say now that it is the construction of a refinement (`56-kernels.md` §2). |

Four kinds of program keep their codes and change what they compute or
state. A value of a refinement declared under the name of a builtin type
is stored as its base by every build, in an inferred local, in the
elements of a list and in a temporary, where it was stored as the builtin
of its name and cut (`90-backend.md` §6a). The Lean extraction states the
construction of such a refinement with its predicate, where it stated the
builtin's conversion, and gives a theorem whose parameter is annotated
with the name no hypothesis (`95-extraction.md` §4). The refusal of a
builtin constructor is reported at the callee, once for a call. And a
call of one of the three kernel builtins outside a kernel is refused in
the words of what the function is: a helper of a kernel, or a function of
a program that declares none.

### 2026-12-04: a rewrite keeps the type of what it leaves

A build removes identity operators after the check and kept the operand
beside the zero or the one whenever the two had one width. The guard of
2026-12-03 left a literal operand under its operator and no other. Three
more kinds of operand have their type from what the rewrite removed, or
from the position of the operator, and `oak build`, `oak build --native`
and `oak run` refused, under `optimizer failed`, programs that `oak vet`
accepts (requests note, D57). No code is new and none is renumbered: the
programs build, and what was printed as `optimizer failed` is the
compiler's own failure.

| Was | Is | Condition |
| --- | --- | --- |
| accepted by `oak vet`; `OAK-T0603` or `OAK-T1101` in a build, under `optimizer failed` | accepted | An identity operator whose other operand is refined: `q := s + 0`, `q := s * 1` or `q := s << 0` with `s: Small`, followed by `q = 9` or `q = q + 5`. The operator reads the operand at its base (`20-types.md` §12), so `q` is a base value; the rewrite left `q := s`, a refined binding. |
| accepted by `oak vet`; `OAK-T1101` in a build, under `optimizer failed` | accepted | An identity operator between a fixed-width zero or one and a machine-sized operand: `q := i32(0) + n` with `n: int`, `u32(0) + n` with `n: uint`, `u64(1) * n` with `n: uptr`, where `q` or the operator then stands where the fixed-width type is expected. The rewrite compared widths and left `q := n`. |
| accepted by `oak vet`; `OAK-T0000` in a build, under `optimizer failed` | accepted | An identity operator whose other operand is a conditional that the zero or the one types, over arms of two types: `u32(0) + (c ? a \| b)` with `a: u8` and `b: u32`, or with a refined and a base name. The conditional is a `u32` because each arm is held to one (`20-types.md` §3.1); standing alone it is no value. |
| `optimizer failed`, with the diagnostics of the checker | `OAK-I0001`, in the optimization phase | Any program that the check of the rewritten program refuses, or types otherwise than the first check (§13.2). No program of the tree reaches it. |
| accepted by `oak vet`; `OAK-I0001` in a build, in the inlining phase ("the source inliner changed a type at the boundary of a call") | accepted | A call of a small helper with an integer literal for a parameter of a fixed-width type whose name the program also gives a refinement: `h(3)` for `h: (k: u8): u16` under `u8: type = u16 where value > 5`. The expansion wrote the literal as `u8(3)`, the construction of the refinement, where the parameter is the builtin `u8`. The same where the helper's body constructs the refinement from its parameter (`f: (x: u8): u8 = u8(x)` under `u8: type = byte where value > 5`): `f(200)` is 200, and `f(3)` stops in the trap of the construction. |
| accepted by `oak vet`; `OAK-I0001` in a build, in the inlining phase ("the source inliner expanded a call into code that the type checker refuses") | accepted | A call of a small helper whose value nothing reads and whose tail takes its type from the declared result: `_ = one()` for `one: (): u64 = 4294967295`, for a tail `^3` at an unsigned type, `1 << 40` at `u64`, or a conditional of such literals. The same for a call that is a statement of its own, and for a tail that is an array of such literals. The expansion put the tail where nothing types it. The tail initializes a temporary of the declared result, and where the result is no scalar the call stays (`90-backend.md` §12). |

An identity whose other operand is a conditional of integers is left as
the program wrote it whatever its arms are, and so is one whose operand
has another type than the operator's (`90-backend.md` §16a).

One program changes its value and no diagnostic. An identity whose zero
or one is the construction of a refinement that the program names like a
builtin type, `x + u8(0)` under `u8: type = u16 where value > 5`, stops
in a trap on every lane, as the language says of a construction outside
its predicate (`20-types.md` §12). A build removed the operand by the
spelling of its callee, and the built program had the value of `x`,
where `oak prove --solver go` says that the body traps.

### 2026-12-04: a type parameter is read by its scope

A type parameter spelled like a builtin type, or like a type the program
declares, is the parameter inside its declaration (`20-types.md` §11.0b).
Three judgments read it by its spelling and looked at no argument of an
instance; a generic function's signature, and its body where it has a
constraint, were read that way too (requests note, D59). No code is new.

| Was | Is | Condition |
| --- | --- | --- |
| accepted | `OAK-B0109` | A value of a sum type whose payload names such a parameter, at an argument that holds a borrow, where a borrow may not go: returned from the function that owns what it is of, stored in an aggregate without a proven lifetime, read through a parameter. `Plain[[]u16, u32]` with `Plain[u8, B]: type = \| Hold: u8`. It was built, and read through a view of a frame that had returned. |
| accepted | `OAK-T0602` | Storage declared without a value of such a sum type whose first variant's payload is the parameter, at a refinement that zero does not satisfy: `r: Plain[Pos, u32]`. Every lane held a `Pos` that is 0. |
| accepted | `OAK-T0801` | The same storage at a function type, `r: Plain[(u32) -> u32, u32]`, in a function and in a binding of the package. The built program called a function that is no function. |
| `OAK-R0305`, `OAK-T0901` | accepted | A generic function whose signature applies a generic record to its parameter, the parameter spelled `int`, `uint`, `ptr`, `uptr` or `string` (`OAK-R0305`: the record at the builtin type has no layout) or `any` or `never` (`OAK-T0901`): `wrap[int]: (x: int): Box[int]`. The same text under another name was accepted. |
| accepted | `OAK-T1003` | A sum type whose payload applies a record template, at any depth, to a parameter of the sum type that is spelled like a type in scope: `Hold: Box[u8]` in `Plain[u8, B]`. A record's instance is named by the spelling of its arguments, so the record over the parameter is the record at that type, and the payload held what that holds whatever the argument of an instance was: a function returned `Plain[[]u16, u32]` with a view of its own local in the record, and every lane built it. The parameter alone, an array, a view, a span, a function type and a generic sum type over it are accepted under the same name. |
| `OAK-T0103`, `OAK-T1101`, `OAK-T1104` | accepted | A generic function with a constraint whose parameter is spelled like a builtin type, `area[u8: HasSide]: (s: u8): Area = Area { n: s.side * s.side }`: its body is checked once against the constraint, and was checked with the byte in the parameter's place. |

### 2026-12-04: an arm does not narrow a name that its body may change

Inside a constructor arm the name a match inspects is read as that
constructor (`30-adts-patterns.md` §8). The narrowing was kept whatever
the body did to the name (requests note, D61). An arm whose body assigns
the name, stores through it or takes its address, or calls a function
where the name is a binding of the package, does not narrow it, and a
binding that took the narrowing with its value (`p := o`) is held to the
same rule in its own scope. No code is new and none is renumbered.

| Was | Is | Condition |
| --- | --- | --- |
| accepted; the built program trapped | `OAK-T0201` | A match on the name, after the body of the enclosing arm gave it another value, that has no arm for the constructor it was given: `o ? .Some(k) => { o = .None; o ? .Some(j) => j + 2 }`. |
| a warning `OAK-T0203` on the arm that is taken | accepted, with no warning | The same match with every arm written. |
| accepted | `OAK-T0201` | A match that leaves an arm out in a body that assigns the name after it, or assigns it the constructor it had: the finer rule that would admit it is not settled (`30-adts-patterns.md` §8). |

`OAK-T0201` for such a match says why the name is not narrowed: that the
arm around the match matched it as the constructor, that it is not read
as that constructor there, and the line and column where it is given
another value, with a label at that place; for a name that a call may
assign it says so. Without it "uncovered case: .None" reads as the
compiler's mistake to an author who wrote the one arm the arm around
left possible.

### 2026-12-04: the body of an arm that a match rules out is checked

An arm that earlier arms cover (`OAK-T0202`), or that the scrutinee's
refinement makes impossible (`OAK-T0203`), is semantically `never` and
stays out of the type of its match. Its body is an expression of the
program all the same, which every lane writes, and the checker left it
unread (requests note, D60). It is checked as the body of any other arm
(`35-pattern-analysis.md` §7.1). No code is new and none is renumbered;
the two warnings stay. Every row but the last is a program that `oak vet`
accepted, with the warning, and that is refused with the code the same
body has in an arm that counts.

| Was | Is | Condition |
| --- | --- | --- |
| accepted by `oak vet`; the C compiler stopped in every build | `OAK-T1001`, `OAK-T1201`, `OAK-T1103`, `OAK-T0201`, `OAK-M0401` and the other codes of the type checker, in the `typecheck` phase | The body of an arm that is ruled out names what nothing declares, calls a function with the wrong arguments, joins operands no operator takes, holds a match that is not exhaustive or a `try` in a function that does not propagate. |
| accepted by `oak vet`; the C compiler stopped in every build | `OAK-T0000`, `OAK-T1101`, `OAK-B0111` | In such an arm: a store through a read-only view, a view handed to a parameter that is a span, a buffer handed back twice. The borrow rules that the type checker's own records carry were not applied to a body it had not read. |
| accepted and built | `OAK-T1101` | The body of such an arm has another type than its match, where C converts one to the other: a `u64` for a `u32`. |
| accepted and built | `OAK-B0109` | A block in such an arm whose value borrows what the block declares (`50-borrowing.md`). The view was read after the block had ended. |
| accepted by `oak vet`; the C compiler stopped in every build | accepted, built | A well-typed body in such an arm that the checker's records give its form: a member of a library (`arm64.rev32(k)`), the construction of a refinement (`Above(k)`), a call of a generic function. |

An operator in such an arm was written as C's operator. The arm was taken
where the scrutinee was assigned after an enclosing arm narrowed it, which
the narrowing did not see (the entry above), and there a division by zero
was undefined behavior in the built program (0 at `--opt 0`, 1 at
`--opt 1` and `2`, a trap natively), where it traps in an arm that counts.
It is the checked division now, and traps on every lane. The same arm is
where the view of the row above was read past its block.

### 2026-12-04: a template declared in a body is read by no stage

A generic function, and a function with an extensible-record parameter,
is a template: it is checked and emitted as its instances, and a template
declared inside a body stays in the body beside them (`20-types.md`
§11.2). The stages after the checker read the declaration, most of them
as a function of the body around it, and each printed a code for it that
the same template at package level does not make it print (requests note,
D56). No code is new and none is renumbered. Every row is a program that
is accepted where a code was printed for it, and a diagnostic about a
template with instances is made for each instance and no longer once more
for the declaration.

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-D0101` | accepted | A call of itself in a generic function declared in a body that nothing instantiates; and one in tail position, in every state: the instance is a function of the program and a loop (`85-discipline.md` §2). A function that the declaration names as a value, where a call through a function value would close a cycle through it. |
| a record `OAK-D0102`, and calls in the emitted C | no record, a loop | A function whose only call of itself is a tail call, and whose body declares a generic function that names it and that nothing instantiates. At `--opt 0` a deep recursion ended the built program on a signal. |
| a record `OAK-D0103` | no record | A loop in the declaration, and a loop bounded by a binding of the package that the declaration alone assigns (`85-discipline.md` §3). The strict profile rejected the program. |
| `OAK-R0305` | accepted | A generic sum type at the template's own parameter, `o: Opt[T]`, in its signature or in a local, with instances and without. |
| `OAK-R0302` | accepted | A claim over the template's own parameter, `static_assert(size_of[T]() <= u32(8))`, with instances and without. |
| `OAK-R0306`, `OAK-C0301`, `OAK-C0303` | accepted | In a template that nothing instantiates: a local over the size limit, a match that binds under a nested variant, and the only use of a type that the body around it declares. |
| `OAK-B0000` | accepted | A view or a span of a local whose type is over the template's parameter, `view(&a)` with `a: [2]T`, with instances and without. |
| `OAK-B0102` | accepted | A conflict of borrows in a template that nothing instantiates: the borrow checker checked the declaration as a function, without types. |
| `OAK-B0103` | accepted | A call of a function, under a view of an array of the package, where only a template that the function declares and nothing instantiates stores to the array. |
| a record `OAK-B0123` | no record | An unsafe block that makes a device register, in a template that nothing instantiates. |
| `OAK-E0105` | accepted | A function value bound under an effect row in a template that nothing instantiates (`60-effects-allocation.md` §2a). |
| `OAK-K0101` | accepted | A helper that a kernel reaches and that declares a generic function: for the statement, and for a `lane()` in a declaration that nothing instantiates (`56-kernels.md` §2). |
| `OAK-M0401` | accepted | A `try` in the tail block of a function declared in a body that returns a `Result` or an `Option`, generic or not (`10-syntax.md` §2d). |

Two kinds of program that `oak vet` accepted and the C compiler stopped
now build, and neither prints a diagnostic: a generic function of a body
with an array, a view or a span of its own parameter in its signature,
and a generic function of a body that nothing instantiates and that
declares a function (`90-backend.md` §9). The function around a generic
function that a body declares has a Lean extraction and is a WebAssembly
module, where each emitter refused the statement (`95-extraction.md` §4,
`91-wasm.md` §2.2).

### 2026-12-04: an instance is laid out by its results

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-T0304`, for the compiled lanes | accepted | An instance of an indexed sum type with a variant whose result names a parameter at another place than its own and whose payload names that parameter: `Rel[u8, i64]` for `Swap: A => Rel[B, A]`. The instance is laid out with the payload the checker types, an `i64` (`30-adts-patterns.md` §9.4, `90-backend.md` §5c), and every lane builds it. |
| accepted | `OAK-T0602` | Storage declared without a value whose first variant is such a variant, where the payload its result gives holds a refinement that zero does not satisfy: `r: First[u32, Pos]` with `Swap: A => First[B, A]` first. The check looked in the argument the declaration's order gives, a `u32`, and every lane held a `Pos` that is 0. |
| `OAK-T0602` | accepted | The same storage where the argument the declaration's order gives holds the refinement and the payload does not: `r: First[Pos, u32]`. |
| accepted | `OAK-T0801` | The same storage where the payload its result gives is a function type: `r: One[u32, (u32) -> u32]`. It passed `oak vet` and stopped the build in the C compiler. |
| `OAK-T0801` | accepted | The same storage where the argument the declaration's order gives is the function type and the payload is not: `r: One[(u32) -> u32, u32]`. |
| `OAK-T0304`, for the compiled lanes | `OAK-T0901`, for the compiled lanes | An instance whose variant's result gives its payload an argument that no compiled lane represents: `One[u32, E]` for `Swap: A => One[B, A]` and a struct `E` without fields. The value-type judgment (`20-types.md` §3.2) asks the argument at the place the result names the parameter, and no longer takes it for a phantom. Before `OAK-T0304` the instance was accepted and laid out with the `u32`. |
| accepted by a command that generates no code; `OAK-R0305` for the compiled lanes | `OAK-T0901` | The same instance at an argument the language gives no representation: `One[u32, any]`. |
| `OAK-T0304`, for the compiled lanes; accepted by a command that generates no code | `OAK-B0109` | A value of an instance whose variant's result gives its payload an argument that holds a borrow, `One[u32, []u8]` for `Swap: A => One[B, A]`, where a borrow may not be stored: returned from the function that owns what the view is of, or kept in an aggregate without a proven lifetime. The borrow checker's judgments of what a type stores (`50-borrowing.md`) ask the argument at the place the result names the parameter. Before `OAK-T0304`, `oak vet` accepted the program and the build stopped in the C compiler. |
| `OAK-T0304`, for the compiled lanes; accepted by a command that generates no code | `OAK-T0902` | A type that contains itself by value through the payload a result gives an argument: `Node: type = struct { next: One[u32, Node], k: u32 }` for `Swap: A => One[B, A]`. The check of recursive value types (`40-records.md` §13a) follows the argument at the place the result names the parameter. Before `OAK-T0304` the program was accepted, with the payload laid out as the `u32` of the declaration's order. |

`OAK-T0304` keeps its condition, a payload that is one type by the
equations of its result and another in the layout, and what is left of
it is a payload that names a parameter the result does not bind
(`Twice: B => Rel[A, A]`): its note names the parameter.

### 2026-12-03: a literal that no context types is held to the range of `int`

A literal with no context is an `int` (`25-type-inference.md` §3a), and
the checker held it to the range of `int` only where an operator passed
`int` down to it. Elsewhere the lanes read it at widths of their own: the
program that exits with 42 where `4294967295 > 0` holds exited with 42
built through C and with 7 built natively, with the theorem decided
(requests note, D53). A binding inferred from such a literal,
`x := 3000000000`, was accepted as well, and every command stored it
wrapped at the width of `int`: the built program, a session and
`oak prove`, which refuted `x > 0` for it. The type a context gives a
literal stays the literal's as well: the rewrite that removes identity
operators took the context of a literal away, and a build refused
programs that `oak vet` accepts. No code is new.

| Was | Is | Condition |
| --- | --- | --- |
| accepted | `OAK-T1501` | A literal that `int` does not hold where the checker gives it the type `int` for want of a context: the first operand of a comparison between literals, wherever it stands (a body, an assertion, a theorem, an operand of `&&`), a literal under a minus (the negated value is what must fit: `-2147483648` is an `int`), the initializer of an inferred binding, an element of an inferred list, an arm of an inferred conditional, an operand of `assert_eq` or `assert_ne` beside an `int`, a discarded value, an argument of a method whose parameter is an `int`. The diagnostic stands at the literal and says `literal 4294967295 does not fit in type int`, as it did under an arithmetic operator. A literal that a context types in the end is held to that type, as it was. |
| `OAK-R0302` | `OAK-T1501` | A claim over a negated literal past the range of `int` that nothing gives a type, `static_assert(-4294967295 < 0)`. It was a claim that cannot be decided, a negation with two values (`40-records.md` §6b). |
| `OAK-T0501`, for the compiled lanes | `OAK-T1501` | A top-level binding without a written type whose literal `int` does not hold, `k := 4294967295`: the checker's refusal comes before the last gate's, which asks for a type annotation (`90-backend.md` §5b). |
| accepted by `oak vet`; `OAK-T1501` or `OAK-T1103` in a build, under `optimizer failed` | accepted | An identity operator (`+ 0`, `- 0`, `* 1`, `/ 1`, `\| 0`, `^ 0`, a shift by zero) whose other operand takes its type from the zero or the one: `-(0 + 1)` beside a `u8`, `(u32(0) \| ^4294967294) == u32(1)`, `u64(1) * 4294967295 == u64(0) + 4294967295`, `y := u64(0) + 5` followed by `y > u64(1)`. The rewrite that removes identities kept the operand and removed what typed it, and the check of the rewritten program read a negated literal, a complement of an `int`, a literal held to `int`, a binding that is an `int`. The identity is left as written (`25-type-inference.md` §3a). |

### 2026-12-03: a constant initializer that has no value

`oak vet` accepted a top-level binding whose initializer has the form of a
constant and no value, and every build refused it: the checker evaluates
no initializer, and the code generator found the failure when it came to
the declaration (requests note, D53). No code is new.

| Was | Is | Condition |
| --- | --- | --- |
| accepted by `oak vet`; `OAK-T0501` from the code generator in a build | `OAK-T0501`, for the compiled lanes, in the `values` phase | A top-level binding whose constant initializer has no value (`60-effects-allocation.md` §10a, `90-backend.md` §5b): a division or a remainder by a constant zero, a shift by a constant count of the width, a float truncated outside its target, and a read of an earlier constant that is a string, a record, an array, a view of a list or a function. `oak vet` and every build print one diagnostic for a binding, at its place, in the code generator's words, once the other gates have passed. A check that generates no code reports nothing, as it did. |
| accepted by `oak vet`; refused by the C compiler in a build | `OAK-T0501`, for the compiled lanes, in the `values` phase | A top-level binding whose initializer reads a value of `uint`, `uptr` or `ptr` from an earlier binding, alone or under `&`, `\|` or `^`: `second: uint = first`. The generated C named the type, which it does not declare (`use of undeclared identifier 'uint'`). |

The text of one refusal changes with no change of code. The operators of
a `u128` binding are evaluated before they are written
(`90-backend.md` §8a), so one that traps is told as every other is:
`global big does not fold for later initializers: shift count out of
range: 200` is `global initializer (u128(1) << (u128(100) + u128(100)))
does not fold: shift count out of range: 200`.

### 2026-12-03: instances of indexed sum types

No value of `Expr[Bool]` is an `Int` when `Int` is declared to produce
`Expr[i64]` (`30-adts-patterns.md` §9). Two programs made such a value, or
laid one out wrongly, and passed `oak vet`:

| Was | Is | Condition |
| --- | --- | --- |
| accepted | `OAK-T0303`, for every command | Storage declared without a value whose zero value holds an instance of an indexed sum type that excludes its first variant: `a: [2]Expr[Bool]`, `e: Expr[Bool]`, a record or a sum type that holds one, a binding of the package, the same in the body of a generic function at such an index. The storage held the excluded variant: a match that omits its arm, which the checker accepts as exhaustive, ended the built program in a trap, and `oak prove` decided theorems about the value of the last arm. Storage of an instance that has its first variant, and storage with an initializer, are accepted as they were. |
| accepted | `OAK-T0304`, for the compiled lanes | An instance of an indexed sum type with a variant whose result names a parameter at another place than its own and whose payload names that parameter: `Swap: A => Rel[B, A]` at `Rel[u8, i64]`. The checker types the payload by the result's equations, an `i64`, and the instance was laid out with the payload its arguments give, a `u8`: the compiled lanes stored 300 as 44, or stopped in the C compiler where the two types are not both scalars. A session and `oak prove` run the program with the checker's type, as they did. An instance for which the two types are one is accepted as it was. |

Two kinds of program that `oak vet` accepted and no build built now
build, and neither prints a diagnostic. A constructor whose result fixes
every index, where no position types it (`x := Expr.Int(5)`, the value a
match inspects, an element of an inferred array, an arm of a
conditional), stopped in the C compiler on a constructor the program's C
does not declare. A program with an instance of an indexed sum type and
one identity the canonical rewrite removes (`b && true`) was refused by
the build's own validation, with `OAK-T0301` at the declaration.

A top-level binding of an instance that excludes its first variant has
two refusals, by whether it has a value: `OAK-T0303` without one and, for
the compiled lanes, `OAK-T0501` with one, since a variant of a sum type is
no constant initializer (`60-effects-allocation.md` §10a). Each told the
program to write what the other refuses: "write an initializer", and "a
binding of a sum type is given its value in a function". Both now name
the other, say that the compiled lanes have no top-level declaration of
the type, and say what is left: the binding declared in a function, or
static storage of a type that has its first variant. `OAK-T0501` reads as
it did at every other binding.

### 2026-12-03: what `oak vet` accepts a build does not refuse

Nine things were left by the changes of 2026-12-01 to 2026-12-03 in which
`oak vet` accepted a program a build refused, a message showed a spelling
or a place of the compiler's, or an analysis charged a declaration no
checker typed (requests note, D48). No code is new. Three diagnostics
print another code, four are errors where they were warnings or accepted,
and the rest are programs that build, or are accepted, where they were
refused.

| Was | Is | Condition |
| --- | --- | --- |
| a warning `OAK-T0501` of `oak vet`, which accepted the program; `OAK-T0501` from the code generator in a build, at a line of no file | `OAK-T0501`, for the compiled lanes, in the `values` phase | A top-level binding whose initializer is no compile-time constant: a read of a binding declared later, a call, an intrinsic, a variant of a sum type (`60-effects-allocation.md` §10a, `90-backend.md` §5b). `oak vet` and every build print one diagnostic, at the binding, in its file, naming it as the program wrote it, once the other gates have passed. A check that generates no code keeps the warning. |
| accepted by `oak vet`, with no warning; `OAK-T0501` from the code generator in a build | `OAK-T0501`, for the compiled lanes, in the `values` phase | A top-level binding whose initializer applies an operator the program binds to a function, over constants: `c: Vec = p + q` with `operator(+) add` (`10-syntax.md` §14). The judgment of a constant read it as arithmetic. A check that generates no code reports the warning it reports for any initializer that is no constant, where it reported nothing. |
| accepted by `oak vet`, with no warning; `OAK-T0501` from the code generator in a build | `OAK-T0501`, for the compiled lanes, in the `values` phase | A top-level binding without a written type whose type is `int`, `k := 42` (`90-backend.md` §5b, §6a). The message is the code generator's, `global k needs a type annotation for static storage`. A check that generates no code reports nothing, as it did. |
| accepted | `OAK-T1003` | A local, or a parameter of a function declared in a body, that repeats a name in scope, in a function with an early return above it (`10-syntax.md` §2e). Every lane built the program; without the return it was `OAK-T1003`. |
| `OAK-M0107` | `OAK-M0116` | A nested module under the name of a compiler-known library, `module arm64 { ... }` (`83-modules.md` §3.5). The message was that of an import alias the program did not write. An alias the program writes keeps `OAK-M0107`. |
| `OAK-T0000` | `OAK-T1001` | A uniform call whose label names no function, `v.norm()` (`10-syntax.md` §13). Under a declaration that takes the name of a compiler-known library, `arm64.rev32(x)` with a record type `arm64`, a note says that the call is not the library's (`92-ffi.md` §2). |
| `OAK-E0107`, `OAK-E0101`, `OAK-E0103` | accepted | A clause on a function whose body declares a generic function that nothing instantiates, or a function with an extensible-record parameter that nothing calls, which calls what the clause excludes (`60-effects-allocation.md` §2). The path of a refusal through an instance names the instance. |
| `OAK-T1001`, in a build | accepted | A helper that reads a name above its own declaration of it, or outside the function that has it for a parameter (`10-syntax.md` §3): `a: f64 = min(4.5, 2.0)` above `min: f64 = 5.0`. `oak vet` accepted the program, and `oak build`, `oak build --native` and `oak run` said `undefined variable: __inl1_l_min` at `inline:f:1:3:12`. |
| `typecheck failed` or `borrowcheck failed`, with an error of the expanded program | `OAK-I0001` | An error that only the program with its helpers expanded has (§13). |

The texts of three diagnostics change with no change of code: `OAK-M0108`
names the identifier and the sequence as the program wrote them (§4), the
code generator's `OAK-T0501` for an initializer it cannot evaluate names
its binding as written, in its file (§10), and `OAK-T1003` for a binding
that the lowering of early returns spelled apart names it as written.

### 2026-12-03: names of types, types and methods of a body, accessors that nothing types

Five shapes passed `oak vet` and had no meaning for a build: the name of a
type where a value stands, the name of a value where a type is written, a
type declared inside a body, a field accessor that no position types, and
a method the C backend has no function for.
Each stopped in the C compiler on a name the program never wrote, or in
the code generator, and one built a program that calls another method than
the one a session and `oak prove` call. Each is a restriction of the
compiled lanes now (`90-backend.md` §5b): `oak vet` and a build report it
where it is written, and a session and `oak prove` run the program as they
did. What the language says of each is not settled.

| Was | Is | Condition |
| --- | --- | --- |
| accepted | `OAK-T1001`, for the compiled lanes | The name of a declared record, of a composition, of a refinement or of an interface, the alias `byte`, or a type parameter, where a value is evaluated or assigned: `P` on a line of its own, `x := P`, `take(P)`, `P == P`, `P = v`. The C compiler stopped on an undeclared identifier. A session and `oak prove` evaluate the name to nothing, as they did. The name of a sum type, of a generic type or of a primitive type there is `OAK-T1001` for every command, as it was. |
| accepted | `OAK-T1001`, for the compiled lanes | A field of a record literal whose value is the spelling of a primitive type that no binding has: `{ q: u32 }` on a line of its own, `W { f: u32 }`. The checker reads the field as the type, which is how a session shows a shape; the C compiler stopped on `oak_id_u32`. |
| accepted | `OAK-T1002`, for the compiled lanes | The name of a local, a parameter, a binding of the package or a function where a type is written: `y: x = 1` with `x: u32`, `use: (v: G): u32`, `[2]x`, `Box[x]`. The checker reads the type of the value, and the C compiler stopped on a type the program's C does not declare. A session and `oak prove` run the program with the value's type, as they did; a layout query, `size_of[x]()`, builds as it did. |
| accepted | `OAK-C0303`, for the compiled lanes, in the `layout` phase | A type declared inside a body that the program names. The C compiler stopped on an undeclared `oak_P`, and for a sum type the code generator ended in a panic (`OAK-I0001`). A type that a body declares and nothing names builds, as it did. |
| accepted | `OAK-C0304`, for the compiled lanes | A method whose receiver type is not the name of a declared type, `fn (v: []u8) total()`. The C compiler stopped on a marker. No call can name such a method. |
| accepted by `oak vet`, refused by a build without a code | `OAK-C0304`, for the compiled lanes | A method that declares a type parameter (`codegen: generic function get requires supported explicit specialization`). |
| accepted | `OAK-C0304`, for the compiled lanes | A method declared inside a body that a call names. The build called the method the package declares for the receiver, where a session and `oak prove` call the body's, or stopped in the C compiler where the package declares none. |
| `OAK-T0000` | `OAK-T1005` | A binding inferred from a field accessor alone, `get := .name` (`10-syntax.md` §12). The message is the one it was. |
| accepted | `OAK-T1005`, for the compiled lanes | A field accessor that no position gives a function type, where it is evaluated for nothing (`.name` on a line of its own, `_ = .name`, a field of a record that stands as a statement), where a match inspects it, and in a binding inferred from an array of accessors. The C compiler stopped on a marker. |

### 2026-12-03: a file given alone and its directory

A file given to a command by itself is the root package of one file
(`83-modules.md` §2), and it took a way of its own to the compiler: one
whose only imports are `import(std)` and `import(testing)` compiled
without the package loader, and one that imports a package by path as the
root of a session. Neither was the way of the directory that holds the
file, so the two could be told different things. A file is loaded as its
directory is now (`115-tooling.md` §1), and what a command says of a file
is what it says of the directory that holds only that file: the rows
below are what changed for the file. No code changed its number or its
meaning.

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-T0000`, `unknown statement type: *ast.ModuleDeclaration`, and `OAK-T1001` at each use of the module | accepted, or the module's own diagnostic (`OAK-M0105`, `OAK-M0106`, `OAK-M0107`, `OAK-M0110`, `OAK-M0116`) | A nested module (`83-modules.md` §3.5) in a file that imports no package by path, on `oak vet`, `oak build`, `oak run`, `oak prove`, `oak mod api` and the single-file mode. |
| `OAK-M0108` | `OAK-M0116` | A nested module whose name holds the reserved sequence (`module a__b`), in such a file: the name is no package name (`83-modules.md` §3.5), which the loader says of the module before the spelling is read, as for a directory. |
| accepted | `OAK-M0103` | A package clause that names no package (`package Main`, a name that holds `__`) or stands twice, in a file that imports no package by path. Nothing read the clause. |
| accepted | `OAK-M0305` | A generic package clause, `package main[T]`, on such a file: a generic package is not the root of a build. |
| `OAK-T1002`, `unknown type type` | accepted | A record shape with a type member, the signature of a sealed import (`83-modules.md` §6.3), in such a file. |
| accepted | `OAK-M0112` | Such a file below an `oak.mod` that does not parse, whose `steady` entry names no function of the file's package, or that requires a module the build cannot locate. The manifest was not read, and its requirements are resolved before anything asks what the file imports: a file that imports nothing is refused in a project whose dependencies are not fetched. |
| accepted | refused by the profile of the manifest above the file | A warning of such a file in a module whose manifest says `profile strict` (`85-discipline.md` §1). |
| accepted | `OAK-T1003` | A declaration of such a file under a name of the core prelude (`Option`, `Result`), in a file that names `is_valid_utf8` or `str_from_utf8`: the builtin loads `utf8`, and that the prelude (`83-modules.md` §9). A name of the prelude that such a file uses without a declaration is accepted, where it was `OAK-T1002`. Whether the builtin should bring the prelude is not settled. |
| accepted | `OAK-M0118` | A fluent builder call (`.append_text`, `.append_u64`, `.finish_text`) without `import("strings")`, in a file that imports no package by path and names `is_valid_utf8` or `str_from_utf8`: with the library package the builtin loads, the sugar resolves to packages (`83-modules.md` §9). The same call without the builtin is the flat function of `import(std)`, as it was. |
| `OAK-T1002`, `unknown type` | `OAK-M0117` | A type that only a standard library package exports (`TextBuilder`), in a file that imports no package by path, does not import `std`, and names `is_valid_utf8` or `str_from_utf8`: with a library package loaded the diagnostic names the import to add (`83-modules.md` §3.4). |
| `OAK-M0112`, `steady entry ... names a package this module does not contain` | accepted | A file that imports a package by path, in a module whose manifest has a `steady` entry for the package of the file's directory. The file was the package `<module>/repl`. |
| none: a plain error (`import: unsupported module "host"`, `import: only unaliased import(std) and import(testing) are supported`) | accepted, or the loader's diagnostic for the import (`OAK-M0101`, `OAK-M0102`, `OAK-M0107`, `OAK-M0111`) | A file that imports a package by path, on `oak prove`, `oak prove --explore`, `oak mod api` and the single-file mode, which compiled every file without the loader. |
| a place without a file, `3:5:` | `main.oak:3:5:`, the file as the command was given it | Every diagnostic of the phases after the loader, for a file that imports no package by path. A file that imports one was named already (section 2). |
| the phase `typecheck`, or `source` | the phase `modules` | A function under the name of a primitive type (`OAK-T1003`) and a file that is not UTF-8 (`OAK-S0501`), for such a file: the loader reports both, as for a directory. |

One thing changed for a directory: a trapping arithmetic call
(`u8_trapping_add`) names the file it was written in when it stops the
built program, where it named the directory of the package.

Three ways to the compiler still take a text without the loader: a
package without a package clause under `oak test` and `oak prove`, whose
files are joined into one source (`110-testing.md`); `oak prove
--certify`, `--synthesize` and `--solver self`, which take one
self-contained file; and `oak build --generated`. Such a source is one
package of one text, and what needs the loader is refused in it where it
stands, with a code of its own:

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-T0000`, `unknown statement type: *ast.ModuleDeclaration` | `OAK-M0119` | A nested module in a source that is compiled without the package loader. |
| none: a plain error (`import: unsupported module "host"`) | `OAK-M0119` | An import of a package by path in such a source. |
| none: a plain error (`import: only unaliased import(std) and import(testing) are supported`) | `OAK-M0111`, `OAK-M0101` | A bootstrap import that is bound or sealed, and an import without a path, in such a source: the loader's diagnostics for the same imports. |

The refusal names the module and quotes the import's path as the program
wrote them (section 4). An import that follows a declaration is refused
for where it stands alone (`OAK-M0111`), as the loader refuses it in a
file.

### 2026-12-02: a generic function declares no kernel, no dispatch and no laws

A `(kernel)` marker, a `dispatch` clause and a `laws` clause were accepted
on a generic function and dropped: a specialization is an ordinary
function, so `oak build --metal` said that the program declares no
kernels, the C held no dispatch table, and no backend had the law. The
three are refused where the function is declared (`20-types.md` §11.2).
The refusal landed earlier the same day without a code and printed the
fallback until this change.

| Was | Is | Condition |
| --- | --- | --- |
| accepted, then `OAK-T0000` | `OAK-T1008` | A `(kernel)` marker on a function that declares a type or const parameter. Region parameters are not counted. |
| accepted, then `OAK-T0000` | `OAK-T1008` | A `laws` clause on a generic function. |
| accepted, then `OAK-T0000` | `OAK-T1008` | A `dispatch` clause on a generic function. |
| accepted where the two signatures were spelled alike, then `OAK-T0000` | `OAK-T1008` | A `dispatch` clause that names a generic function as a realization. |

### 2026-12-02: a checked form finds its variants by name

A checked conversion and a checked arithmetic function give a value of the
program's `Result`, and each lane chose the variant in its own way: by
position, by what the variant holds, by name. With `Err` declared before
`Ok` the built program said `Ok` where `oak prove` said `Err`. The rule is
one for every lane: `Ok`, `Err` and `Overflow` are found by name
(`20-types.md` §11.1), and a form whose types lack them is refused where
it stands. Beside it, a type declared as its own name passed `oak vet` and
stopped in the C compiler; it is a restriction of the compiled lanes,
reported with the types they cannot lay out (`90-backend.md` §5). And the
value of a record literal's field that is an identifier spelled like a
primitive type is the binding of that name, at the binding's type
(`83-modules.md` §3.4): the checker read it as the type.

| Was | Is | Condition |
| --- | --- | --- |
| accepted | `OAK-T1107` | A checked form in a program whose `Result` has no variant `Ok` or `Err` (`Result[T, E]: type = Bad: E \| Good: T`), whose `Ok` or `Err` holds the other type parameter, or whose `Overflow` has no variant `Overflow` or one with a payload. The C backend took the variants by what they hold and built the program, the interpreter took them by position, and the Wasm lane refused it. |
| accepted, or `OAK-T1002` at a pattern | `OAK-T1107` | A checked form in a program that declares no `Result` or no `Overflow`. A form whose value was matched was `ADT type Result not found` at the pattern; one whose value was discarded passed `oak vet` and stopped in the C compiler on a marker. |
| accepted | `OAK-T0902`, for the compiled lanes, in the `layout` phase | A type declared as its own name, `Overflow: type = Overflow`. The C compiler stopped on a typedef of the type to itself. The checker, a session and `oak prove` keep a program that declares it, as they did; what the form is, is not settled. |
| accepted | `OAK-T1101` | A record literal's field whose value is a binding spelled like a primitive type, of a type the field does not take: `P { x: u8 }` with a parameter `u8: u64` and a field `x: u8`. The field was typed by the spelling, the built program kept the low eight bits of the value, and the interpreter left the field out. |
| `OAK-T1101` | accepted | The same field with a binding spelled `i32` of the field's own type, which was `field x expects u32, got i32`. |
### 2026-12-02: a return in a block statement, a statement that is a record

`return e` leaves the function from anywhere in its body (`10-syntax.md`
§2e), and a block statement is in the body. In a function that yields a
value a return in one was refused, because the lowering left the block
that held it a statement, whose value is `()`. For an unsafe block the
lowering did more: it moved what follows the block into it, where the
checker read it as unsafe code. A record literal that names no type and
stands as a statement was written as C that does not compile. And the
diagnostic of a body that ends without a value keeps its code and its
words, and stands where the body ends.

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-T1101` | accepted | A `return` with a value in a bare block, an `order` block or an unsafe block of a function that yields a value: `function f: expected return type u32, got ()`, or `match arm: expected type u32, got ()` where the block stood in an arm. |
| accepted | the code of the form, `OAK-F0107` for a foreign borrow | A form that is admitted only inside an unsafe block, written after an unsafe block that holds a return. The lowering had moved it into the block, and the program built and ran. |
| accepted by `oak vet`, refused by the C compiler | accepted | A record literal that names no type, standing as a statement, `{ q: x }` on a line of its own. Its fields are evaluated in the order written (`10-syntax.md` §4c). |
| `OAK-T1101` at the function's name, or at the opening of an arm | `OAK-T1101` where the body ends | A body, a function literal or an arm that yields `()` where a value is required. The diagnostic stands at the last statement, and at the block that a path leaves without a return. |

### 2026-12-01: a name means what is in scope where it is written

A declaration of a package is in scope in the whole package
(`83-modules.md` §2), and a name in a function declared inside a body
means what it meant where the function is declared (`10-syntax.md` §3),
for a generic function as for one that is not (`20-types.md` §11.2). The
programs below were refused, or accepted with another meaning; a call of
a constrained generic function from above its declaration, which was
accepted and stopped in the C compiler, builds and has no row.

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-T0101`, `OAK-T0000` | accepted | An interface declared below a generic function that names it as a constraint (`OAK-T0101`), or below a call of that function (`constraint requirement ... not found`, under the fallback code). |
| `OAK-T0000` | accepted | A function with a region parameter declared inside a body, `same[R]: (w: View[Rec, R]): View[Rec, R]` (`cannot infer type parameter R`, under the fallback code): the region is erased as it is at package level (`50-borrowing.md` §8c). |
| `OAK-B0109` | accepted | A function declared inside a body that returns a borrow of its parameter, in a region its signature names or elides: it has the contract a function of the package has. |
| `OAK-T1001` | `OAK-T0401`, for the compiled lanes | A generic function declared inside a body reads a binding of the function around it (`60-effects-allocation.md` §11). Every command refused it for an undefined name. A session and `oak prove` run it, as they run the function that is not generic. |
| accepted | `OAK-T0401`, for the compiled lanes | The same function when nothing calls it: its body was not read. |
| `OAK-T1001` | accepted | A generic function declared inside a body calls a function declared before it in that body. |
| accepted | `OAK-T1001` | A generic function declared inside a body names a generic function that the body declares after it, where the package has none of that name. Its instance called the later declaration; the function that is not generic was refused as it is now. |
| `OAK-T0401` | accepted | A function declared inside a body, or a function literal, reads a member `p.x` beside a binding `x` of the function around it: the label after a dot reads no binding. |
| accepted | `OAK-D0101` | A recursion that goes through a function of the package which a function of a body calls by a name the body declares after it (`85-discipline.md` §2): the call was read as a call of the body's declaration, and the recursion was not seen. |
| `OAK-T0401`, for the compiled lanes | accepted | A function declared inside a body calls an extern binding declared before it in that body: the binding is the foreign function for the rest of its block, and a function to what follows it (`10-syntax.md` §3). |

### 2026-12-01: codes for the fallback diagnostics programs meet most

Most of the fallback diagnostics `oak vet` printed over the programs of
the v1 review, the corpus, the examples and the tour were of a few classes,
the first mistakes of a newcomer among them (v1 road map, `tools-cli`
DG-15). Each of those classes now prints a code. Where the registry had the
class already, the diagnostic prints that code; a class without one takes a
new code. No message changed but one: a condition of `c ? a | b` that is
not `Bool` was reported as a literal pattern of the wrong type, which the
program did not write, and now says that the condition must be `Bool`.

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-T0000` | `OAK-T0902` | A type that stores itself by value (`recursive value type ... has infinite size`). |
| `OAK-T0000` | `OAK-T1101` | A value of another type than its position requires, at these positions: an assignment to a variable, a field or an element (a narrowing one too), a match arm, a field of a record literal, an index or a slice bound, a literal pattern, and an element of an array literal whose signedness is not that of the elements before it. |
| `OAK-T0000` | `OAK-T1102` | The condition of a Bool conditional `c ? a \| b` that is not `Bool`. |
| `OAK-T0000` | `OAK-T1103` | Operands of mixed signedness (`cannot mix signed and unsigned types`), the operand of a prefix operator (`!`, `-`, `^`), and `%` on floating-point operands. The mixed signedness of array elements is `OAK-T1101`: one message was printed for the two. |
| `OAK-T0000` | `OAK-T1104` | An index, a slice or a field of a value whose type has neither elements nor fields, read or assigned. |
| `OAK-T0000` | `OAK-T1105` | A numeric conversion that its form does not perform: `cannot widen`, `invalid narrowing`, `invalid reinterpretation`, and the constructor and `round` rows of the floating-point types. |
| `OAK-T0000` | `OAK-T1301` | A record literal that names a field the record lacks. |
| `OAK-T0000` | `OAK-T1601` | `break` outside a loop. |
| `OAK-P0000` | `OAK-P1001` | A required token that is not next, at these sites: `fn` in an interface, the separator after a field of a record literal, the `:` before a variant's payload, the `:` or `->` before a result type, the clause after a declaration's type, the `->` after a parenthesized list of types, an item of a list. |
| `OAK-P0000` | `OAK-P1010` | A type that is required and does not begin (`unexpected token in type expression`, and the definition of a type declaration). |
| `OAK-P0000` | `OAK-P1011` | A `return` that the rules of early return refuse. |
| `OAK-P0000` | `OAK-P1012` | A third arm after the two of a Bool conditional. |
| `OAK-M0112` | `OAK-S0501` | A source file of a package that is not valid UTF-8. `OAK-M0112` is a defect of a manifest or of the module graph alone. |
| none: a plain error | `OAK-S0501` | A single source file that is not valid UTF-8. It names the line and column of the first byte that is not. |
| none: a plain error | `OAK-M0118` | Library sugar that resolves to a member of a standard library package the program does not import: a fluent builder call, at the name after the dot, and the code generated for a derived codec or a typed text literal, at the clause that asked for it. |
| none: a plain error | `OAK-T1003` | A declaration under a name of the spliced standard library, at the name (`83-modules.md` §9: Oak has no shadowing). |

`OAK-P1008` and `OAK-P1009` were held for a change in review and are not
among these. That change is the parser's limits (`10-syntax.md` §15):
`OAK-P1008` is new with it and replaces no code, and `OAK-P1009`, held for
the limit on the number of syntax errors, was not needed, because that
limit is a note on the last error, and is retired without having been
printed.

### 2026-12-01: a store that reaches no binding

A store into a value that has no name passed `oak vet` and stopped in the
C compiler on a marker. It is a restriction of the compiled lanes now
(`90-backend.md` §5b, §8): `oak vet` and a build report it, and a session
and `oak prove` run the program as they did. A store whose place crosses a
span builds.

| Was | Is | Condition |
| --- | --- | --- |
| accepted | `OAK-T1106`, for the compiled lanes | A store whose place is not rooted in a name and crosses no span: `(flag ? a \| b)[i] = v`, `pick(a)[i] = v`, `make().n = v`. The C compiler stopped on a marker. A session and `oak prove` store into the array a conditional selects and into a copy of what a call returns, as they did; what the store means is not settled. |

### 2026-12-01: function values that passed `oak vet` and did not build

Some programs were accepted by `oak vet` and had no meaning for a build,
and each now has a code where it is written. The other programs of the same
kind build (`90-backend.md` §9). Three of the conditions are restrictions
of the compiled lanes (`90-backend.md` §5b): `oak vet` and a build report
them, and a session and `oak prove` run the program as they did.

| Was | Is | Condition |
| --- | --- | --- |
| accepted | `OAK-T0401`, for the compiled lanes | A function declared inside a body reads a binding of the function around it (`60-effects-allocation.md` §11). The C compiler stopped on an undeclared function. A session and `oak prove` run it, as they did. |
| accepted | `OAK-T0401`, for the compiled lanes | A function literal reads a binding of the function around it that holds a function value. The C compiler stopped on an undeclared name in the lifted function. A session and `oak prove` run it, as they did. |
| accepted | `OAK-T1005` | A generic function is named as a value where no position gives it a function type, `f := identity` (`20-types.md` §11.2). The build stopped on `codegen: inferred callable f has no supported C signature`, with no code. In a position that gives a type the name is the instance, and where that printed a mismatch (`OAK-T1101`, or the fallback for a field and an arm) the program is accepted. A constrained generic function follows the same rule, and so does a function with an extensible-record parameter, whose name as a value was `OAK-T1001`, an undefined variable. |
| accepted | `OAK-T0104` | A constrained generic function is named as a value in a position whose type does not meet its contract, `f: (Line) -> i32 = sum_xy`. The C compiler stopped on an undeclared name. |
| `OAK-T0000` | accepted | `fs[i](x)` with a name for the index, which was read as a method call on the array: an index in callee position is a call of the element (`10-syntax.md` §13). |
| accepted | `OAK-T1104`, for the compiled lanes | A method named in brackets after a value of a sum type that declares it, `h[merge](g)`. The C compiler stopped on a marker. A session and `oak prove` call the method, as they did. |

### 2026-11-30: a generic function that is not specialized says why

Every reason a generic function had no specialization printed one message
under the type fallback, `cannot instantiate f: type arguments must be
mangleable concrete types`, at the call: a type argument without a name,
which the message is about, and equally a construct of the body, a name or
a type the copy of a specialization does not carry. Each reason now has
its own message under one code, at the construct in the function or at
the call for what the call gives (`20-types.md` §11.2).

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-T0000` | `OAK-T1007` | A generic function that is not specialized for a call (section 2.1). What no function written at those arguments would be accepted with keeps the fallback and has its own sentence: a length that is no length at the arguments (`[N-4]T` at `N = 2`), a type argument that is not passed to a function (a `Buffer`), and the instantiation limits (depth, count). |

### 2026-11-30: the size limit has its own code

A record with a field larger than the compiled lanes lay out was reported
as a record without a layout. The limit now holds for every type the
program lays out (`90-backend.md` §6b), under one code, and such a record
takes it.

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-R0305` | `OAK-R0306` | A record with a field, or a record as a whole, over the size limit of the target: more than 4294967295 bytes for a target with 32-bit pointers, 2^60 bytes or more for one with 64-bit pointers. `OAK-R0305` is a field with no established placement alone (`40-records.md` §6), which for a target with 64-bit pointers still includes an owned array of more bytes than a `u32` counts and fewer than 2^60. |

### 2026-11-30: one meaning for each code

`OAK-F0110`, `OAK-M0301` and `OAK-T0601` each had two constants and two
meanings (v1 review 2026-11, `diagnostics` finding 6). Each keeps the
meaning that is the older one (`OAK-F0110`, `OAK-T0601`) or by far the more
widely documented (`OAK-M0301`), and the other meaning takes the next free
number of its block. Three more diagnostics printed something that is not a
code of the registry, and now print one.

| Was | Is | Condition |
| --- | --- | --- |
| `OAK-F0110` | `OAK-F0116` | An extern binding that moves a `Buffer` without the shape of a custody transition (`92-ffi.md` §2.8.5). `OAK-F0110` is the `c.cstr` argument rule alone (`92-ffi.md` §2.5.3). |
| `OAK-M0301` | `OAK-M0305` | Generic package arity (`83-modules.md` §6.7). `OAK-M0301` is protocol declaration shape alone (`112-protocols.md`). |
| `OAK-T0601` | `OAK-T0605` | The operands of `assert_eq` and `assert_ne` (`85-discipline.md` §5). `OAK-T0601` is `==` or `!=` on a type without an equality alone (`30-adts-patterns.md` §14.1). |
| `OAK-0000` | `OAK-C0401` | A function declared without a definition that no asm unit provides (`94-assembler.md` §2). |
| `OAK-0000` | `OAK-C0000` | Every other report of the assembler stitcher and of the native backend (the sources `asm` and `native`), which have no code of their own yet. No family had claimed the two sources, so their fallback had no family letter. |
| `OAK-T0000`, with `OAK-S0401:` at the head of the message | `OAK-S0401` | Scalable vector locality (`93-simd.md` §4). The code was text in the message of a diagnostic whose code was the type fallback; it is now the diagnostic's code, and the message no longer spells it. |
| `OAK-LSP` | `OAK-C0000` | The diagnostic the language server publishes for an analysis that failed without a diagnostic of its own. |

No code that an `admit` directive may name (`OAK-B0110`, `OAK-B0122`,
`OAK-B0123`, `OAK-D0102`, `OAK-D0103`) changed.
