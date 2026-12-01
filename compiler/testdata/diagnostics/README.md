# Compiler diagnostic corpus

Each `.oak` file is compiled through the public `Compilation.EmitC()` pipeline and must be rejected before C emission with the phase and stable code encoded in its filename.

Filename contract:

`<case>[.strict].error.<source|syntax|modules|typecheck|layout|static_assert|borrowcheck|discipline|effects|patterns|values>.<OAK-X0000>.oak`

A `source` case is a file the compiler does not read as text: its bytes are not valid UTF-8 (`OAK-S0501`), and the diagnostic names the line and column of the first byte that is not. The case is not text either, so an editor that normalizes encodings must leave it alone.

A `syntax` case is rejected by the parser, before any checking: its diagnostics are the parser's own, with the file, line and column of each. There is one case for every core syntax code (`OAK-P1001` to `OAK-P1007`, `OAK-P1010` to `OAK-P1012`), and one for a REPL directive in a source file. A case of a later phase keeps its statements inside a function, because a statement at the top level of a file is itself a syntax error (`OAK-P1007`).

A `modules` case is a file that compiles alone and breaks an import rule of a file (`docs/spec/83-modules.md` §3): the check stage reports it before the library is spliced in, at the import, with the file, line and column. A program that imports a package by path is loaded as a package and is not a case of this corpus; `compiler/e2e_modules_test.go` and `compiler/import_rules_test.go` hold those.

A `values` case is a program the language admits and the code generator does not represent (`docs/spec/90-backend.md` §5b): the phase of a rejection that consists of those restrictions alone. A program that also has an error of the language's is a `typecheck` case.

Use `.strict` only when the diagnostic is intentionally warning-severity in the default profile and becomes rejecting under the strict zero-warning profile.

`TestDiagnosticCorpusCoversStableTypeDiagnostics` requires every exported stable typechecker diagnostic in the T010x/T020x/T030x families to have at least one source-level public-pipeline witness.

Two tests hold every diagnostic of the corpus to what any diagnostic owes its reader (`diagnostic_hygiene_test.go`). `TestDiagnosticCorpusErrorsNameAPlace` fails on an error without a line and column, unless its code is on the short list there with the reason. `TestDiagnosticCorpusPrintsNoInternalText` renders each diagnostic as the commands print it and fails on a name with two adjacent underscores, which only the compiler can spell, on a formatting verb left without its value (`%!s(<nil>)`), and on the symbol the checker chose for an instance of a generic declaration in that case (`Opt_u8`, where the source writes `Opt[u8]`). A case added for one diagnostic is checked for both.

The `layout` and `static_assert` cases are the layout stages' diagnostics over instances of generic declarations (`OAK-R0302`, `OAK-R0303`, `OAK-R0304`, `OAK-R0305`, `OAK-R0306`, `OAK-R0307`): each names the instance as the source applies its template, in its title, notes and help line.
