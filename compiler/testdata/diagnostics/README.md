# Compiler diagnostic corpus

Each `.oak` file is compiled through the public `Compilation.EmitC()` pipeline and must be rejected before C emission with the phase and stable code encoded in its filename.

Filename contract:

`<case>[.strict].error.<syntax|typecheck|borrowcheck|discipline|effects|patterns|values>.<OAK-X0000>.oak`

A `syntax` case is rejected by the parser, before any checking: its diagnostics are the parser's own, with the file, line and column of each. There is one case for every core syntax code (`OAK-P1001` to `OAK-P1007`), and one for a REPL directive in a source file. A case of a later phase keeps its statements inside a function, because a statement at the top level of a file is itself a syntax error (`OAK-P1007`).

A `values` case is a program the language admits and the code generator does not represent (`docs/spec/90-backend.md` §5b): the phase of a rejection that consists of those restrictions alone. A program that also has an error of the language's is a `typecheck` case.

Use `.strict` only when the diagnostic is intentionally warning-severity in the default profile and becomes rejecting under the strict zero-warning profile.

`TestDiagnosticCorpusCoversStableTypeDiagnostics` requires every exported stable typechecker diagnostic in the T010x/T020x/T030x families to have at least one source-level public-pipeline witness.

Two tests hold every diagnostic of the corpus to what any diagnostic owes its reader (`diagnostic_hygiene_test.go`). `TestDiagnosticCorpusErrorsNameAPlace` fails on an error without a line and column, unless its code is on the short list there with the reason. `TestDiagnosticCorpusPrintsNoInternalText` renders each diagnostic as the commands print it and fails on a name with two adjacent underscores, which only the compiler can spell, and on a formatting verb left without its value (`%!s(<nil>)`). A case added for one diagnostic is checked for both.
