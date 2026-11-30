# Compiler diagnostic corpus

Each `.oak` file is compiled through the public `Compilation.EmitC()` pipeline and must be rejected before C emission with the phase and stable code encoded in its filename.

Filename contract:

`<case>[.strict].error.<syntax|typecheck|borrowcheck|discipline|effects>.<OAK-X0000>.oak`

A `syntax` case is rejected by the parser, before any checking: its diagnostics are the parser's own, with the file, line and column of each. There is one case for every core syntax code (`OAK-P1001` to `OAK-P1006`), and one for a REPL directive in a source file.

Use `.strict` only when the diagnostic is intentionally warning-severity in the default profile and becomes rejecting under the strict zero-warning profile.

`TestDiagnosticCorpusCoversStableTypeDiagnostics` requires every exported stable typechecker diagnostic in the T010x/T020x/T030x families to have at least one source-level public-pipeline witness.

`TestDiagnosticCorpusErrorsNameAPlace` (`diagnostic_hygiene_test.go`) holds every error of the corpus to what any error owes its reader: it fails on an error without a line and column, unless its code is on the short list there with the reason. A case added for one diagnostic is checked for this too.
