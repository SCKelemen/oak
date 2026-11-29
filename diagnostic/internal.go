package diagnostic

import "github.com/SCKelemen/oak/lsp"

// CodeInternalPanic is the code of a compiler panic reported at a command
// boundary (docs/spec/15-diagnostics.md §13.1): an invariant the compiler
// did not check. CodeInternalGeneric remains the fallback for an invariant
// failure that a phase detects and reports itself.
const CodeInternalPanic Code = "OAK-I0001"

// NewInternal returns an error diagnostic of the internal category
// (docs/spec/15-diagnostics.md §13). It is a failure of the compiler, not
// of the program, so it has no source position.
func NewInternal(code Code, title string) *Diagnostic {
	return newDiagnostic(lsp.Range{}, SeverityError, "internal", code, title)
}
