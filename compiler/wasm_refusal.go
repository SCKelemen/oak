package compiler

import (
	"errors"
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/opt"
)

// CodeWasmNotLowered reports a program the checker accepts and the
// core/wasm32 lane does not lower: a form outside the lane's profile
// (docs/spec/91-wasm.md). The lane said so in words of its own, with no
// code, no file and no line (found after the review, D98: 396 of the 684
// programs of the regression corpus, and 61 more that `oak vet` refuses
// and the lane refused in its own words).
const CodeWasmNotLowered = "OAK-C0305"

// wasmPlaced is a refusal of the lane with the declaration it is about:
// the function the lane was lowering, the top-level declaration it does
// not take. It reads as the refusal it carries.
type wasmPlaced struct {
	node ast.Node
	err  error
}

func (placed *wasmPlaced) Error() string { return placed.err.Error() }
func (placed *wasmPlaced) Unwrap() error { return placed.err }

// wasmRefusal makes the diagnostic of a program the lane does not lower
// (docs/spec/15-diagnostics.md sections 2 and 10): one code, the lane's own
// words, and the most exact place the refusal holds. That is the token of
// the form the lowering stopped at; else the clause of a call that stands
// in generated code; else the declaration the lane was lowering; else the
// file alone, for a refusal about the module as a whole (its exports, the
// number of its functions). An error that is a diagnostic already is the
// checker's and passes as it is.
func wasmRefusal(model *SemanticModel, err error) error {
	var rejected *DiagnosticError
	if err == nil || errors.As(err, &rejected) {
		return err
	}
	// The words are the lane's. The optimizer's artifact graph carries a
	// failure of the materialization under the key of its artifact, a name
	// and a digest that are no part of what the program is told.
	cause := err
	for {
		var task *opt.ArtifactTaskError
		if !errors.As(cause, &task) || task.Err == nil {
			break
		}
		cause = task.Err
	}
	message := modules.DemangleText(cause.Error())
	var d *diagnostic.Diagnostic
	var unsupported *optIRUnsupported
	var generated *optIRGeneratedCall
	var placed *wasmPlaced
	switch {
	case errors.As(cause, &unsupported) && diagnostic.TokenToRange(&unsupported.token) != (lsp.Range{}):
		d = diagnostic.NewDiagnosticFromTokenWithCode(&unsupported.token, "compiler", CodeWasmNotLowered, message)
	case errors.As(cause, &generated) && diagnostic.TokenToRange(&generated.token) != (lsp.Range{}):
		// The lane's words for the form, where the check of the lowering
		// spoke of its own record.
		what := "generated code"
		if generated.token.Generated.What != "" {
			what = "the code generated for " + generated.token.Generated.What
		}
		message = fmt.Sprintf("wasm: a call in %s that reads or writes memory is outside the OptIR profile: a checked memory call is recorded at a place in the source, and generated code has none of its own", what)
		d = diagnostic.NewDiagnosticFromTokenWithCode(&generated.token, "compiler", CodeWasmNotLowered, message)
	case errors.As(cause, &placed) && placed.node != nil && diagnostic.NodeToRange(placed.node) != (lsp.Range{}):
		d = diagnostic.NewDiagnosticFromNodeWithCode(placed.node, "compiler", CodeWasmNotLowered, message)
	default:
		d = diagnostic.NewDiagnosticWithCode(lsp.Range{}, "compiler", CodeWasmNotLowered, message)
	}
	if d.File == "" && model != nil && model.Tree != nil && model.Tree.File != nil {
		d.File = model.Tree.File.Path
	}
	return &DiagnosticError{Phase: "wasm", Diagnostics: []*diagnostic.Diagnostic{d}}
}
