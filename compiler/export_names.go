package compiler

// Export symbols against internal names (docs/spec/92-ffi.md section 2.9):
// the C backend names every function oak_<name> (oak_<package>_<name>
// outside the main package), and an `export("symbol")` wrapper is emitted
// beside the function under its own name. An export that spells a
// function's internal name — its own, as in `export("oak_answer") pub
// answer`, or another's — would define one C symbol twice, which cc
// reports as a redefinition. The C stage reports it at the export instead;
// the checker already rejects exports colliding with each other and with
// the root's implicit exports.

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/typechecker"
)

func checkExportInternalNames(root *ast.Program, packageName string) error {
	if root == nil {
		return nil
	}
	internal := map[string]string{}
	var exports []*ast.FunctionStatement
	for _, statement := range root.Statements {
		fn, ok := statement.(*ast.FunctionStatement)
		if !ok || fn.Name == nil || fn.Receiver != nil || len(fn.TypeParams) != 0 {
			continue
		}
		internal[codegen.CFunctionName(packageName, fn.Name.Value)] = fn.Name.Value
		if fn.ExportSymbol != "" {
			exports = append(exports, fn)
		}
	}
	var diags []*diagnostic.Diagnostic
	for _, fn := range exports {
		owner, taken := internal[fn.ExportSymbol]
		if !taken {
			continue
		}
		d := diagnostic.NewDiagnosticFromNodeWithCode(fn.Name, "compiler", typechecker.CodeExportSymbolConflict,
			fmt.Sprintf("export symbol %q is the C name Oak gives the function %s", fn.ExportSymbol, owner))
		d.AddHelp(fmt.Sprintf("the export wrapper and the function would both define %s; choose a symbol no function's name produces", fn.ExportSymbol))
		diags = append(diags, d)
	}
	if len(diags) == 0 {
		return nil
	}
	return &DiagnosticError{Phase: "exports", Diagnostics: diags}
}
