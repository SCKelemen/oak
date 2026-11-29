package compiler

// FFI symbols against the names of the generated C (docs/spec/92-ffi.md
// sections 2.3 and 2.9, docs/spec/90-backend.md "C identifier mangling").
// A symbol the FFI binds is C's own spelling and is emitted as written: an
// `export("symbol")` wrapper is defined under it, an extern binding is
// declared under it. Every other name of the unit is the backend's to
// choose, so when the two meet, the FFI symbol is the one that cannot
// move, and cc would report the meeting as a redefinition or a syntax
// error. The C stage reports it at the declaration instead:
//
//   - a symbol that is a C keyword, a name the generated C defines, or a
//     name it keeps for itself under oak_ (codegen.FFISymbolClaim);
//   - an export that spells the C name of a function or of a top-level
//     binding, its own (`export("oak_answer") pub answer`) or another's;
//   - an extern binding that spells the C name of a top-level binding.
//
// The checker already rejects exports colliding with each other and with
// the root's implicit exports.

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/typechecker"
)

func checkExportInternalNames(root *ast.Program, packageName string) error {
	if root == nil {
		return nil
	}
	declared := codegen.DeclaredSymbols(root, packageName)
	var diags []*diagnostic.Diagnostic
	for _, statement := range root.Statements {
		fn, ok := statement.(*ast.FunctionStatement)
		if !ok || fn.Name == nil || fn.Receiver != nil || len(fn.TypeParams) != 0 {
			continue
		}
		switch {
		case fn.ExternSymbol != "":
			symbol := fn.ExternSymbol
			owner, taken := declared[symbol]
			claim := codegen.FFISymbolClaim(symbol, true)
			switch {
			case claim != "":
				d := diagnostic.NewDiagnosticFromNodeWithCode(fn.Name, "compiler", typechecker.CodeExternSymbolInvalid,
					fmt.Sprintf("extern symbol %q is %s", symbol, claim))
				d.AddHelp("an extern binding is declared in the generated C under the foreign symbol itself; bind a symbol the generated C does not use")
				diags = append(diags, d)
			case taken && !strings.HasPrefix(owner, "the function "):
				// A function of the program may be bound: the prototype
				// redeclares the definition, which C allows when they agree.
				d := diagnostic.NewDiagnosticFromNodeWithCode(fn.Name, "compiler", typechecker.CodeExternSymbolInvalid,
					fmt.Sprintf("extern symbol %q is the C name Oak gives %s", symbol, owner))
				d.AddHelp(fmt.Sprintf("the binding and the declaration would both declare %s; rename the top-level binding", symbol))
				diags = append(diags, d)
			}
		case fn.ExportSymbol != "":
			symbol := fn.ExportSymbol
			if claim := codegen.FFISymbolClaim(symbol, false); claim != "" {
				code := typechecker.CodeExportSymbolConflict
				if codegen.IsCKeyword(symbol) {
					code = typechecker.CodeExportInvalid
				}
				d := diagnostic.NewDiagnosticFromNodeWithCode(fn.Name, "compiler", code,
					fmt.Sprintf("export symbol %q is %s", symbol, claim))
				d.AddHelp("the export wrapper is defined in the generated C under the symbol itself; choose a symbol the generated C does not use")
				diags = append(diags, d)
				continue
			}
			owner, taken := declared[symbol]
			if !taken {
				continue
			}
			d := diagnostic.NewDiagnosticFromNodeWithCode(fn.Name, "compiler", typechecker.CodeExportSymbolConflict,
				fmt.Sprintf("export symbol %q is the C name Oak gives %s", symbol, owner))
			d.AddHelp(fmt.Sprintf("the export wrapper and the declaration would both define %s; choose a symbol no declaration's name produces", symbol))
			diags = append(diags, d)
		}
	}
	if len(diags) == 0 {
		return nil
	}
	return &DiagnosticError{Phase: "exports", Diagnostics: diags}
}
