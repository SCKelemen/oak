package compiler

// Bindings the code generator has no storage for
// (docs/spec/90-backend.md §6a).
//
// Two types give the C backend nothing to declare a binding with: `()`,
// which has no storage, and an anonymous record shape, for which no
// representation is selected (docs/spec/40-records.md §4). The checker
// accepts a binding of either and the interpreter runs it. The C backend
// declared one `void x`, or an `i32` initialized from a call that returns
// nothing, and the other an `i32` initialized from a designated
// initializer list, and the C compiler refused the file.
//
// checkBindingLowering reports the binding after type checking and before
// any backend runs, as checkMatchLowering reports the match shapes
// (compiler/match_lowering.go): for a compilation that lowers for the code
// generator and for one that asks (WithCodegenChecks, which `oak vet`
// does). A compilation that only checks, or that extracts Lean, keeps the
// binding.

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/discipline"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/typechecker"
)

const (
	// CodeUnitBindingNotLowered reports a binding whose type is `()`, or an
	// array of it, which the code generator has no storage for.
	CodeUnitBindingNotLowered = "OAK-C0302"
	// CodeShapeBindingNotLowered reports a binding of an anonymous record
	// shape, or of an array of one, which the code generator has no layout
	// for.
	CodeShapeBindingNotLowered = "OAK-C0303"
)

// checkBindingLowering reports every binding, local or global, that the
// code generator has no storage for, once, at its name. The decision is
// made on the annotation the binding carries into the backend, the one the
// source wrote or the one the lowering writes from the checked type, by
// the procedure the backend's own guard uses
// (discipline.StorageOfBinding). A generic function is reported through
// its instances: the template itself is never lowered.
func checkBindingLowering(root *ast.Program, tc *typechecker.TypeChecker) []*diagnostic.Diagnostic {
	if root == nil || tc == nil {
		return nil
	}
	var diagnostics []*diagnostic.Diagnostic
	type site struct {
		pkg, file string
		at        lsp.Range
	}
	reported := map[site]bool{}
	for _, statement := range root.Statements {
		if fn, isFunction := statement.(*ast.FunctionStatement); isFunction && len(fn.TypeParams) != 0 {
			continue
		}
		walkNodes(statement, func(node ast.Node) {
			decl, isDeclaration := node.(*ast.VariableDeclaration)
			if !isDeclaration || decl == nil || decl.Name == nil {
				return
			}
			annotation := tc.LoweredDeclarationAnnotation(decl)
			var d *diagnostic.Diagnostic
			switch discipline.StorageOfBinding(annotation, decl.Value) {
			case discipline.UnitBinding:
				d = diagnostic.NewDiagnosticFromNodeWithCode(decl.Name, "compiler", CodeUnitBindingNotLowered,
					fmt.Sprintf("%s has type %s, which has no storage for the C backend to declare", decl.Name.Value, annotation.String()))
				d.AddHelp("write the expression alone, without a binding")
			case discipline.ShapeBinding:
				d = diagnostic.NewDiagnosticFromNodeWithCode(decl.Name, "compiler", CodeShapeBindingNotLowered,
					fmt.Sprintf("%s is bound to an anonymous record, which the C backend has no layout for", decl.Name.Value))
				d.AddHelp("declare the shape as a struct and name it in the literal")
			default:
				return
			}
			key := site{pkg: d.Package, file: d.File, at: d.Range}
			if reported[key] {
				return
			}
			reported[key] = true
			diagnostics = append(diagnostics, d)
		})
	}
	return diagnostics
}
