package compiler

// Match shapes the code generator does not lower yet
// (docs/spec/90-backend.md §5a).
//
// The pattern algebra nests (docs/spec/30-adts-patterns.md §4):
// `.Some(.Ok(v))` is a pattern, the checker analyzes it, and the
// interpreter and the Lean extraction evaluate it. The C backend lowers a
// nested variant pattern to a guard that tests both tags, and a guard has
// nowhere to declare a name: a binding under the nested variant is the one
// pattern shape it does not lower (discipline.NestedBinding, the decision
// procedure the backend's own guard shares). The backend said so itself,
// while it generated code, so `oak vet` accepted a program that `oak build`
// then refused, with a message that had no code.
//
// checkMatchLowering reports the shape after type checking and before any
// backend runs. It applies to a compilation that lowers for the code
// generator (Compilation.Lower: emitted C, a native object, an executable)
// and to one that asks for it (WithCodegenChecks, which `oak vet` does). A
// compilation that only checks, or that extracts Lean, keeps the pattern.

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/discipline"
	"github.com/SCKelemen/oak/lsp"
)

// CodeMatchShapeNotLowered reports a match arm whose pattern binds a name
// under a nested variant pattern, which the code generator does not lower
// yet.
const CodeMatchShapeNotLowered = "OAK-C0301"

// WithCodegenChecks returns a compilation that is held to what the code
// generator lowers, whether or not it generates code: Check also reports
// the match shapes of checkMatchLowering, the value types no compiled lane
// represents (compiler/value_types.go) and the records without a layout
// (compiler/record_layouts.go). `oak vet` asks for it, so that it accepts
// no program `oak build` then refuses for one of them.
func (comp Compilation) WithCodegenChecks() Compilation {
	comp.codegenChecks = true
	return comp
}

// checkMatchLowering reports every match arm that binds a name under a
// nested variant pattern, once, at the binding. A generic function is
// reported through its instances, whose tokens are the template's: the
// template itself is never lowered, whether the package declares it or a
// body does (templateOfBody).
func checkMatchLowering(root *ast.Program) []*diagnostic.Diagnostic {
	if root == nil {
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
		walkLoweredNodes(statement, func(node ast.Node) {
			match, isMatch := node.(*ast.MatchExpression)
			if !isMatch || match == nil {
				return
			}
			for _, arm := range match.Arms {
				if arm == nil {
					continue
				}
				pattern, isVariant := arm.Pattern.(*ast.VariantPattern)
				if !isVariant || pattern == nil {
					continue
				}
				binding := discipline.NestedBinding(pattern)
				if binding == nil {
					continue
				}
				d := diagnostic.NewDiagnosticFromNodeWithCode(binding, "compiler", CodeMatchShapeNotLowered,
					fmt.Sprintf("the pattern %s nests a pattern inside a payload and binds %s there, which the C backend does not lower yet", pattern.String(), binding.Name.Value))
				key := site{pkg: d.Package, file: d.File, at: d.Range}
				if reported[key] {
					continue
				}
				reported[key] = true
				d.AddHelp("bind the payload and match it in its own arm")
				diagnostics = append(diagnostics, d)
			}
		})
	}
	return diagnostics
}
