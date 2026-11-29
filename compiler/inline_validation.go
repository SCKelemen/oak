package compiler

import (
	"reflect"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/borrowchecker"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/typechecker"
)

// An unchanged tree can serve as the semantic model when every proposed call
// resolves to another binding. A successful splice releases that tree.
type inlineSourceCheck struct {
	diagnostics []*diagnostic.Diagnostic
	unchanged   *SemanticModel
}

// inlineCheckedCalls lazily checks the unchanged source on the first proposed
// expansion. Until allows accepts a call the inliner only prepares substitutions
// in private bodies. This preserves call-scoped obligations, including arguments
// that disappear from the expanded body, and avoids a second source check when
// there is no substitution to make.
func (comp Compilation) inlineCheckedCalls(tree *SyntaxTree, newChecker func() *typechecker.TypeChecker, checkTypes func(*typechecker.TypeChecker, *ast.Program)) (OptimizationReport, inlineSourceCheck, error) {
	var targets map[*ast.InvocationExpression]string
	var sourceCheck inlineSourceCheck
	var sourceErr error

	validate := func() error {
		copies := make(map[any]reflect.Value)
		source := *tree
		source.Root = cloneSyntaxGraph(reflect.ValueOf(tree.Root), copies).Interface().(*ast.Program)
		targets = make(map[*ast.InvocationExpression]string)
		outer := ice.Enter(ice.TypeCheck)
		tc := newChecker()
		checkTypes(tc, source.Root)
		explainUnqualifiedNames(&source, tc.Diagnostics())
		if err := comp.gate("typecheck", tc.Diagnostics(), source.Modules); err != nil {
			return err
		}
		sourceCheck.diagnostics = append(sourceCheck.diagnostics, tc.Diagnostics()...)
		// Operator calls must have their resolved names before their borrow
		// effects are checked, just as in the ordinary semantic pipeline.
		rewriteOperatorCalls(source.Root, tc)
		ice.Enter(ice.BorrowCheck)
		loans := checkProgramLoans(source.Root, tc)
		if err := comp.gate("borrowcheck", loans, source.Modules); err != nil {
			return err
		}
		sourceCheck.diagnostics = append(sourceCheck.diagnostics, loans...)
		ice.Resume(outer)
		sourceCheck.unchanged = &SemanticModel{Tree: &source, TypeChecker: tc}
		for node, copied := range copies {
			call, isCall := node.(*ast.InvocationExpression)
			if !isCall {
				continue
			}
			typed := copied.Interface().(*ast.InvocationExpression)
			if typed.CheckedBinding == ast.CallPackageBinding {
				if id, named := typed.Function.(*ast.Identifier); named {
					targets[call] = id.Value
				}
			}
		}
		return nil
	}
	allows := func(call *ast.InvocationExpression, candidate string) bool {
		if targets == nil {
			sourceErr = validate()
		}
		if sourceErr != nil || targets[call] != candidate {
			return false
		}
		sourceCheck.unchanged = nil
		return true
	}
	report := optimizeBeforeSpecialization(tree.Root, Protocols(tree), allows)
	return report, sourceCheck, sourceErr
}

func checkProgramLoans(program *ast.Program, tc *typechecker.TypeChecker) []*diagnostic.Diagnostic {
	bc := borrowchecker.New()
	bc.CheckProgram(program, tc.Env())
	return bc.Diagnostics()
}

// Report warnings retained by both checks once, while preserving obligations
// visible only on the source and diagnostics introduced by a rewrite.
func additionalInlineDiagnostics(current, source []*diagnostic.Diagnostic) []*diagnostic.Diagnostic {
	if len(source) == 0 || len(current) == 0 {
		return current
	}
	type site struct {
		code, title, message, file, pkg string
		severity                        diagnostic.DiagnosticSeverity
		at                              lsp.Range
	}
	key := func(d *diagnostic.Diagnostic) site {
		return site{d.Code, d.Title, d.Message, d.File, d.Package, d.Severity, d.Range}
	}
	reported := make(map[site][]*diagnostic.Diagnostic, len(source))
	for _, d := range source {
		k := key(d)
		reported[k] = append(reported[k], d)
	}
	var additional []*diagnostic.Diagnostic
	for _, d := range current {
		k := key(d)
		matches := reported[k]
		found := false
		for i, prior := range matches {
			if reflect.DeepEqual(d.Data, prior.Data) && reflect.DeepEqual(d.Labels, prior.Labels) {
				// Consume one matching observation so independent obligations
				// at the same source position survive both passes.
				matches[i] = matches[len(matches)-1]
				reported[k] = matches[:len(matches)-1]
				found = true
				break
			}
		}
		if !found {
			additional = append(additional, d)
		}
	}
	return additional
}
