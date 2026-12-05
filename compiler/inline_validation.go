package compiler

import (
	"fmt"
	"reflect"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/borrowchecker"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/typechecker"
)

// An unchanged tree can serve as the semantic model when every proposed call
// resolves to another binding. A successful splice releases that tree.
type inlineSourceCheck struct {
	diagnostics []*diagnostic.Diagnostic
	unchanged   *SemanticModel
	// made says that the program as written was checked and accepted: by
	// the type checker and the borrow checker, at their gates, under the
	// compilation's profile. Its diagnostics are the program's, and a
	// check that follows it is read for its errors alone (ofSecondCheck).
	made bool
	// expanded says that a call was expanded: the program as written was
	// checked and accepted, and the tree the lanes read is another.
	expanded bool
	// seams are the typed boundaries of the calls that were inlined.
	seams []inlineSeam
	// copies maps each node the record of moved names holds
	// (compiler/moved_names.go) to its copy in the unchanged model's tree.
	// Only those: the map of every node to its copy is as large as the
	// tree, and is not kept past the source check.
	copies map[any]any
}

// copyOf returns the node of the unchanged model's tree that is the copy
// of a node of the tree the passes worked on, for the nodes the record of
// moved names holds.
func (check inlineSourceCheck) copyOf(node any) (any, bool) {
	copied, found := check.copies[node]
	return copied, found
}

// inlineCheckedCalls lazily checks the unchanged source on the first proposed
// expansion. Until allows accepts a call the inliner only prepares substitutions
// in private bodies. This preserves call-scoped obligations, including arguments
// that disappear from the expanded body, and avoids a second source check when
// there is no substitution to make.
func (comp Compilation) inlineCheckedCalls(tree *SyntaxTree, newChecker func() *typechecker.TypeChecker, checkTypes func(*typechecker.TypeChecker, *ast.Program), moved *movedNames) (OptimizationReport, inlineSourceCheck, error) {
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
		if err := comp.gateTypes(tc, tc.Diagnostics(), source.Modules); err != nil {
			return err
		}
		sourceCheck.diagnostics = append(sourceCheck.diagnostics, tc.Diagnostics()...)
		if comp.typedObserver != nil {
			comp.typedObserver(source.Root, tc)
		}
		// Operator calls must have their resolved names before their borrow
		// effects are checked, just as in the ordinary semantic pipeline.
		rewriteOperatorCalls(source.Root, tc, moved)
		ice.Enter(ice.BorrowCheck)
		loans := checkProgramLoans(source.Root, tc)
		if err := comp.gate("borrowcheck", loans, source.Modules); err != nil {
			return err
		}
		sourceCheck.diagnostics = append(sourceCheck.diagnostics, loans...)
		ice.Resume(outer)
		sourceCheck.unchanged = &SemanticModel{Tree: &source, TypeChecker: tc}
		sourceCheck.made = true
		sourceCheck.copies = moved.copiesOf(copies)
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
		sourceCheck.expanded = true
		return true
	}
	report, seams := optimizeBeforeSpecialization(tree.Root, Protocols(tree), allows, moved)
	sourceCheck.seams = seams
	return report, sourceCheck, sourceErr
}

// watchInlineSeams names, to the checker of the expanded program, the
// expressions whose place must hold them to a declared type, so that it
// records what it checks each of them against
// (typechecker/expected_types.go).
func watchInlineSeams(tc *typechecker.TypeChecker, seams []inlineSeam) {
	var held []ast.Expression
	for _, seam := range seams {
		if seam.held {
			held = append(held, seam.node)
		}
	}
	tc.WatchExpectedTypes(held)
}

// inlineSeamFailures holds the typed boundaries of the inlined calls to the
// declared types, in the program the backends will read
// (docs/spec/90-backend.md section 9). tc has checked that program. A call
// converts each argument to its parameter's declared type and its value
// to the declared result (docs/spec/20-types.md section 3.1), so:
//
//   - the helper's tail expression, where it stands for the call, and an
//     argument, where it initializes its temporary, were checked against
//     the declared type and nothing else: checked against another type or
//     against none, a literal in them takes another type and the value
//     another width;
//   - a name or a literal that stands for a parameter has the parameter's
//     type itself, since nothing converts it.
//
// The checker's own types decide, not their spellings. A boundary the
// checker did not reach is not judged: an argument that a later round
// replaced with a helper's tail, which is a boundary of that helper.
// (Nothing is inlined into an unconstrained generic function, which is
// checked only as its instances: the check of the original calls resolves
// no call in a template.) Each failure is one line naming the helper, its
// caller and both types.
func inlineSeamFailures(tc *typechecker.TypeChecker, seams []inlineSeam) []string {
	var failures []string
	for _, seam := range seams {
		declared, known := tc.Env().GetType(seam.callee.Name.Value)
		signature, isFunction := declared.(*typechecker.FunctionType)
		if !known || !isFunction {
			continue
		}
		want, what := signature.ReturnType, "the declared result"
		if seam.param >= 0 {
			if seam.param >= len(signature.Parameters) {
				continue
			}
			want, what = signature.Parameters[seam.param], "the declared type of parameter "+seam.callee.Parameters[seam.param].Name.Value
		}
		fail := func(found string) {
			failures = append(failures, fmt.Sprintf("%s inlined into %s at %d:%d: %s, not %s %s",
				seam.callee.Name.Value, seam.caller, seam.at.Line, seam.at.Column, found, what, want))
		}
		if !seam.held {
			if got := tc.Env().CheckedExpressionType(seam.node); got != nil && !typechecker.SameValueType(got, want) {
				fail(fmt.Sprintf("%s stands for the parameter and has type %s", seam.node, got))
			}
			continue
		}
		for _, expected := range tc.ExpectedTypes(seam.node) {
			subject := "the value"
			if seam.param >= 0 {
				subject = "the argument"
			}
			if expected == nil {
				fail(subject + " is checked against no type")
				break
			}
			if !typechecker.SameValueType(expected, want) {
				fail(fmt.Sprintf("%s is checked against %s", subject, expected))
				break
			}
		}
	}
	return failures
}

// checkInlineSeams stops the compilation when a boundary of an inlined call
// does not hold: the expanded program would compute something other than
// the program as written, without a diagnostic. It is the compiler that is
// wrong, so the failure is an internal error in the inlining phase
// (docs/spec/15-diagnostics.md section 13.1), never a diagnostic against
// the program.
func checkInlineSeams(tc *typechecker.TypeChecker, seams []inlineSeam) {
	if len(seams) == 0 {
		return
	}
	outer := ice.Enter(ice.Inline)
	if failures := inlineSeamFailures(tc, seams); len(failures) != 0 {
		panic("the source inliner changed a type at the boundary of a call: " + strings.Join(failures, "; "))
	}
	ice.Resume(outer)
}

// refuseExpansion stops the compilation when a check refuses the expanded
// program for something it did not refuse the program as written for.
//
// The source check accepted the program, with the same checker and the
// same borrow checker, before the first call was expanded
// (inlineCheckedCalls). An error that only the expansion has is therefore
// no error of the program: the expansion changed what the program means,
// or made something no program may write. It was printed as the program's
// (`typecheck failed`, a type error at a line of a helper that is right,
// under a name of the expansion's), which tells the author to rewrite
// valid source (docs/spec/15-diagnostics.md section 13). It is the
// compiler's, so it is an internal error of the inlining phase, like a
// typed boundary that does not hold (checkInlineSeams). The report names
// the first of the errors as the program reads them: the diagnostics have
// their places and their names finished (diagnosticNames.finish).
func (check inlineSourceCheck) refuseExpansion(what string, diagnostics []*diagnostic.Diagnostic) {
	if !check.expanded {
		return
	}
	errors := diagnosticErrors(diagnostics)
	if len(errors) == 0 {
		return
	}
	said := errors[0].Rendered(modules.DemangleText)
	if more := len(errors) - 1; more > 0 {
		said += fmt.Sprintf(" (and %d more)", more)
	}
	ice.Enter(ice.Inline)
	panic("the source inliner expanded a call into code that " + what + " refuses, and the program as written is accepted: " + said)
}

func checkProgramLoans(program *ast.Program, tc *typechecker.TypeChecker) []*diagnostic.Diagnostic {
	bc := borrowchecker.New()
	bc.CheckProgram(program, tc.Env())
	return bc.Diagnostics()
}

// ofSecondCheck returns what a check of the tree the lanes read adds to
// what the program is told, once the program as written has been checked
// (inlineCheckedCalls): the errors, and nothing else.
//
// The diagnostics of the first check are the program's. They were gated
// where they were made, under the compilation's profile, and the model
// lists them. The second check reads the same program with its helpers
// expanded, or with a rewrite made, and what it finds beside an error is
// either what the first check found, at the place the helper is written,
// or a statement about the expansion: a helper's match copied into an arm
// of its caller, where the name that stands for its parameter is narrowed,
// has an arm that is unreachable there (OAK-T0203) or covered (OAK-T0202),
// and the arm is reachable and needed in the helper as written. Such a
// warning joined the build's list, so the strict profile refused in a
// build a program that `oak vet --profile strict` accepts, with the advice
// to remove an arm the program needs
// (docs/spec/90-backend.md section 12). A warning, an information and a
// recorded assumption of the second check are therefore not listed and
// not gated.
//
// An error of the second check is not the program's either: with an
// expansion made it is the compiler's (refuseExpansion).
//
// Where no first check was made the one check there is reads the program
// as written, and all it says is the program's.
func (check inlineSourceCheck) ofSecondCheck(current []*diagnostic.Diagnostic) []*diagnostic.Diagnostic {
	if !check.made {
		return current
	}
	return diagnosticErrors(current)
}
