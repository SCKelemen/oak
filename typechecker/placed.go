package typechecker

import (
	"reflect"

	"github.com/SCKelemen/oak/ast"
)

// Where a type error is reported (docs/spec/15-diagnostics.md section 10).
//
// Every diagnostic names a place. A check that works on types has no syntax
// in hand: the merge of an intersection's fields, a constraint looked up by
// name, the end of a transaction over bindings. Fourteen such sites built
// their error with no node, and it was printed with no line. The checker
// knows which statement or expression it is checking (checking, which
// checkStatement and checkExpressionContext keep: they are the two ways
// into every construct of a program), so an error without a node of its own
// is reported there. Every constructor of the checker's diagnostics takes
// its node through placeOf, and none decides for itself what a missing node
// means.

// placeOf is the node a diagnostic is reported at: the node the check
// gives, or the innermost construct being checked when it gives none. It
// is nil only when nothing is being checked.
func (tc *TypeChecker) placeOf(node ast.Node) ast.Node {
	if !absent(node) {
		return node
	}
	if absent(tc.checking) {
		return nil
	}
	return tc.checking
}

// absent reports whether a node is missing: nil, or a nil pointer in the
// interface.
func absent(node ast.Node) bool {
	if node == nil {
		return true
	}
	value := reflect.ValueOf(node)
	return value.Kind() == reflect.Pointer && value.IsNil()
}
