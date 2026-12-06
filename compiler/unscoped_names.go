package compiler

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// An identifier of the tree is not always a name. Some forms of the
// grammar hold one that refers to nothing in scope: it is a label or a
// marker by what it means, and the same spelling beside a declaration of
// the program still means the label. The passes that give a declaration
// another spelling and rewrite the identifiers that mean it (the walk of
// elaborate over a package's text, compiler/modules.go; the reading of the
// root's own text, compiler/builtin_shadow.go) meet such an identifier as
// they meet any other, and each must leave it the spelling the program
// wrote. One file does, where no pass renames: `offset_of[Rec](count)`
// beside `count: u32 = 7` asks the offset of the field `count`
// (docs/spec/83-modules.md section 3.4). The forms are told here, in one
// place, so that every such pass asks the same question:
//
//   - the field an offset_of query names, `count` in
//     offset_of[Rec](count), which is a field's label;
//   - the custody state of an owned buffer, `Device` in
//     Buffer[f32, Device], which is a marker and never a declaration
//     (docs/spec/92-ffi.md section 2.8.5, typechecker.BufferCustodyState).

// unscopedForm is the form in which an identifier is no name in scope.
type unscopedForm uint8

const (
	// offsetOfField is the field an offset_of query names.
	offsetOfField unscopedForm = iota + 1
	// custodyState is the custody state of an owned buffer.
	custodyState
)

// unscopedName is an identifier that is no name in scope, and its form.
type unscopedName struct {
	id   *ast.Identifier
	form unscopedForm
	// query is the callee of the call that a field is the argument of,
	// the `offset_of` of offset_of[Rec](count), and nil in every other
	// form. The field is a label where that callee is the layout query's.
	// The pass that asks knows what the callee means: beside a
	// declaration of the program that a call of the spelling calls, the
	// call is no query, and its argument is an expression.
	query *ast.Identifier
}

// unscopedNames are the identifiers that are no name in scope among the
// parts of expr: of the one expression, not of what stands inside its
// parts. A pass asks it of every expression before it reaches the
// identifiers inside, and leaves the ones it is given as they are
// written.
func unscopedNames(expr ast.Expression) []unscopedName {
	var names []unscopedName
	if state := typechecker.BufferCustodyState(expr); state != nil {
		names = append(names, unscopedName{id: state, form: custodyState})
	}
	// offset_of[T](field): the argument is a field's label.
	if call, isCall := expr.(*ast.InvocationExpression); isCall && call != nil && len(call.Arguments) == 1 {
		if callee, applied := calleeHead(call); callee != nil && applied && callee.Value == "offset_of" {
			if field, isField := call.Arguments[0].(*ast.Identifier); isField && field != nil {
				names = append(names, unscopedName{id: field, form: offsetOfField, query: callee})
			}
		}
	}
	return names
}
