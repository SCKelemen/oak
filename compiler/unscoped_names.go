package compiler

import (
	"reflect"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// The predicate of a refinement reads the value the refinement holds by
// `value` (`Small: type = u32 where value < 50`, docs/spec/20-types.md
// section 12). The checker binds that spelling for the predicate, so it
// is no name in scope: it names no declaration, whatever the package or
// the root declares under it. The walk that gives a package's
// declarations their internal names (elaborate, compiler/modules.go)
// asks here before it renames an identifier or steps it aside.
//
// Other identifiers that are no name in scope are told by their place
// where the walk needs them: the field an offset_of query names and the
// custody state of an owned buffer (outOfPackage.note).

// unscopedForm is the form in which an identifier is no name in scope.
type unscopedForm uint8

const (
	// refinementSubject is the subject of a refinement's predicate.
	refinementSubject unscopedForm = iota + 1
)

// unscopedName is an identifier that is no name in scope, and its form.
type unscopedName struct {
	id   *ast.Identifier
	form unscopedForm
}

// unscopedNames are the identifiers that are no name in scope among the
// parts of node, a declaration of a type: the subject of a refinement's
// predicate, which is read whole. A pass asks it of every declaration of
// a type and leaves the ones it is given as they are written.
func unscopedNames(node ast.Node) []unscopedName {
	declaration, isType := node.(*ast.ADTType)
	if !isType || declaration == nil || declaration.Refinement == nil {
		return nil
	}
	var names []unscopedName
	// `Small: type = u32 where value < 50`: every `value` of the
	// predicate is the value the refinement holds. A label of that
	// spelling, `p.value`, is a label.
	(&syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
		if !label && id.Value == typechecker.RefinementSubject {
			names = append(names, unscopedName{id: id, form: refinementSubject})
		}
	}}).walk(reflect.ValueOf(declaration.Refinement), false)
	return names
}
