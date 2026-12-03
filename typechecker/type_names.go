package typechecker

// The name of a type where a value stands (docs/spec/90-backend.md section
// 5b).
//
// The checker keeps one environment for the names of a program. A
// declaration of a record, of a composition, of a refinement or of an
// interface binds its name there to the type, so that a type position
// finds it, and so does the alias `byte` and a type parameter of a
// function that declares a constraint. An expression finds the same
// binding. `P` on a line of its own, `x := P`, `take(P)` and `P == P`
// therefore passed every check with the type as the type of a value, where
// the name of a sum type, of a generic type or of a primitive type names
// nothing (OAK-T1001). The interpreter has no binding for the name and
// evaluates it to nothing, so a session and `oak prove` ran such a
// program; a build wrote the name into the C, and the C compiler stopped
// on an identifier the program never declared.
//
// What the name of a type means where a value stands is not settled. Until
// it is, the commands that ran it run it, and a compilation held to what
// the code generator lowers refuses it where it is written
// (SetCompiledLaneChecks), with the code of a name that has no binding, so
// that `oak vet` accepts no program a build then stops on.
//
// The mark that tells the two bindings apart is on the scheme
// (TypeScheme.declaresType): it is set where a declaration of a type binds
// its name, and nothing else sets it.

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
)

// SetTypeName binds name to typ as the name of a type: a binding that a
// type position reads and that holds no value.
func (e *TypeEnvironment) SetTypeName(name string, typ Type) {
	e.store[name] = &TypeScheme{
		TypeVars:     []string{},
		Constraints:  []Constraint{},
		Type:         typ,
		declaresType: true,
	}
}

// typeNameScheme marks scheme as the binding of a type's name and returns
// it.
func typeNameScheme(scheme *TypeScheme) *TypeScheme {
	if scheme != nil {
		scheme.declaresType = true
	}
	return scheme
}

// refuseTypeNameAsValue reports, for the compiled lanes, the name of a
// type at node, which stands where use says: where a value is evaluated,
// or where one is assigned. scheme is what the name is bound to. The
// expression keeps the type the checker gave it, so the restriction is
// the only error it causes.
func (tc *TypeChecker) refuseTypeNameAsValue(node ast.Node, name string, scheme *TypeScheme, use string) {
	if node == nil || scheme == nil || !scheme.declaresType || !tc.CompiledLaneChecks() {
		return
	}
	tc.reportTypeNameAsValue(node, name, use)
}

// reportTypeNameAsValue is the diagnostic of refuseTypeNameAsValue, for a
// name the caller has found to be a type's.
func (tc *TypeChecker) reportTypeNameAsValue(node ast.Node, name, use string) {
	if node == nil || !tc.CompiledLaneChecks() {
		return
	}
	title := fmt.Sprintf("%s is a type, and its name stands where %s: no compiled lane has a value for the name of a type (docs/spec/90-backend.md section 5b)", name, use)
	if node = tc.placeOf(node); node == nil {
		return
	}
	d := diagnostic.NewDiagnosticFromNodeWithCode(node, "typechecker", CodeUndefinedName, title)
	// One position is reported once: the checker reads a function's body
	// again for each specialization of a template, and an operand more
	// than once where it tries a context.
	for _, earlier := range tc.Diagnostics() {
		if earlier.Code == d.Code && earlier.Range == d.Range && earlier.Title == d.Title &&
			earlier.Package == d.Package && earlier.File == d.File {
			return
		}
	}
	d.AddNote("a command that generates no code takes the name and evaluates it to nothing, as it did; what the name of a type means where a value stands is not settled")
	d.AddHelp("write a value of the type where the name stands: a literal, a call that constructs one, or a binding that holds one")
	tc.noteCompiledLaneRefusal(d)
	tc.diagnostics.AddDiagnostic(d)
}
