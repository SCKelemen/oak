package typechecker

// The name of a type where a value stands, and the name of a value where a
// type is written (docs/spec/90-backend.md section 5b).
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
// The other way holds as well. A type position finds the binding of a
// local, a parameter, a binding of the package or a function, and reads
// the type of the value as the type that is written: `y: x = 1` with
// `x: u32` declared a u32, and `use: (v: G): u32` took a parameter of the
// type of the binding `G`. A session and `oak prove` ran such a program
// with that type. A build spelled the annotation as the program wrote it,
// `oak_x y`, and the C compiler stopped on a type the program's C never
// declared. So a compilation held to the code generator refuses the name
// where it is written, with the code of a type position that names no
// type (OAK-T1002), and whether the name of a value means its type there
// is not settled either. A layout query is not held to it: `size_of[x]()`
// asks the checker, which answers for the type it read, and the backend
// writes the answer, so every lane gives one value.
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

// typeNameState is what the judgment keeps.
type typeNameState struct {
	// valuesAdmitted counts the type positions being read in which the
	// name of a value is taken for its type on every lane: the type a
	// layout query asks about.
	valuesAdmitted int
	// inBodies holds the declarations of types the checker met inside a
	// body, in the order it met them (BodyTypeDeclarations).
	inBodies []*ast.ADTType
}

// noteBodyType records a declaration of a type that stands inside a body.
func (tc *TypeChecker) noteBodyType(decl *ast.ADTType) {
	if decl != nil && decl.Name != nil && tc.insideBody() {
		tc.typeNames.inBodies = append(tc.typeNames.inBodies, decl)
	}
}

// BodyTypeDeclarations returns the declarations of types the checker met
// inside a body, in the order it met them. No compiled lane has a place
// for one (docs/spec/90-backend.md section 5b): the compilation refuses
// those the program names (compiler/body_types.go), and asks here so that
// a program that declares none, which is every program but a few, pays
// for no walk of its tree.
func (tc *TypeChecker) BodyTypeDeclarations() []*ast.ADTType {
	return tc.typeNames.inBodies
}

// admitValueNames reads a type position in which the name of a value
// stands for its type on every lane, and nothing is refused.
func (tc *TypeChecker) admitValueNames(read func() Type) Type {
	tc.typeNames.valuesAdmitted++
	defer func() { tc.typeNames.valuesAdmitted-- }()
	return read()
}

// refuseValueNameAsType reports, for the compiled lanes, a name in a type
// position that a binding of a value has: found is the type the checker
// read for it, which is the value's. The position keeps that type, so the
// restriction is the only error it causes.
func (tc *TypeChecker) refuseValueNameAsType(name *ast.Identifier, found Type) {
	if name == nil || found == nil || tc.typeNames.valuesAdmitted > 0 || !tc.CompiledLaneChecks() {
		return
	}
	scheme, bound := tc.env.Get(name.Value)
	if !bound || scheme == nil || scheme.declaresType {
		return
	}
	node := tc.placeOf(name)
	if node == nil {
		return
	}
	title := fmt.Sprintf("%s is no type: it names a value of type %s, and stands where a type is written; no compiled lane has a type for the name of a value (docs/spec/90-backend.md section 5b)", name.Value, found)
	d := diagnostic.NewDiagnosticFromNodeWithCode(node, "typechecker", CodeUnknownType, title)
	// One position is reported once: a type is read where it is declared
	// and again by the analyses that ask for it.
	for _, earlier := range tc.Diagnostics() {
		if earlier.Code == d.Code && earlier.Range == d.Range && earlier.Title == d.Title &&
			earlier.Package == d.Package && earlier.File == d.File {
			return
		}
	}
	d.AddNote("a command that generates no code reads the type of the value, as it did; whether the name of a value means its type where a type is written is not settled")
	d.AddHelp(fmt.Sprintf("write the type: %s", found))
	tc.noteCompiledLaneRefusal(d)
	tc.diagnostics.AddDiagnostic(d)
}
