package typechecker

// Methods no compiled lane lowers (docs/spec/90-backend.md sections 5b and
// 13, OAK-C0304).
//
// A call `recv.f(args)` is a method call where `recv` is a value of a
// declared sum type and a method `fn (r: T) f` is in scope
// (docs/spec/10-syntax.md section 13), and the C backend lowers the method
// of a package to a function named by its receiver type and its own name.
// The checker reads every declaration that has a receiver, and three kinds
// had no such function:
//
//   - A method whose receiver type is not a name: `fn (v: []u8) total()`,
//     a `[4]u8`, a `Box[u8]`, a function type, `()`. No call can name it,
//     since a method call is resolved for a sum type alone. The backend
//     wrote a marker in its place, and the C compiler stopped on it.
//   - A method that declares a type parameter. The backend emits the
//     instances of a generic function and no instance of a method is made,
//     so it refused the declaration while it generated code, in words
//     that had no code and that `oak vet` did not print.
//   - A method declared inside a body that a call names. The checker binds
//     it in the body's scope, where it hides a method the package declares
//     for the same receiver, and the interpreter calls it; the backend
//     wrote the call as a call of the package's function. A build of a
//     program without that function stopped in the C compiler. With it,
//     the program built and called the package's method where a session
//     and `oak prove` call the body's, so a theorem was decided that the
//     built program contradicts.
//
// What the language says of each is not settled: whether a method may be
// declared for a type that is no declared sum type, whether one may be
// generic, and whether a body may hold one, hiding the package's as a
// function declared in a body does (docs/spec/10-syntax.md section 3). So
// the commands that ran these run them, and a compilation held to what the
// code generator lowers refuses them (SetCompiledLaneChecks), at the
// declaration, so that `oak vet` and every build say one thing. A method
// declared inside a body that no call names, and a method of a package for
// a named type that is no sum type, are functions nothing calls: they
// build as they did.

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
)

// CodeMethodNotLowered refuses, for the compiled lanes, a method that the
// code generator has no function for.
const CodeMethodNotLowered = "OAK-C0304"

// methodLoweringState is what the judgment keeps.
type methodLoweringState struct {
	// inBodies holds each method declared inside a body by the scheme its
	// declaration bound, which is what a call in its scope finds.
	inBodies map[*TypeScheme]*ast.FunctionStatement
}

// plainTypeName reports whether a receiver's type is written as one name
// that a compiled lane can spell: a declared type or a primitive one. The
// name is read as the program wrote it: a type the root declares under a
// name the language means stands in the tree under an internal spelling
// (ast.GivenUpName), which begins with a digit, and a method of a sum type
// `len` of the root was refused as declared for no type.
func plainTypeName(written ast.Expression) bool {
	name, isName := written.(*ast.Identifier)
	if !isName || name == nil || name.Value == "" {
		return false
	}
	for i, r := range WrittenTypeName(name.Value) {
		letter := r == '_' || (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z')
		if !letter && (i == 0 || r < '0' || r > '9') {
			return false
		}
	}
	return true
}

// refuseUnloweredMethod reports, for the compiled lanes, the declaration of
// a method that is generic, or whose receiver type is not a name where the
// package declares it. It is called where the receiver has been read.
func (tc *TypeChecker) refuseUnloweredMethod(stmt *ast.FunctionStatement) {
	if stmt == nil || stmt.Receiver == nil || stmt.Name == nil || !tc.CompiledLaneChecks() {
		return
	}
	if len(stmt.TypeParams) > 0 {
		tc.reportUnloweredMethod(stmt.Name,
			fmt.Sprintf("the method %s declares a type parameter, and no compiled lane makes an instance of a method (docs/spec/90-backend.md section 13)", stmt.Name.Value),
			"a command that generates no code takes the declaration, as it did; whether a method may be generic is not settled",
			fmt.Sprintf("declare a generic function that takes the receiver as its first parameter, `%s[...]: (%s: ..., ...)`, and call it with a dot: a call `value.%s(...)` of a function is a call of it with the value first (docs/spec/10-syntax.md section 13)", stmt.Name.Value, stmt.Receiver.Name.Value, stmt.Name.Value))
		return
	}
	if tc.insideBody() || plainTypeName(stmt.Receiver.Type) {
		return
	}
	// The type is named as the declaration writes it: an instance of a
	// generic type has a symbol of the checker's here.
	written := stmt.Receiver.Type.String()
	tc.reportUnloweredMethod(stmt.Name,
		fmt.Sprintf("the method %s is declared for the receiver type %s, which is not the name of a declared type: no call can name the method, and no compiled lane has a function for it (docs/spec/90-backend.md section 13)", stmt.Name.Value, written),
		"a method call is resolved for a value of a declared sum type (docs/spec/10-syntax.md section 13); a command that generates no code takes the declaration, as it did, and whether a method may be declared for another type is not settled",
		fmt.Sprintf("declare a function that takes the value as its first parameter, `%s: (%s: %s, ...)`, and call it with a dot: a call `value.%s(...)` of a function is a call of it with the value first", stmt.Name.Value, stmt.Receiver.Name.Value, written, stmt.Name.Value))
}

// noteBodyMethod records a method that a body declares, by the scheme its
// name is bound to in the body's scope.
func (tc *TypeChecker) noteBodyMethod(stmt *ast.FunctionStatement, scheme *TypeScheme) {
	if stmt == nil || stmt.Receiver == nil || scheme == nil || !tc.insideBody() {
		return
	}
	if tc.methodLowering.inBodies == nil {
		tc.methodLowering.inBodies = make(map[*TypeScheme]*ast.FunctionStatement)
	}
	tc.methodLowering.inBodies[scheme] = stmt
}

// refuseBodyMethodCall reports, for the compiled lanes and at its
// declaration, the method a call resolved to when a body declares it:
// scheme is what the call's name is bound to where the call stands.
func (tc *TypeChecker) refuseBodyMethodCall(scheme *TypeScheme) {
	declaration := tc.methodLowering.inBodies[scheme]
	if declaration == nil || declaration.Name == nil || !tc.CompiledLaneChecks() {
		return
	}
	receiver := ""
	if declaration.Receiver != nil && declaration.Receiver.Type != nil {
		receiver = " of " + declaration.Receiver.Type.String()
	}
	tc.reportUnloweredMethod(declaration.Name,
		fmt.Sprintf("the method %s%s is declared inside a body, and a call names it: no compiled lane has a function for a method that a body declares (docs/spec/90-backend.md section 13)", declaration.Name.Value, receiver),
		"a command that generates no code calls the body's method, which hides a method the package declares for the receiver; whether a body may declare a method is not settled (docs/spec/10-syntax.md section 3)",
		"declare the method in the package, or declare a function inside the body and call it by its name")
}

// reportUnloweredMethod adds one diagnostic of the judgment, once for a
// position: the checker reads a body again for each specialization of a
// template, and a method of a body may be called more than once.
func (tc *TypeChecker) reportUnloweredMethod(node ast.Node, title, note, help string) {
	if node == nil {
		return
	}
	d := diagnostic.NewDiagnosticFromNodeWithCode(node, "typechecker", CodeMethodNotLowered, title)
	for _, earlier := range tc.Diagnostics() {
		if earlier.Code == d.Code && earlier.Range == d.Range && earlier.Title == d.Title &&
			earlier.Package == d.Package && earlier.File == d.File {
			return
		}
	}
	d.AddNote(note)
	d.AddHelp(help)
	tc.noteCompiledLaneRefusal(d)
	tc.diagnostics.AddDiagnostic(d)
}
