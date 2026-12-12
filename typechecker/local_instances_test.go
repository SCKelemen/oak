package typechecker

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// A package-level constrained generic is a template: its body is checked
// at its declaration, but the declaration leaves the program for its
// specializations, which carry no declaration of a body (genericfn.go).
// An instance of a local template that the body instantiates therefore
// has no declaration to be placed after. It used to panic in
// placeLocalInstances with "the instances of g have no place in the body
// that declares it".
func TestLocalInstancesOfARemovedTemplateAreNotPlaced(t *testing.T) {
	const source = `Shape: type = { v: u32 }
f[T: Shape]: (p: T): u32 {
  n: u32 = 7
  g[U]: (q: U): u32 = n
  g(u32(1))
}
main: (): i32 = 0
`
	tc := setupTypeChecker(source)
	tc.SetCompiledLaneChecks(false)
	tc.CheckProgram(parseSyntaxSpec(t, source))
	if len(tc.localInstances) != 0 {
		t.Fatalf("the instances of the body of a removed template are recorded for placement: %d", len(tc.localInstances))
	}
}

// A local template of a function that stays in the program keeps its
// instances: they are placed after its declaration in that body
// (local_instances.go). This is the control for the case above.
func TestLocalInstancesOfABodyArePlaced(t *testing.T) {
	const source = `h: (x: u32): u32 {
  g[U]: (q: U): u32 = x
  g(u32(1))
}
main: (): i32 = 0
`
	program := parseSyntaxSpec(t, source)
	tc := setupTypeChecker(source)
	tc.SetCompiledLaneChecks(false)
	tc.CheckProgram(program)
	fn := program.Statements[0].(*ast.FunctionStatement)
	body := fn.Body.(*ast.BlockExpression).Block
	// The declaration, its instance, and the call.
	if len(body.Statements) != 3 {
		t.Fatalf("the body holds %d statements, want the declaration, its instance and the call", len(body.Statements))
	}
	if _, isFunction := body.Statements[1].(*ast.FunctionStatement); !isFunction {
		t.Fatalf("the statement after the local template is %T, want its instance", body.Statements[1])
	}
}
