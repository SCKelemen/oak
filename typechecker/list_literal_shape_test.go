package typechecker

import (
	"reflect"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// A bare list literal that leaves the checker without a shape is spelled
// for the lowering from its checked type (docs/spec/90-backend.md section
// 6a): the view the checker makes of a literal that no context typed, and
// the context's own shape where the checker's stamp cannot spell the
// element. The checked literal stays as it was: the spelling is for the
// copy the lowering makes, so a second check of the tree reads the literal
// the first one read.
func TestLoweredListLiteralShape(t *testing.T) {
	source := `Opt[T]: type =
  | Some: T
  | None

P: type = struct { a: u8, b: u16 }

main: (): i32 {
  x: Opt[u8] = .Some(42)
  bare := [u8(1), u8(2)]
  ints := [1, 2]
  widened := [u8(1), u16(300)]
  records := [P { a: 1, b: 2 }]
  instances := [x, x]
  rows := [[2]u8{1, 2}, [2]u8{3, 4}]
  instance_view: []Opt[u8] = [x, x]
  instance_array: [2]Opt[u8] = [x, x]
  array: [2]u8 = [1, 2]
  view: []u8 = [1, 2]
  typed := []u8{1, 2}
  0
}
`
	program := parseSyntaxSpec(t, source)
	tc := setupTypeChecker(source)
	tc.CheckProgram(program)
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatal(errs)
	}
	declarations := map[string]*ast.VariableDeclaration{}
	collectDeclarations(reflect.ValueOf(program), declarations, map[uintptr]bool{})
	for _, tt := range []struct {
		name, want string
		// stamped: the checker wrote the shape on the literal itself, or
		// the source did.
		stamped bool
	}{
		// No context: a view of the literal's own storage, with the
		// common type of the elements.
		{"bare", "[]u8", false},
		{"ints", "[]int", false},
		{"widened", "[]u16", false},
		{"records", "[]P", false},
		{"instances", "[]Opt[u8]", false},
		{"rows", "[][2]u8", false},
		// A context whose element the checker's stamp does not spell.
		{"instance_view", "[]Opt[u8]", false},
		{"instance_array", "[2]Opt[u8]", false},
		// A shape the literal already carries is returned as it is.
		{"array", "[2]u8", true},
		{"view", "[]u8", true},
		{"typed", "[]u8", true},
	} {
		t.Run(tt.name, func(t *testing.T) {
			decl := declarations[tt.name]
			if decl == nil {
				t.Fatalf("the binding %s was not found", tt.name)
			}
			literal, isLiteral := decl.Value.(*ast.ArrayLiteral)
			if !isLiteral {
				t.Fatalf("%s is bound to %T, want a list literal", tt.name, decl.Value)
			}
			if stamped := literal.Type != nil; stamped != tt.stamped {
				t.Fatalf("the checked literal carries the shape %v, want stamped = %v", literal.Type, tt.stamped)
			}
			before := literal.Type
			shape := tc.LoweredListLiteralShape(literal)
			if shape == nil {
				t.Fatalf("the literal has no shape, want %s", tt.want)
			}
			if want := sourceTypeForFidelity(t, tt.want); shape.String() != want.String() {
				t.Fatalf("the literal is shaped %s, want %s", shape, want)
			}
			if literal.Type != before {
				t.Fatalf("the checked literal was given the shape %s", literal.Type)
			}
			if tt.stamped && shape != before {
				t.Fatalf("the literal's own shape %s was respelled as %s", before, shape)
			}
		})
	}
}

// A literal the checker never typed has no shape to spell, and a typed
// literal keeps its own without a checker to ask.
func TestLoweredListLiteralShapeWithoutACheckedType(t *testing.T) {
	tc := setupTypeChecker("")
	if shape := tc.LoweredListLiteralShape(&ast.ArrayLiteral{Elements: []ast.Expression{&ast.IntegerLiteral{Value: 1}}}); shape != nil {
		t.Fatalf("an unchecked literal is shaped %s", shape)
	}
	if shape := tc.LoweredListLiteralShape(nil); shape != nil {
		t.Fatalf("no literal is shaped %s", shape)
	}
	typed := &ast.ArrayLiteral{Type: &ast.Identifier{Value: "u32"}}
	var none *TypeChecker
	if shape := none.LoweredListLiteralShape(typed); shape != typed.Type {
		t.Fatalf("a typed literal is shaped %v without a checker, want its own type", shape)
	}
	if shape := none.LoweredListLiteralShape(&ast.ArrayLiteral{}); shape != nil {
		t.Fatalf("a bare literal is shaped %s without a checker", shape)
	}
}
