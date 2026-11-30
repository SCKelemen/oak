package lowering

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// A bare list literal that leaves the checker without a shape is lowered
// to the typed literal its checked type spells (docs/spec/90-backend.md
// section 6a): a literal that no context typed is the view `[]T{ ... }`,
// bound, measured or indexed, at the top level and in a body. The checked
// tree keeps the literal as the source wrote it.
func TestLowerProgramShapesBareListLiterals(t *testing.T) {
	source := `TABLE := [u8(1), u8(2), u8(3)]

main: (): i32 {
  a := [u8(1), u8(2), u8(3)]
  n := len([u16(1), u16(2)])
  x := [i64(7), i64(8)][1]
  typed: [3]u8 = [1, 2, 3]
  0
}
`
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if len(p.Errors()) > 0 {
		t.Fatalf("parser errors: %v", p.Errors())
	}
	checker := typechecker.New(object.NewEnvironment())
	checker.CheckProgram(program)
	if errs := checker.Errors(); len(errs) != 0 {
		t.Fatalf("the checker rejects the program: %v", errs)
	}
	lowered := LowerProgram(program, checker)

	shapes := func(root *ast.Program) map[string]string {
		found := map[string]string{}
		note := func(decl *ast.VariableDeclaration) {
			value := decl.Value
			// `len(l)` and the lowered `core_index(l, i)` hold the literal
			// as their first argument.
			if call, isCall := value.(*ast.InvocationExpression); isCall && len(call.Arguments) > 0 {
				value = call.Arguments[0]
			}
			if index, isIndex := value.(*ast.IndexExpression); isIndex {
				value = index.Left
			}
			literal, isLiteral := value.(*ast.ArrayLiteral)
			if !isLiteral {
				t.Fatalf("%s holds %T, want a list literal", decl.Name.Value, value)
			}
			found[decl.Name.Value] = "bare"
			if literal.Type != nil {
				found[decl.Name.Value] = literal.Type.String()
			}
		}
		for _, stmt := range root.Statements {
			switch s := stmt.(type) {
			case *ast.VariableDeclaration:
				note(s)
			case *ast.FunctionStatement:
				body, isBlock := s.Body.(*ast.BlockExpression)
				if !isBlock {
					t.Fatalf("the body of %s is %T, want a block", s.Name.Value, s.Body)
				}
				for _, inner := range body.Block.Statements {
					if decl, isDecl := inner.(*ast.VariableDeclaration); isDecl {
						note(decl)
					}
				}
			}
		}
		return found
	}

	want := map[string]string{"TABLE": "[]u8", "a": "[]u8", "n": "[]u16", "x": "[]i64", "typed": "[3]u8"}
	got := shapes(lowered)
	for name, shape := range want {
		if got[name] != shape {
			t.Errorf("the lowered literal of %s is %s, want %s", name, got[name], shape)
		}
	}
	checked := shapes(program)
	for _, name := range []string{"TABLE", "a", "n", "x"} {
		if checked[name] != "bare" {
			t.Errorf("the checked literal of %s was given the shape %s", name, checked[name])
		}
	}
}
