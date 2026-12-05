package borrowchecker

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// A call `c.member(...)` is the library's where the type checker marked it
// (docs/spec/92-ffi.md section 2). A call that carries nothing of the
// checker's is read by its spelling, and is the library's unless the
// environment binds `c`; one the checker bound to anything else is not the
// library's, whatever it is spelled.
func TestACallOfTheCLibraryIsReadByTheMarkAndUnboundByItsSpelling(t *testing.T) {
	dotted := func(binding ast.CallBinding, method string) *ast.InvocationExpression {
		return &ast.InvocationExpression{
			Function: &ast.IndexExpression{
				Left:  &ast.Identifier{Value: "c"},
				Index: &ast.Identifier{Value: "span_of"},
				Dot:   true,
			},
			Arguments:      []ast.Expression{&ast.Identifier{Value: "v"}},
			CheckedBinding: binding,
			ResolvedMethod: method,
		}
	}
	empty := typechecker.NewTypeEnvironment()
	bound := typechecker.NewTypeEnvironment()
	bound.SetType("c", &typechecker.PrimitiveType{Name: "u32"})

	rows := []struct {
		name   string
		call   *ast.InvocationExpression
		env    *typechecker.TypeEnvironment
		member string
		ok     bool
	}{
		{"marked by the checker", dotted(ast.CallLibrary, ""), empty, "span_of", true},
		{"marked by the checker, under an environment that binds the name", dotted(ast.CallLibrary, ""), bound, "span_of", true},
		{"nothing of the checker's, no binding of the name", dotted(ast.CallUnresolved, ""), empty, "span_of", true},
		{"nothing of the checker's, no environment", dotted(ast.CallUnresolved, ""), nil, "span_of", true},
		{"nothing of the checker's, the name bound", dotted(ast.CallUnresolved, ""), bound, "", false},
		{"a method the checker resolved", dotted(ast.CallUnresolved, "span_of"), empty, "", false},
		{"a value the checker bound", dotted(ast.CallValue, ""), empty, "", false},
		{"no call", nil, empty, "", false},
	}
	for _, row := range rows {
		member, ok := cLibraryMember(row.call, row.env)
		if member != row.member || ok != row.ok {
			t.Errorf("%s: cLibraryMember gave (%q, %v), want (%q, %v)", row.name, member, ok, row.member, row.ok)
		}
	}
}
