package codegen

import (
	"fmt"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// Exercise both the pure aggregate fast path and the alias-sensitive case.
func BenchmarkOperandSequencing(b *testing.B) {
	for _, width := range []int{16, 256, 1024} {
		for _, calls := range []bool{false, true} {
			b.Run(fmt.Sprintf("width_%d/call_%v", width, calls), func(b *testing.B) {
				tc := typechecker.New(object.NewEnvironment())
				cg := New("main", tc)
				cg.localTypes = make(map[string]localContainer)
				elements := make([]ast.Expression, width)
				for i := range elements {
					name := fmt.Sprintf("x%d", i)
					cg.localTypes[name] = localContainer{}
					elements[i] = &ast.Identifier{Value: name}
				}
				if calls {
					elements[width-1] = &ast.InvocationExpression{Function: &ast.Identifier{Value: "write"}}
				}
				array := &ast.ArrayLiteral{Elements: elements}
				b.ReportAllocs()
				for b.Loop() {
					if result := cg.sequence(array, tc); result != array {
						b.Fatal("unaffected local was captured")
					}
				}
			})
		}
	}
}
