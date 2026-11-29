package compiler

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// Both generic instances use the same source positions. The match gets
// split into a declaration and assignments during lowering.
func TestInferredMatchBindingsKeepInstanceRepresentation(t *testing.T) {
	const src = `choose[T]: (x: T, flag: Bool): T {
  answer := flag ? { local := x; local } | x
  answer
}
main: (): i32 {
  wide := choose(u64(4294967313), true)
  small := choose(u8(25), false)
  wide == u64(4294967313) && small == u8(25) ? 42 | 1
}`
	lowered, err := New().WithSource("choices.oak", src).Lower().Get()
	if err != nil {
		t.Fatal(err)
	}
	found := map[string]bool{}
	for _, stmt := range lowered.Root.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || len(fn.Parameters) != 2 {
			continue
		}
		block, ok := fn.Body.(*ast.BlockExpression)
		if !ok || len(block.Block.Statements) == 0 {
			continue
		}
		decl, ok := block.Block.Statements[0].(*ast.VariableDeclaration)
		if !ok || decl.Name.Value != "answer" || decl.Value != nil {
			continue
		}
		if decl.Type == nil || decl.Type.String() != fn.Parameters[0].Type.String() {
			t.Fatalf("%s result binder has type %v, parameter has %v", fn.Name.Value, decl.Type, fn.Parameters[0].Type)
		}
		found[decl.Type.String()] = true
	}
	if !found["u64"] || !found["u8"] {
		t.Fatalf("missing typed match result in specialized declarations: %v", found)
	}
	if result, abnormal := buildAndRun(t, "choices", src); abnormal || result != 42 {
		t.Fatalf("compiled result %d, abnormal %v", result, abnormal)
	}
	if result := interpretChecked(t, src); result != 42 {
		t.Fatalf("interpreted result %d", result)
	}
}
