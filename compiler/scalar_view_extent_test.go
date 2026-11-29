package compiler

import (
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
)

func TestScalarViewChecksLengthBeforeReadingStorage(t *testing.T) {
	const src = `
Row: type = struct { lo: u8, hi: u8 }
width: (rows: []Row): u32 {
	scalars: []u8 = view_as[u8](rows)
	len(scalars)
}`
	model, err := New().WithSource("extent.oak", src).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if failure, ok := evaluator.Eval(model.Tree.Root, env).(*object.Error); ok {
		t.Fatal(failure.Message)
	}
	fn, _ := env.Get("width")
	// The checked width is two bytes per row. Storage is deliberately absent
	// so any read before the extent check fails the test immediately.
	if strconv.IntSize < 64 {
		t.Skip("this synthetic input length needs a 64-bit host")
	}
	var rows uint32 = 1 << 31
	oversized := &object.View{Len: int(rows)}
	got := evaluator.Apply(fn, []object.Object{oversized})
	if failure, ok := got.(*object.Error); !ok || !strings.Contains(failure.Message, "exceeds u32") {
		t.Fatalf("oversized scalar view gave %v", got)
	}
	empty := evaluator.Apply(fn, []object.Object{&object.View{}})
	if length, ok := empty.(*object.Integer); !ok || length.Value != 0 {
		t.Fatalf("empty scalar view gave %v", empty)
	}
}
