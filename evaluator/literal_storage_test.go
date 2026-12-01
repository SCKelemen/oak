package evaluator_test

import (
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// literalStorageProgram declares one binding for each way a list literal is
// typed: by an owned-array context, by a view or a span context whose shape
// the checker stamps, by a context whose element type the stamp does not
// spell, written with its shape, and by no context at all.
const literalStorageProgram = `Opt[T]: type = Some: T | None
one: Opt[u8] = .Some(u8(1))
owned: [3]u8 = [1, 2, 3]
viewed: []u8 = [1, 2, 3]
spanned: [*]u8 = [1, 2, 3]
written := []u8{ 1, 2, 3 }
unspelled: [*]Opt[u8] = [one, one]
unspelled_view: []Opt[u8] = [one, one]
bare := [u8(1), u8(2), u8(3)]
put: (s: [*]u8) {
  s[1] = u8(9)
}
passed: (): u8 {
  t: [*]u8 = [1, 2, 3]
  put(t)
  t[1]
}
main: (): i32 = 0
`

// A list literal in a view or span context is storage of its own, and its
// value is the view or the span that selects all of it
// (docs/spec/10-syntax.md section 2c; evalArrayLiteral). The interpreter
// evaluated every literal to an array, which is a value: a span over a
// literal was copied wherever it was passed, and a store through the copy
// was lost. A literal in an owned-array context is still the array, and so
// is the literal that no context typed, which the checker keeps apart
// (typechecker.ListLiteralBorrow).
func TestLiteralInAViewOrSpanContextIsAWindowOnItsStorage(t *testing.T) {
	model, err := compiler.New().WithSource("literals.oak", literalStorageProgram).Check().Get()
	if err != nil {
		t.Fatalf("check: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if failed, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		t.Fatalf("load: %s", failed.Message)
	}
	for _, tc := range []struct {
		name               string
		length             int
		borrowed, writable bool
	}{
		{"owned", 3, false, false},
		{"viewed", 3, true, false},
		{"spanned", 3, true, true},
		{"written", 3, true, false},
		{"unspelled", 2, true, true},
		{"unspelled_view", 2, true, false},
		{"bare", 3, false, false},
	} {
		value, found := env.Get(tc.name)
		if !found {
			t.Errorf("%s did not load", tc.name)
			continue
		}
		switch v := value.(type) {
		case *object.Array:
			if tc.borrowed || len(v.Elements) != tc.length {
				t.Errorf("%s is the array %s, want a window on %d elements: %v", tc.name, v.Inspect(), tc.length, tc.borrowed)
			}
		case *object.View:
			if !tc.borrowed || v.Writable != tc.writable || v.Start != 0 || v.Len != tc.length || len(v.Array.Elements) != tc.length {
				t.Errorf("%s is %s over %d elements (writable %v), want borrowed %v, writable %v, all of %d elements",
					tc.name, v.Inspect(), len(v.Array.Elements), v.Writable, tc.borrowed, tc.writable, tc.length)
			}
		default:
			t.Errorf("%s is %s", tc.name, value.Inspect())
		}
	}

	// A store through the copy of the span that a call was handed is read
	// through the binding, and each evaluation of the literal is new
	// storage: the second call starts from the literal's elements again.
	call := parser.New(layout.New(scanner.New("passed()"))).ParseProgram()
	for pass := 1; pass <= 2; pass++ {
		result, isInteger := evaluator.Eval(call, env).(*object.Integer)
		if !isInteger || result.Value != 9 {
			t.Errorf("pass %d: passed() is %v, want 9", pass, evaluator.Eval(call, env).Inspect())
		}
	}
}

// Without a checker nothing typed the literal by its context, and it is
// the array it always was. A literal written with the shape of a view says
// what it is by itself.
func TestLiteralWithoutACheckerIsAnArrayUnlessItsShapeSaysOtherwise(t *testing.T) {
	program := parser.New(layout.New(scanner.New("spanned: [*]u8 = [1, 2, 3]\nwritten := []u8{ 1, 2, 3 }\n"))).ParseProgram()
	env := object.NewEnvironment()
	if failed, isErr := evaluator.Eval(program, env).(*object.Error); isErr {
		t.Fatalf("load: %s", failed.Message)
	}
	if value, _ := env.Get("spanned"); value == nil || value.Type() != object.ARRAY_OBJ {
		t.Errorf("spanned, with no checker, is %v, want the array", value)
	}
	view, isView := func() (*object.View, bool) {
		value, _ := env.Get("written")
		v, ok := value.(*object.View)
		return v, ok
	}()
	if !isView || view.Writable || view.Len != 3 {
		t.Errorf("written is %v, want a read-only view of three elements", view)
	}
}
