package typechecker

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// The checker records what it checks a watched expression against
// (expected_types.go): the type of the place the expression stands in, or
// nothing where the place states none. The same literal sum is the tail
// of four places here, and each place gives it another expected type,
// which is what decides the width the sum is folded in.
func TestExpectedTypesOfWatchedExpressions(t *testing.T) {
	program := parseProgram(`
annotated: (): u64 {
  k: u64 = 200 + 100
  k
}

inferred: (): int {
  k := 200 + 100
  k
}

assigned: (): u8 {
  k: u8 = 0
  k = 200 + 100
  k
}

returned: (c: Bool): u16 {
  c ?
    | true => 200 + 100
    | false => 0
}

unwatched: (): u8 = 200 + 100
`)
	// The watched nodes: every `200 + 100` but the last, by the function
	// that holds it.
	sums := map[string]ast.Expression{}
	for _, statement := range program.Statements {
		fn, isFunction := statement.(*ast.FunctionStatement)
		if !isFunction {
			continue
		}
		var find func(node ast.Node)
		find = func(node ast.Node) {
			switch n := node.(type) {
			case *ast.BlockExpression:
				for _, inner := range n.Block.Statements {
					find(inner)
				}
			case *ast.VariableDeclaration:
				find(n.Value)
			case *ast.AssignmentStatement:
				find(n.Value)
			case *ast.ExpressionStatement:
				find(n.Expression)
			case *ast.MatchExpression:
				for _, arm := range n.Arms {
					find(arm.Body)
				}
			case *ast.InfixExpression:
				if n.Operator == "+" {
					sums[fn.Name.Value] = n
				}
			}
		}
		find(fn.Body)
	}
	if len(sums) != 5 {
		t.Fatalf("found %d sums, want 5", len(sums))
	}
	tc := setupTypeChecker("")
	tc.WatchExpectedTypes([]ast.Expression{sums["annotated"], sums["inferred"], sums["assigned"], sums["returned"], nil})
	tc.CheckProgram(program)
	if len(tc.Errors()) > 0 {
		t.Fatalf("the program is not accepted: %v", tc.Errors())
	}
	for name, want := range map[string]string{"annotated": "u64", "assigned": "u8", "returned": "u16"} {
		expected := tc.ExpectedTypes(sums[name])
		if len(expected) != 1 || expected[0] == nil || expected[0].String() != want {
			t.Errorf("%s: the sum was checked against %v, want %s once", name, expected, want)
		}
	}
	if expected := tc.ExpectedTypes(sums["inferred"]); len(expected) != 1 || expected[0] != nil {
		t.Errorf("inferred: the sum was checked against %v, want one check with no expected type", expected)
	}
	if expected := tc.ExpectedTypes(sums["unwatched"]); len(expected) != 0 {
		t.Errorf("unwatched: %v was recorded for a node nobody watched", expected)
	}
	// A checker that watches nothing records nothing.
	plain := setupTypeChecker("")
	plain.CheckProgram(parseProgram("f: (): u8 = 200 + 100\n"))
	if plain.watchedExpected != nil {
		t.Error("a checker that watches nothing keeps a record")
	}
}

// SameValueType is the identity of the lattice's atoms, and a sum type
// narrowed to one variant is its sum type.
func TestSameValueType(t *testing.T) {
	u8, u32 := &PrimitiveType{Name: "u8"}, &PrimitiveType{Name: "u32"}
	shape := &ADTType{Name: "Shape"}
	circle := &NarrowedADTVariantType{ADTName: "Shape", VariantName: "Circle"}
	square := &NarrowedADTVariantType{ADTName: "Shape", VariantName: "Square"}
	option := &GenericType{Name: "Option", TypeArgs: []Type{u32}}
	some := &NarrowedADTVariantType{ADTName: "Option", VariantName: "Some", TypeArgs: []Type{u32}}
	narrow := &NarrowedADTVariantType{ADTName: "Option", VariantName: "Some", TypeArgs: []Type{u8}}
	for _, test := range []struct {
		left, right Type
		same        bool
	}{
		{u8, &PrimitiveType{Name: "byte"}, true},
		{u8, u32, false},
		{u8, &PrimitiveType{Name: "u8", Refinement: "Slot"}, false},
		{shape, circle, true},
		{circle, shape, true},
		{circle, square, false},
		{circle, &ADTType{Name: "Mode"}, false},
		{option, some, true},
		{option, narrow, false},
		{nil, nil, true},
		{u8, nil, false},
	} {
		if got := SameValueType(test.left, test.right); got != test.same {
			t.Errorf("SameValueType(%v, %v) = %t, want %t", test.left, test.right, got, test.same)
		}
	}
}
