package compiler

import (
	"fmt"
	"testing"
)

// A proof of the right operand may remove the guard only if evaluating
// its left operand always finishes. Check emitted-guard decisions on a
// parameter and run all of the same programs at an ordinary positive input.
func TestScalarDisjunctionDefinedness(t *testing.T) {
	cases := []struct {
		name, predicate string
		discharge       bool
	}{
		{"division by value", "u8(12) / value < u8(2) || value >= u8(0)", false},
		{"remainder by value", "u8(12) % value > u8(1) || value >= u8(0)", false},
		{"shift by value", "u8(2) << value == u8(0) || value >= u8(0)", false},
		{"nested division", "(value != u8(3) && u8(12) / value < u8(2)) || value >= u8(0)", false},
		{"division by literal", "value / u8(3) < u8(2) || value >= u8(0)", true},
		{"shift by literal", "value << u8(2) == u8(0) || value >= u8(0)", true},
		{"wrapping arithmetic", "(value + u8(254)) * value == u8(0) || value >= u8(0)", true},
		{"skipped partial operand", "value >= u8(0) || u8(12) / value < u8(2)", true},
	}
	var functions, calls string
	for i, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			source := fmt.Sprintf("R: type = u8 where %s\nf: (x: u8): R = R(x)", tc.predicate)
			model, err := New().WithSource("predicate_definedness.oak", source).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			guarded, discharged := model.TypeChecker.RefinementConstructions()
			if (discharged == 1) != tc.discharge || guarded+discharged != 1 {
				t.Fatalf("got %d guarded, %d discharged; want discharged=%v", guarded, discharged, tc.discharge)
			}
		})
		functions += fmt.Sprintf("R%d: type = u8 where %s\nf%d: (x: u8): R%d = R%d(x)\n", i, tc.predicate, i, i, i)
		calls += fmt.Sprintf("assert(u8(f%d(u8(3))) == u8(3))\n", i)
	}
	source := functions + "main: (): i32 {\n" + calls + "i32(42)\n}"
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if got := buildAndReturn(t, "scalar_definedness", source); got != 42 {
		t.Fatalf("compiled program returned %d", got)
	}
}
