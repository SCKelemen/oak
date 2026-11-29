package compiler

import (
	"fmt"
	"testing"
)

func TestScalarRefinementFieldEvaluationOrder(t *testing.T) {
	for _, tc := range []struct {
		name, fields string
		guarded      int
	}{
		{"write before construction", "left: (true ? { x = replacement; x } | x), right: Small(x)", 1},
		{"construction before write", "right: Small(x), left: (true ? { x = replacement; x } | x)", 0},
	} {
		t.Run(tc.name, func(t *testing.T) {
			source := fmt.Sprintf(`
Small: type = u32 where value < u32(8)
Pair: type = struct { left: u32, right: Small }
make: (x: u32, replacement: u32): Pair = x < 8 ? Pair { %s } | Pair { left: u32(0), right: Small(u32(0)) }
main: (): i32 {
  pair := make(u32(2), u32(5))
  i32_bits_u32(u32(pair.right))
}
`, tc.fields)
			model, err := New().WithSource("field_order.oak", source).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			guarded, discharged := model.TypeChecker.RefinementConstructions()
			if guarded != tc.guarded || guarded+discharged != 2 {
				t.Fatalf("guarded %d, discharged %d, want %d guarded", guarded, discharged, tc.guarded)
			}
			expected := int64(2)
			if tc.guarded == 1 {
				expected = 5
			}
			if got := interpretChecked(t, source); got != expected {
				t.Fatalf("interpreted %d, want %d", got, expected)
			}
		})
	}
}
