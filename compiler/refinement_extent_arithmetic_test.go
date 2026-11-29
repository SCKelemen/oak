package compiler

import "testing"

// The declared predicate is evaluated on a machine scalar. Optimizing its
// constructor may use an inferred natural bound only when the bound is exact.
func TestScalarRefinementExtentArithmetic(t *testing.T) {
	const small32 = "Small: type = u32 where value < u32(8)\n"
	const small64 = "Small: type = u64 where value < u64(8)\n"
	for _, tc := range []struct {
		name, src           string
		guarded, discharged int
	}{
		{"small mask", small64 + "f: (x: u64): Small = Small(x & u64(7))", 0, 1},
		{"large mask", small64 + "f: (x: u64): Small = Small(x & u64(9223372036854775807))", 1, 0},
		{"representable scale", small32 + "f: (x: u32): Small = x < u32(4) ? Small(x*u32(2)+u32(1)) | Small(u32(0))", 0, 2},
		{"unrepresentable scale", small32 + "f: (x: u32): Small = x < u32(4294967295) ? Small(x*u32(4294967295)) | Small(u32(0))", 1, 1},
		{"unrepresentable sum", small32 + "f: (x: u32, y: u32): Small = x < u32(2147483648) && y < u32(2147483648) ? Small(x*u32(4294967295)+y*u32(4294967295)) | Small(u32(0))", 1, 1},
		{"strict successor", "High: type = u64 where value > u64(9223372036854775807)\nf: (x: u64): High = High(x)", 1, 0},
		{"wide lower bound", "High: type = u64 where value >= u64(9223372036854775808)\nf: (x: u64): High = High(x)", 1, 0},
		{"small lower bound", "High: type = u64 where value >= u64(7)\nf: (x: u64): High = x > u64(6) ? High(x) | High(u64(7))", 0, 2},
		{"guard with large inclusive bound", small64 + "f: (x: u64): Small = x <= u64(9223372036854775807) ? Small(x) | Small(u64(0))", 1, 1},
		{"large literal initializer", small64 + "f: (): Small { x: u64 = 9223372036854775807; Small(x) }", 1, 0},
	} {
		t.Run(tc.name, func(t *testing.T) {
			model, err := New().WithSource("extent_scalar.oak", tc.src).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			guarded, discharged := model.TypeChecker.RefinementConstructions()
			if guarded != tc.guarded || discharged != tc.discharged {
				t.Fatalf("guarded %d, discharged %d, want %d, %d", guarded, discharged, tc.guarded, tc.discharged)
			}
		})
	}
}
