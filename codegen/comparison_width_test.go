package codegen

import "testing"

// integerWidens is what decides whether a comparison operand is converted
// to the type the checker recorded for the comparison: only a conversion
// that keeps every value is written (emitComparisonOperand).
func TestIntegerWidens(t *testing.T) {
	for _, tt := range []struct {
		from, to string
		want     bool
	}{
		{"u8", "u8", true},
		{"u8", "u16", true},
		{"u8", "u128", true},
		{"i8", "i64", true},
		{"i32", "i32", true},
		{"u8", "i16", true},
		{"u32", "i64", true},
		// A narrower target cuts the value.
		{"i32", "i8", false},
		{"i64", "i16", false},
		{"u16", "u8", false},
		// A change of signedness that does not gain a bit, and any signed
		// value into an unsigned type.
		{"u8", "i8", false},
		{"u32", "i32", false},
		{"i8", "u8", false},
		{"i8", "u64", false},
		// Names that are not fixed-width integers.
		{"int", "i32", false},
		{"i32", "", false},
		{"f64", "i64", false},
		{"i128", "i128", false},
	} {
		if got := integerWidens(tt.from, tt.to); got != tt.want {
			t.Errorf("integerWidens(%q, %q) = %v, want %v", tt.from, tt.to, got, tt.want)
		}
	}
}
