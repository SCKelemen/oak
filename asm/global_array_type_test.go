package asm

import "testing"

// The array global's type text is a contract between the native backend,
// which writes it with GlobalArrayType from the array's shape, and the
// verifier, which reads it back in globalArrayShape. The AST printer's
// spelling is not part of it.
func TestGlobalArrayTypeRoundTrip(t *testing.T) {
	for _, c := range []struct {
		bits   int
		signed bool
		count  int64
		elem   int64
	}{
		{8, false, 64, 1}, {16, true, 3, 2}, {32, false, 4, 4}, {64, true, 2, 8},
	} {
		text := GlobalArrayType(c.bits, c.signed, c.count)
		elem, count, signed, ok := globalArrayShape(Global{Type: text, Aggregate: true, Size: c.elem * c.count})
		if !ok || elem != c.elem || count != c.count || signed != c.signed {
			t.Errorf("%s: shape (%d, %d, %v, %v), want (%d, %d, %v, true)", text, elem, count, signed, ok, c.elem, c.count, c.signed)
		}
	}
	if got := GlobalArrayType(8, false, 64); got != "[64]u8" {
		t.Errorf("GlobalArrayType(8, false, 64) = %q, want [64]u8", got)
	}
}

func TestGlobalArrayShapeLegacyAndRefusals(t *testing.T) {
	// The spelling the printer used before 2026-10-08 still reads.
	for _, text := range []string{"(u8[64])", "u8[64]"} {
		if _, count, _, ok := globalArrayShape(Global{Type: text, Aggregate: true, Size: 64}); !ok || count != 64 {
			t.Errorf("%s: legacy spelling not read", text)
		}
	}
	for _, g := range []Global{
		{Type: "[64]u8", Aggregate: true, Size: 63},   // the shape must account for exactly Size
		{Type: "[64]u8", Aggregate: false, Size: 64},  // a scalar cell is not an array
		{Type: "[4]f32", Aggregate: true, Size: 16},   // floats are not span elements
		{Type: "[4]Pair", Aggregate: true, Size: 32},  // nor records
		{Type: "[0]u8", Aggregate: true, Size: 0},     // an empty array is not a span
		{Type: "[64]u8 ", Aggregate: true, Size: 64},  // no trailing text
		{Type: "([64]u8)", Aggregate: true, Size: 64}, // no mixed spelling
	} {
		if _, _, _, ok := globalArrayShape(g); ok {
			t.Errorf("%+v: read as a span array", g)
		}
	}
}
