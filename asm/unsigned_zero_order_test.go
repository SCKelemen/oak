package asm

import "testing"

// An unsigned order against zero is spelled as the zero test it equals
// (cmpTerm, unsignedOrderZeroTest), so the guard a CBZ or CBNZ records is
// the guard the Oak body's `x > 0` builds. The identity is checked here on
// every value of a narrow width and at the edges of the wide ones; flags of
// another operation and signed orders keep their spelling.
func TestUnsignedOrderAgainstZeroIsTheZeroTest(t *testing.T) {
	for _, width := range []int{8, 32, 64} {
		x := paramTerm("x", width)
		zero := constTerm(0, width)
		for _, c := range []struct {
			code        string
			left, right *term
			want        string
		}{
			{"hi", x, zero, "ne"},
			{"ls", x, zero, "eq"},
			{"lo", zero, x, "ne"},
			{"cc", zero, x, "ne"},
			{"hs", zero, x, "eq"},
			{"cs", zero, x, "eq"},
		} {
			got := cmpTerm(c.code, c.left, c.right)
			want := cmpTerm(c.want, x, zero)
			if !equalTerms(got, want) {
				t.Errorf("width %d: %s %s %s is spelled %s, want %s", width, c.left, c.code, c.right, got, want)
			}
			values := []uint64{0, 1, 2, mask(width) >> 1, mask(width)>>1 + 1, mask(width)}
			if width == 8 {
				values = values[:0]
				for v := uint64(0); v < 256; v++ {
					values = append(values, v)
				}
			}
			for _, v := range values {
				l, r := v, uint64(0)
				if c.left == zero {
					l, r = 0, v
				}
				if conditionHolds(c.code, l, r, width) != conditionHolds(c.want, v, 0, width) {
					t.Errorf("width %d value %d: %s and the zero test %s disagree", width, v, c.code, c.want)
				}
			}
		}
		// Not zero tests: a signed order, an order against another constant,
		// and the flags of an addition.
		for _, c := range []struct {
			code        string
			left, right *term
		}{
			{"gt", x, zero},
			{"hi", x, constTerm(1, width)},
			{"add:hi", x, zero},
			{"hs", x, constTerm(1, width)},
		} {
			got := cmpTerm(c.code, c.left, c.right)
			if got.kind != termCmp || got.op != c.code {
				t.Errorf("width %d: %s %s %s must keep its spelling, got %s", width, c.left, c.code, c.right, got)
			}
		}
	}
}
