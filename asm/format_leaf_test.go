package asm

import (
	"math"
	"strconv"
	"testing"
)

// FormatLeaf spells a counterexample's leaf as a value of its type: signed
// leaves from their least value, the 64-bit one included (whose type mark
// used to wrap into the next leaf's slot), and floats as Go's exact 'x'
// spelling with a NaN's bits kept (review finding redteam-arith "noticed"
// 2).
func TestFormatLeaf(t *testing.T) {
	for _, c := range []struct {
		v    uint64
		f    LeafFormat
		want string
	}{
		{4294967294, LeafFormat{Width: 32, Signed: true}, "-2"},
		{4294967294, LeafFormat{Width: 32}, "4294967294"},
		{0x80, LeafFormat{Width: 8, Signed: true}, "-128"},
		{0x7F, LeafFormat{Width: 8, Signed: true}, "127"},
		{1 << 63, LeafFormat{Width: 64, Signed: true}, "-9223372036854775808"},
		{math.MaxUint64, LeafFormat{Width: 64, Signed: true}, "-1"},
		{0x3FF8000000000000, LeafFormat{Width: 64, Float: true}, "0x1.8p+00"},
		{0x3DCCCCCD, LeafFormat{Width: 32, Float: true}, "0x1.99999ap-04"},
		{1, LeafFormat{Width: 32, Float: true}, "0x1p-149"},
		{1, LeafFormat{Width: 64, Float: true}, "0x1p-1074"},
		{1 << 63, LeafFormat{Width: 64, Float: true}, "-0x0p+00"},
		{0, LeafFormat{Width: 32, Float: true}, "0x0p+00"},
		{0xFFF0000000000000, LeafFormat{Width: 64, Float: true}, "-Inf"},
		{0x7F800000, LeafFormat{Width: 32, Float: true}, "+Inf"},
		{0xFFFFFFFE, LeafFormat{Width: 32, Float: true}, "NaN(0xfffffffe)"},
		{0x7FF8000000000001, LeafFormat{Width: 64, Float: true}, "NaN(0x7ff8000000000001)"},
	} {
		if got := FormatLeaf(c.v, c.f); got != c.want {
			t.Errorf("FormatLeaf(%#x, %+v) = %s, want %s", c.v, c.f, got, c.want)
		}
	}
	// Every finite float spells as strconv does, so the spelling reads back
	// to the same value.
	for _, bits := range []uint64{0x0000000000000003, 0x000FFFFFFFFFFFFF, 0x0010000000000000, 0x4202A05F20000000, 0xC006000000000000, 0x7FEFFFFFFFFFFFFF} {
		got := FormatLeaf(bits, LeafFormat{Width: 64, Float: true})
		if back, err := strconv.ParseFloat(got, 64); err != nil || math.Float64bits(back) != bits {
			t.Errorf("%#x spells %s, which reads back as %v (%v)", bits, got, back, err)
		}
	}
}
