package object

import (
	"math"
	"testing"
)

// The carrier of an f32 (docs/spec/20-types.md section 11.3.3, copies keep
// the pattern): every binary32 pattern survives the float64 a Float holds.
// The whole top exponent (the infinities and every NaN, signaling and
// quiet, of both signs) is swept, and the numbers by a stride.
func TestFloat32BitsRoundTrip(t *testing.T) {
	check := func(bits uint32) {
		wide := Float32FromBits(bits)
		if got := Float32Bits(wide); got != bits {
			t.Fatalf("pattern %08x came back %08x", bits, got)
		}
		isNaN := bits&0x7F800000 == 0x7F800000 && bits&0x007FFFFF != 0
		if isNaN != math.IsNaN(wide) {
			t.Fatalf("pattern %08x: NaN is %v, its carrier's is %v", bits, isNaN, math.IsNaN(wide))
		}
		if !isNaN && wide != float64(math.Float32frombits(bits)) {
			t.Fatalf("pattern %08x widened to %v", bits, wide)
		}
		if math.Float64bits(wide)&(1<<29-1) != 0 {
			t.Fatalf("pattern %08x: the carrier %016x is not a binary32 value", bits, math.Float64bits(wide))
		}
	}
	for fraction := uint32(0); fraction <= 0x007FFFFF; fraction++ {
		check(0x7F800000 | fraction)
		check(0xFF800000 | fraction)
	}
	for bits := uint64(0); bits <= math.MaxUint32; bits += 65521 {
		check(uint32(bits))
	}
}

// A NaN that no f32 made (a payload below the binary32 fraction) narrows as
// the conversion would: to a NaN, never to the infinity its truncated
// fraction spells.
func TestFloat32BitsOfWideNaN(t *testing.T) {
	for _, wide := range []uint64{0x7FF0000000000001, 0xFFF0000000000001, 0x7FF8000000000001, 0x7FF000001FFFFFFF} {
		got := Float32Bits(math.Float64frombits(wide))
		if got&0x7F800000 != 0x7F800000 || got&0x007FFFFF == 0 {
			t.Errorf("binary64 NaN %016x narrowed to %08x, which is not a NaN", wide, got)
		}
		if got>>31 != uint32(wide>>63) {
			t.Errorf("binary64 NaN %016x narrowed to %08x, losing its sign", wide, got)
		}
	}
}
