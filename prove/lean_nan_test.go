package prove

import (
	"strings"
	"testing"
)

// The reading the Lean guard goes by (nanReadingOf): the code a theorem
// reaches holds a use that can mint a NaN and a use that can read which
// NaN an operand is. It is a reading of the source, deliberately coarse:
// the two need not be related, and whatever it cannot resolve is both.

const leanReadingPrelude = `
R: type = struct { x: f64, n: u8 }
mk: (x: f64): R {
  r: R
  r.x = x
  r.n = u8(1)
  r
}
nan: (): f64 = f64(0.0) / f64(0.0)
nan_bits: (): u64 = u64_bits_f64(f64(0.0) / f64(0.0))
sign_of: (x: f64): u64 = u64_bits_f64(x) >> u64(63)
quotient: (x: f64, y: f64): f64 = x / y
identity: (x: f64): f64 = x
apply: (f: (f64) -> f64, x: f64): f64 = f(x)
halve: (x: f64): f64 = x / 2.0
first: (x: f64): f64 {
  a: [2]f64 = [2]f64{x, 1.0}
  a[0]
}
GQ: f64 = f64(1.0) / f64(3.0)
GP: u64 = u64(0x7ff8000000000000)
`

func TestLeanGuardReading(t *testing.T) {
	probes := []struct {
		name  string
		claim string
		reads bool
	}{
		// A NaN-minting operation and a use that can read which NaN.
		{"inline", "(u64_bits_f64(f64(0.0) / f64(0.0)) >> u64(63)) == u64(0) || x == u64(5)", true},
		{"through_function", "(nan_bits() >> u64(63)) == u64(0) || x == u64(5)", true},
		{"record_field", "(u64_bits_f64(mk(f64(0.0) / f64(0.0)).x) >> u64(63)) == u64(0) || x == u64(5)", true},
		{"array_element", "(u64_bits_f64(first(f64(0.0) / f64(0.0))) >> u64(63)) == u64(0) || x == u64(5)", true},
		{"width_conversion", "(u32_bits_f32(f32_round_f64(f64_bits_u64(x))) >> u32(31)) == u32(0)", true},
		{"widening", "(u64_bits_f64(f64(f32_bits_u32(u32_trunc_u64(x)))) >> u64(63)) == u64(0)", true},
		{"copysign", "copysign(f64(1.0), f64(0.0) / f64(0.0)) == f64(1.0) || x == u64(5)", true},
		{"min_num", "min_num(f64_bits_u64(x), f64(1.0)) == f64(1.0)", true},
		{"total_order", "total_order(f64(1.0), sqrt(f64_bits_u64(x)))", true},
		// The producer and the observing use are in different functions,
		// and need not meet: no precision is claimed.
		{"split_functions", "sign_of(nan()) == u64(0) || x == u64(5)", true},
		{"unrelated", "(u64_bits_f64(f64_bits_u64(x)) == x) && quotient(f64(1.0), f64(2.0)) == f64(0.5)", true},
		// Through a callback, and through a global's initializer.
		{"callback", "(u64_bits_f64(apply(halve, f64_bits_u64(x))) >> u64(63)) == u64(0)", true},
		{"global_initializer", "(u64_bits_f64(GQ) >> u64(63)) == u64(0) || x == u64(5)", true},
		// What the reading cannot resolve is both.
		{"simd_lane", "simd.extract_f64x2(simd.splat_f64x2(f64_bits_u64(x)), 0) == f64(1.0)", true},
		{"foreign", "f64(c.Double(f64_bits_u64(x))) == f64(1.0)", true},
		{"storage_format", "u16_bits_f16(f16_round_f32(f32_bits_u32(u32_trunc_u64(x)))) == u16(0)", true},

		// Only allowlisted uses: a NaN is made, and nothing reads which.
		{"allowlisted", "is_nan(f64(0.0) / f64(0.0)) && !(nan() == nan()) && is_nan(sqrt(nan()) + f64(1.0)) || x == u64(5)", false},
		{"comparisons", "!(quotient(f64_bits_u64(x), f64(2.0)) < f64_bits_u64(x) && f64_bits_u64(x) < quotient(f64_bits_u64(x), f64(2.0)))", false},
		{"saturating", "u8_saturating_f64(f64_bits_u64(x) * f64(2.0)) <= u8(255)", false},
		{"aggregate_equality", "!(mk(nan()) == mk(nan())) || x == u64(5)", false},
		// Bits read, and no operation that makes a NaN: copies only.
		{"round_trip", "u64_bits_f64(f64_bits_u64(x)) == x", false},
		{"negation", "u64_bits_f64(-f64_bits_u64(x)) == (x ^ u64(0x8000000000000000))", false},
		{"abs", "u64_bits_f64(abs(f64_bits_u64(x))) == (x & u64(0x7fffffffffffffff))", false},
		{"copy_through_calls", "u64_bits_f64(identity(mk(f64_bits_u64(x)).x)) == x", false},
		{"constructor_copy", "u64_bits_f64(f64(f64_bits_u64(x))) == x", false},
		{"literal_constructor", "u64_bits_f64(f64(1.5)) == u64(0x3ff8000000000000) || x == u64(5)", false},
		{"copysign_of_patterns", "u64_bits_f64(copysign(f64_bits_u64(x), f64_bits_u64(GP))) == (x & u64(0x7fffffffffffffff))", false},
		// Integer arithmetic is not a float operation.
		{"integer_arithmetic", "u64_bits_f64(f64_bits_u64(x + u64(1))) == x * u64(1) + u64(1) && x / u64(1) == x", false},
		{"float_free", "(x & u64(1)) + (x & ^u64(1)) == x", false},
	}
	var src strings.Builder
	src.WriteString(leanReadingPrelude)
	for _, p := range probes {
		src.WriteString("probe_" + p.name + ": theorem (x: u64) { " + p.claim + " }\n")
	}
	src.WriteString("main: (): i32 = 0\n")
	model := check(t, src.String())
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		t.Fatal(err)
	}
	globals := globalInitializers(model.Tree.Root)
	for _, p := range probes {
		fn := functions["probe_"+p.name]
		if fn == nil {
			t.Fatalf("no theorem %s", p.name)
		}
		reading := nanReadingOf(fn, functions, globals, model.TypeChecker)
		if reading.reads() != p.reads {
			t.Errorf("%s: the code it reaches mints a NaN in %q and can read which in %q; reads = %v, want %v", p.name, reading.mints, reading.observes, reading.reads(), p.reads)
		}
	}
}
