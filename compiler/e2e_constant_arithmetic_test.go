package compiler

import "testing"

// TestE2EConstantArithmeticWraps checks constant arithmetic against Oak's
// fixed-width rules (docs/spec/20-types.md section 11.1; a literal-only
// operand takes its type from context and wraps there,
// docs/spec/25-type-inference.md section 3a). The C lane emitted a global
// initializer's operators and a literal-only operator as plain C, which
// computes in int: `u64(u8(255) + u8(1))` was 256, `255 + 1` beside a u8
// was 256, and `u16(65535) * u16(65535)` was a signed overflow in a C
// constant. A negated literal in a constructor kept the 32-bit record of
// its untyped first check, so `i64(-9223372036854775807) - i64(1)` folded
// to 0 on every lane. Each program exits 0, as the interpreter evaluates
// it (review: redteam-arith-types findings 3 and 4, c-backend 4).
func TestE2EConstantArithmeticWraps(t *testing.T) {
	cases := map[string]string{
		"literal-only operands": "below: (n: u8): Bool = !(n < 255 + 1)\nhalf: (): u8 = (255 + 1) / 2\n" +
			"main: (): i32 = (below(u8(7)) ? 0 | 1) + (half() == u8(0) ? 0 | 2)\n",
		"global initializers": "wrapped: u64 = u64(u8(255) + u8(1))\nlmin: i64 = i64(-9223372036854775807) - i64(1)\n" +
			"bits: u64 = u64_bits_i64(i64(-4294967297))\nmixed: u16 = u16(u8(200) + u8(100))\nsq: u16 = u16(65535) * u16(65535)\n" +
			"cmp: Bool = (u8(255) + u8(1)) == u8(0)\n" +
			"main: (): i32 {\n  local: u16 = u16(u8(200) + u8(100))\n" +
			"  (wrapped == u64(0) ? 0 | 1) + (lmin < i64(0) ? 0 | 2) + (bits == u64(18446744069414584319) ? 0 | 4) + (mixed == local ? 0 | 8) + (sq == u16(1) ? 0 | 16) + (cmp ? 0 | 32)\n}\n",
	}
	for name, src := range cases {
		t.Run(name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, "constants", src); abnormal || code != 0 {
				t.Fatalf("exit = (%d, abnormal=%v), want 0", code, abnormal)
			}
		})
	}
}
