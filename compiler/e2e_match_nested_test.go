package compiler

import "testing"

// TestE2EMatchNestedVariantAndArmLocals checks two match lowerings the C
// backend got wrong after the catch-all fix. A payload-free nested variant
// (`.Err(.DestinationTooSmall)`) was refused, which broke the stdlib bytes
// package. It now joins the tag guard as the payload's own tag. A local an
// arm declares with the name of the declaration being initialized took
// the arm's trailing assignment, so the declaration kept its zero. Each
// program exits 42.
func TestE2EMatchNestedVariantAndArmLocals(t *testing.T) {
	cases := map[string]string{
		"nested payload-free variant": "Why: type = | DestinationTooSmall | Other\nR: type = | Ok: u32 | Err: Why\n" +
			"pick: (r: R): i32 = r ? | .Ok(v) => i32_bits_u32(v) | .Err(.DestinationTooSmall) => 40 | .Err(.Other) => 2\n" +
			"main: (): i32 = pick(.Err(.DestinationTooSmall)) + pick(.Err(.Other))\n",
		"arm local named like the target": "Result[T, E]: type = | Ok: T | Err: E\nOverflow: type = | Big | Small\n" +
			"mk: (x: u32): Result[u32, Overflow] = .Ok(x)\n" +
			"main: (): i32 {\n  n: Result[u32, Overflow] = mk(u32(41))\n" +
			"  v: u32 = n ? | .Ok(x) => { v: u32 = x + u32(1); v } | .Err(e) => u32(0)\n" +
			"  w: u32 = v == u32(42) ? { w: u32 = u32(40); w + u32(2) } | u32(0)\n" +
			"  v == u32(42) && w == u32(42) ? 42 | 1\n}\n",
	}
	for name, src := range cases {
		t.Run(name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, "match_nested", src); abnormal || code != 42 {
				t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
			}
		})
	}
}
