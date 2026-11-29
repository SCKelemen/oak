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

// TestE2EMatchNestedPatternsAndStrings checks two more pattern forms the C
// backend got wrong: a nested variant with a literal under it
// (`.Some(.Some(true))`), whose guard tested the outer tag alone, and
// string literal patterns, which compared two `string` structs with `==`
// and failed in the C compiler (review: adt-patterns-records F1 and F6).
func TestE2EMatchNestedPatternsAndStrings(t *testing.T) {
	cases := map[string]struct {
		src  string
		want int
	}{
		"two levels in statement position": {"Opt[T]: type =\n  | Some: T\n  | None\n\n" +
			"f: (w: Opt[Opt[Bool]]): i32 {\n  r: i32 = 0\n  w ?\n    | .Some(.Some(true)) -> { r = 1 }\n    | .Some(.Some(false)) -> { r = 2 }\n    | .Some(.None) -> { r = 3 }\n    | .None -> { r = 4 }\n  r\n}\n\n" +
			"main: (): i32 {\n  a: Opt[Opt[Bool]] = .Some(.Some(true))\n  b: Opt[Opt[Bool]] = .Some(.Some(false))\n  c: Opt[Opt[Bool]] = .Some(.None)\n  d: Opt[Opt[Bool]] = .None\n  f(a) * 1000 + f(b) * 100 + f(c) * 10 + f(d)\n}\n", 1234 % 256},
		"string literal patterns": {"f: (s: string): i32 = s ?\n  | \"a\" -> 1\n  | \"b\" -> 2\n  | _ -> 3\n\nmain: (): i32 {\n  f(\"a\") * 100 + f(\"b\") * 10 + f(\"zz\")\n}\n", 123},
	}
	for name, c := range cases {
		t.Run(name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, "patterns", c.src); abnormal || code != c.want {
				t.Fatalf("exit = (%d, abnormal=%v), want %d", code, abnormal, c.want)
			}
		})
	}
}

// TestE2ESumWithSumPayload checks that a sum type holding another sum type
// by value compiles: the unions are emitted after the unions their payloads
// name. In alphabetical order `Opt_Res_i32_i32` came before `Res_i32_i32`,
// and the C compiler met the payload's type first (review:
// adt-patterns-records F5).
func TestE2ESumWithSumPayload(t *testing.T) {
	src := "Opt[T]: type = | Some: T | None\nRes[T, E]: type = | Ok: T | Err: E\n" +
		"inner: (r: Opt[Res[i32, i32]]): i32 = r ?\n  | .Some(o) -> 41\n  | .None -> 0\n" +
		"main: (): i32 {\n  v: Opt[Res[i32, i32]] = .Some(.Ok(41))\n  inner(v) + 1\n}\n"
	if code, abnormal := buildAndRun(t, "sum_payload", src); abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}
