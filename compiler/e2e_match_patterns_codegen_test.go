package compiler

import "testing"

// TestE2EMatchPatternsCodegenF6 verifies every shape from adt-patterns-records
// Finding 6 across -O0, -O2, ASan+UBSan, and the interpreter:
//
//	(a) top-level binding patterns in scalar matches,
//	(b) top-level binding patterns over ADTs (both unused and used),
//	(c) string literal patterns (including literals not appearing as expressions),
//	(d) value-position ADT matches with nested patterns.
func TestE2EMatchPatternsCodegenF6(t *testing.T) {
	cases := []struct {
		name string
		src  string
		want int
	}{
		// (a) Top-level binding patterns in scalar matches
		{
			name: "scalar_binding_return",
			src: `
classify: (n: i32): i32 = n ? 0 => 10 | other => other + 1
main: (): i32 = classify(0) + classify(31)
`,
			want: 42,
		},
		{
			name: "scalar_binding_value_position",
			src: `
add: (a: i32, b: i32): i32 = a + b
main: (): i32 {
  n: i32 = 15
  x: i32 = 10 + (n ? 0 => 10 | other => other + 1)
  y: i32 = add(0, (n + 1) ? 0 => 10 | other => other)
  x + y
}
`,
			want: 42,
		},
		{
			name: "scalar_binding_statement_and_single_arm",
			src: `
only: (n: i32): i32 = n ? other => other + 2
bump: (n: i32, out: [*]i32): () {
  n ? 0 => { out[0] = 10 } | other => { out[0] = other + 1 }
}
main: (): i32 {
  acc: [1]i32 = [1]i32{ 0 }
  bump(19, span(&acc))
  acc[0] + only(20)
}
`,
			want: 42,
		},

		// (b) Top-level binding patterns over ADTs
		{
			name: "adt_binding_unused",
			src: `
E: type = | A | B | C
idx: (e: E): u32 = e ? | .A => u32(0) | .B => u32(1) | other => u32(7)
main: (): u32 = idx(.A) + idx(.B) + idx(.C) * u32(6) - u32(1)
`,
			want: 42,
		},
		{
			name: "adt_binding_used_by_helper",
			src: `
E: type = | A | B | C
helper: (e: E): u32 = e ? | .A => u32(1) | .B => u32(2) | .C => u32(42)
idx: (e: E): u32 = e ? | .A => u32(0) | .B => u32(1) | other => helper(other)
main: (): u32 = idx(.C)
`,
			want: 42,
		},
		{
			name: "adt_binding_rematched_and_value_position",
			src: `
E: type = | A | B | C
helper: (e: E): u32 = e ? | .A => u32(1) | .B => u32(2) | .C => u32(12)
rematch: (e: E): u32 = e ?
  | .A => u32(1)
  | other => other ? | .A => u32(10) | .B => u32(20) | .C => u32(20)
main: (): u32 {
  e: E = .C
  x: u32 = u32(10) + (e ? | .A => u32(0) | .B => u32(1) | other => helper(other))
  x + rematch(e)
}
`,
			want: 42,
		},
		{
			name: "adt_binding_with_shadowed_payload_arm",
			src: `
E: type = | Val: u32 | B | C
helper: (e: E): u32 = e ? | .Val(v) => v | .B => u32(2) | .C => u32(21)
idx: (e: E): u32 = e ? | .Val(e) => e | other => helper(other)
main: (): u32 {
  e: E = .C
  v: u32 = u32(10) + (e ? | .Val(e) => e | other => helper(other))
  idx(.C) + v - u32(10)
}
`,
			want: 42,
		},
		{
			name: "generic_adt_binding_and_call_scrutinee",
			src: `
Opt[T]: type = | Some: T | None
mk: (n: u32): Opt[u32] = n == u32(0) ? .None | .Some(n)
unwrap_or: (w: Opt[u32]): u32 = w ? | .Some(v) => v | .None => u32(0)
pick: (n: u32): u32 = mk(n) ? | .None => u32(1) | other => unwrap_or(other)
main: (): u32 = pick(u32(41)) + pick(u32(0))
`,
			want: 42,
		},

		// (c) String literal patterns in match (including literals only in patterns)
		{
			name: "string_literals_only_in_patterns",
			src: `
f: (s: string): i32 = s ? | "alpha" => 1 | "beta" => 2 | "" => 3 | _ => 42
main: (): i32 = f("gamma")
`,
			want: 42,
		},
		{
			name: "string_literals_return_value_and_binding",
			src: `
classify: (s: string): u32 = s ? | "a" => u32(10) | "b" => u32(20) | other => len(other)
main: (): u32 {
  s: string = "only_in_expr_none"
  a: u32 = classify("a")
  b: u32 = classify("b")
  c: u32 = classify("hello")
  d: u32 = u32(5) + (s ? | "never_in_expr_1" => u32(1) | "never_in_expr_2" => u32(2) | _ => u32(2))
  a + b + c + d
}
`,
			want: 42,
		},
		{
			name: "string_literals_statement_and_generic",
			src: `
pick[T]: (s: string, a: T, b: T): T = s ? | "pattern_only_generic" => a | _ => b
mark: (s: string, out: [*]u32): () {
  s ?
    | "pattern_only_stmt" => { out[0] = u32(1) }
    | "hit" => { out[0] = u32(40) }
    | _ => { out[0] = u32(99) }
}
main: (): u32 {
  acc: [1]u32 = [1]u32{ u32(0) }
  mark("hit", span(&acc))
  acc[0] + pick("other", u32(9), u32(2))
}
`,
			want: 42,
		},

		// (d) Value-position ADT match with nested patterns
		{
			name: "value_pos_adt_nested_bool_literal",
			src: `
Opt[T]: type = | Some: T | None
score: (w: Opt[Bool]): u32 {
  x: u32 = u32(10) + (w ? | .Some(true) => u32(1) | .Some(false) => u32(2) | .None => u32(3))
  x
}
main: (): u32 = score(.Some(true)) + score(.Some(false)) + score(.None) + u32(6)
`,
			want: 42,
		},
		{
			name: "value_pos_adt_two_level_nested",
			src: `
Opt[T]: type = | Some: T | None
score: (w: Opt[Opt[Bool]]): u32 {
  u32(10) + (w ?
    | .Some(.Some(true)) => u32(1)
    | .Some(.Some(false)) => u32(2)
    | .Some(.None) => u32(3)
    | .None => u32(4))
}
main: (): u32 {
  a: Opt[Opt[Bool]] = .Some(.Some(true))
  b: Opt[Opt[Bool]] = .Some(.Some(false))
  c: Opt[Opt[Bool]] = .Some(.None)
  d: Opt[Opt[Bool]] = .None
  score(a) + score(b) + score(c) + score(d) - u32(8)
}
`,
			want: 42,
		},
		{
			name: "value_pos_adt_nested_call_arg_record_array_index",
			src: `
Opt[T]: type = | Some: T | None
Pair: type = struct { a: u32, b: u32 }
add: (a: u32, b: u32): u32 = a + b
mk: (): Opt[Bool] = .Some(false)
main: (): u32 {
  w: Opt[Bool] = .Some(false)
  x1: u32 = add(u32(10), w ? | .Some(true) => u32(1) | .Some(false) => u32(2) | .None => u32(3))
  p: Pair = Pair { a: mk() ? | .Some(true) => u32(1) | .Some(false) => u32(10) | .None => u32(3), b: u32(5) }
  arr: [2]u32 = [2]u32{ w ? | .Some(true) => u32(1) | .Some(false) => u32(15) | .None => u32(3), u32(0) }
  x1 + p.a + p.b + arr[0]
}
`,
			want: 42,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			wantInterp := interpretChecked(t, tc.src)
			if int(wantInterp) != tc.want {
				t.Fatalf("interpreter = %d, want %d", wantInterp, tc.want)
			}
			for _, opt := range []string{"-O0", "-O2"} {
				_, code, abnormal := buildAndRunOutput(t, "f6_"+tc.name+"_"+opt[1:], tc.src, opt)
				if abnormal || code != tc.want {
					t.Fatalf("%s: exit = (%d, abnormal=%v), want %d", opt, code, abnormal, tc.want)
				}
			}
			code, abnormal := runWithSanitizers(t, "f6_"+tc.name+"_san", tc.src, "-O0")
			if abnormal || code != tc.want {
				t.Fatalf("asan+ubsan -O0: exit = (%d, abnormal=%v), want %d", code, abnormal, tc.want)
			}
		})
	}
}
