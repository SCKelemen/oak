package compiler

import (
	"strings"
	"testing"
)

// TestE2EMatchArmsSelectExactlyOne checks the C backend's match lowering
// against three miscompiles found in review (docs/spec/30-adts-patterns.md):
// a unit function whose body ends in a match ran the matched arm and every
// arm after it, or reached the unreachable trap; and a payload literal
// (`.Some(true)`) guarded on the tag alone, so it matched every payload.
// Each program exits 42 unless noted.
func TestE2EMatchArmsSelectExactlyOne(t *testing.T) {
	cases := []struct {
		name string
		src  string
		want int
	}{
		{"unit function, literal arms and wildcard", "bump: (n: u32, out: [*]i32): () {\n  n ?\n    | 0 => { out[0] = out[0] + 1 }\n    | 1 => { out[0] = out[0] + 10 }\n    | _ => { out[0] = out[0] + 100 }\n}\n\nmain: (): i32 {\n  acc: [1]i32 = [41]\n  bump(u32(0), span(&acc))\n  acc[0]\n}\n", 42},
		{"unit function, exhaustive sum-type arms", "Shape: type =\n  | Circle: i32\n  | Square: i32\n  | Empty\n\nnote: (s: Shape, out: [*]i32): () {\n  s ?\n    | .Circle(r) => { out[0] = out[0] + r }\n    | .Square(w) => { out[0] = out[0] + w * w }\n    | .Empty => { out[0] = out[0] + 1000 }\n}\n\nmain: (): i32 {\n  acc: [1]i32 = [0]\n  note(.Circle(33), span(&acc))\n  note(.Square(3), span(&acc))\n  acc[0]\n}\n", 42},
		{"unit function, self tail call in a binding arm", "fill: (n: u32, out: [*]i32): () = n ? 0 => { out[0] = out[0] + 2 } | k => { out[0] = out[0] + 10\n  fill(k - u32(1), out) }\n\nmain: (): i32 {\n  acc: [1]i32 = [0]\n  fill(u32(4), span(&acc))\n  acc[0]\n}\n", 42},
		{"payload literal in statement position", "Opt[T]: type =\n  | Some: T\n  | None\n\nf: (w: Opt[Bool]): i32 {\n  r: i32 = w ?\n    | .Some(true) -> 1\n    | .Some(false) -> 42\n    | .None -> 3\n  r\n}\n\nmain: (): i32 {\n  b: Opt[Bool] = .Some(false)\n  f(b)\n}\n", 42},
		{"payload literal in return position", "Opt[T]: type =\n  | Some: T\n  | None\n\npick: (w: Opt[Bool]): i32 = w ? .Some(true) => 1 | .Some(false) => 42 | .None => 3\n\nmain: (): i32 = pick(.Some(false))\n", 42},
		// The scrutinee is evaluated exactly once: a call per arm ran its
		// effects again and tested later arms against later results.
		{"call scrutinee in return position", "calls: u32 = 0\nnext: (): u32 {\n  i: u32 = 0\n  while i < u32(1) {\n    calls = calls + u32(1)\n    i = i + u32(1)\n  }\n  calls\n}\npick: (): u32 = next() ?\n  | 0 => u32(100)\n  | 1 => u32(200)\n  | _ => u32(300)\nmain: (): i32 {\n  r: u32 = pick()\n  r == u32(200) && calls == u32(1) ? 42 | 1\n}\n", 42},
		{"call scrutinee in a declaration", "calls: u32 = 0\nnext: (): u32 {\n  i: u32 = 0\n  while i < u32(1) {\n    calls = calls + u32(1)\n    i = i + u32(1)\n  }\n  calls\n}\nmain: (): i32 {\n  r: u32 = next() ? 0 => u32(100) | 1 => u32(200) | _ => u32(300)\n  r == u32(200) && calls == u32(1) ? 42 | 1\n}\n", 42},
		// A pattern binding the name its declaration initializes: the
		// hoisted arm's assignment wrote the binding, and the declaration
		// kept its zero.
		{"payload binder named like its declaration", "R: type = | Ok: u32 | Err: u32\nf: (): R = .Ok(u32(41))\nmain: (): i32 {\n  n: u32 = f() ? | .Ok(n) => n + u32(1) | .Err(e) => u32(0)\n  i32_bits_u32(n)\n}\n", 42},
		{"catch-all named like its declaration", "main: (): i32 {\n  x: u32 = u32(41)\n  n: u32 = x ? 0 => u32(0) | n => n + u32(1)\n  i32_bits_u32(n)\n}\n", 42},
		{"integer payload literal before a binding", "Shape: type = Dot | Line: i32\n\nscore: (s: Shape): i32 = s ? .Line(0) => 1 | .Line(n) => n + 2 | .Dot => 5\n\nmain: (): i32 = score(.Line(40))\n", 42},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, "arms", c.src); abnormal || code != c.want {
				t.Fatalf("exit = (%d, abnormal=%v), want %d", code, abnormal, c.want)
			}
		})
	}
}

// TestMatchNestedPayloadPatternIsRefused checks that a binding nested inside
// a payload, which the C backend does not lower, stops the build with an
// error at the match instead of guarding on the outer tag alone (statement
// position) or emitting a C placeholder (expression position). The refusal
// is a coded diagnostic of the check (compiler/match_lowering_test.go).
func TestMatchNestedPayloadPatternIsRefused(t *testing.T) {
	types := "Res: type = Ok: i32 | Err: i32\nOpt[T]: type =\n  | Some: T\n  | None\n\n"
	for name, body := range map[string]string{
		"return position":    "f: (w: Opt[Res]): i32 = w ? .Some(.Ok(v)) => v | .Some(.Err(e)) => e + 1 | .None => 0\n",
		"statement position": "f: (w: Opt[Res]): i32 {\n  r: i32 = w ? .Some(.Ok(v)) => v | .Some(.Err(e)) => e + 1 | .None => 0\n  r\n}\n",
	} {
		t.Run(name, func(t *testing.T) {
			src := types + body + "\nmain: (): i32 = f(.Some(.Ok(42)))\n"
			_, err := New().WithSource("nested.oak", src).EmitC().Get()
			if err == nil || !strings.Contains(err.Error(), CodeMatchShapeNotLowered) || !strings.Contains(err.Error(), "nests a pattern inside a payload") {
				t.Fatalf("EmitC = %v, want the nested-payload refusal", err)
			}
		})
	}
}
