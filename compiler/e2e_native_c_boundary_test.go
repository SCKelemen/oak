package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A unit of the native lane and a function the C backend keeps call each
// other, so the two must agree on how a value of every type travels. A
// refinement did not: the lane laid it out as a sum type of one variant
// where the C backend passes its base (docs/spec/94-assembler.md §9, "A
// value of a refinement"), and nothing looked for that. Here every kind
// of type the lane places by a rule of its own goes through the boundary
// both ways, as a parameter before another one and as a result: a native
// callee from a C caller, a C callee from a native caller, a native
// maker read in C, and a C maker read natively. A function is the C
// backend's when it holds a local of a function type, which the lane
// does not lower. For each type the test says which of the four native
// functions the lane kept, so a type it leaves to the C backend is seen
// to be one.
func TestE2ENativeAndCAgreeOnEveryValueAtTheirBoundary(t *testing.T) {
	requireArm64Host(t)
	cases := []struct {
		name, decl, typ string
		value           string // a value of the type
		read            string // a u64 of the value in g: 30 for value
		make            string // a value from v: u64, which read gives v back for; "" where the type has none
		native          int    // how many of the four native functions the lane keeps
	}{
		{"a sum type of one variant", "T: type =\n  | Only: u64\n", "T", ".Only(30)", "g ? {\n    | .Only(p) -> p\n  }", ".Only(v)", 3},
		{"a sum type of one bare variant", "T: type =\n  | Just\n", "T", ".Just", "g ? {\n    | .Just -> u64(30)\n  }", "", 2},
		{"a sum type of bare variants", "T: type =\n  | A\n  | B\n  | C\n", "T", ".B", "g ? {\n    | .A -> u64(10)\n    | .B -> u64(30)\n    | .C -> u64(50)\n  }", "", 2},
		{"a sum type of two payloads", "T: type =\n  | Small: u8\n  | Wide: u64\n", "T", ".Wide(30)", "g ? {\n    | .Small(s) -> u64(s) + 1000\n    | .Wide(w) -> w\n  }", ".Wide(v)", 4},
		{"a record of one field", "T: type = struct { v: u64 }\n", "T", "T { v: 30 }", "g.v", "T { v: v }", 4},
		{"a record of one byte", "T: type = struct { v: u8 }\n", "T", "T { v: 30 }", "u64(g.v)", "T { v: u8_trunc_u64(v) }", 4},
		{"a record of two halves", "T: type = struct { a: u32, b: u32 }\n", "T", "T { a: 10, b: 20 }", "u64(g.a) + u64(g.b)", "T { a: u32_trunc_u64(v), b: 0 }", 4},
		{"a record with padding", "T: type = struct { a: u8, b: u64 }\n", "T", "T { a: 10, b: 20 }", "u64(g.a) + g.b", "T { a: 0, b: v }", 4},
		{"a record of three words", "T: type = struct { a: u64, b: u64, c: u64 }\n", "T", "T { a: 5, b: 10, c: 15 }", "g.a + g.b + g.c", "T { a: 0, b: v, c: 0 }", 4},
		{"a record in a record", "In: type = struct { a: u8, b: u32 }\nT: type = struct { x: u8, in: In, y: u64 }\n", "T", "T { x: 1, in: In { a: 2, b: 7 }, y: 20 }", "u64(g.x) + u64(g.in.a) + u64(g.in.b) + g.y", "T { x: 0, in: In { a: 0, b: 0 }, y: v }", 4},
		{"a record with a Bool", "T: type = struct { on: Bool, v: u64 }\n", "T", "T { on: true, v: 29 }", "g.v + (g.on ? u64(1) | u64(0))", "T { on: v == v, v: v - 1 }", 4},
		{"an array of two words", "", "[2]u64", "[u64(10), u64(20)]", "g[0] + g[1]", "[v, u64(0)]", 4},
		{"a Bool", "", "Bool", "true", "g ? u64(30) | u64(0)", "v == v", 4},
		{"a u8", "", "u8", "u8(30)", "u64(g)", "u8_trunc_u64(v)", 4},
		{"an i8", "", "i8", "i8(-98)", "u64_bits_i64(i64(g) + 128)", "", 2},
		{"an i16", "", "i16", "i16(-98)", "u64_bits_i64(i64(g) + 128)", "", 2},
		{"a u32", "", "u32", "u32(30)", "u64(g)", "u32_trunc_u64(v)", 4},
		{"an i32", "", "i32", "i32(-98)", "u64_bits_i64(i64(g) + 128)", "", 2},
		{"a refinement", "T: type = u64 where value < 100\n", "T", "T(30)", "g + 0", "T(v)", 0},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var source strings.Builder
			source.WriteString(tc.decl)
			fmt.Fprintf(&source, `seven: (v: u64): u64 = v + 7

native_callee: (g: %[1]s, x: u64): u64 {
  r: u64 = %[2]s
  r + x
}

c_callee: (g: %[1]s, x: u64): u64 {
  mark: (u64) -> u64 = seven
  r: u64 = %[2]s
  r + x + mark(0) - 7
}

c_caller: (): u64 {
  mark: (u64) -> u64 = seven
  native_callee(%[3]s, 12) + mark(0) - 7
}

native_caller: (x: u64): u64 {
  g: %[1]s = %[3]s
  c_callee(g, x)
}
`, tc.typ, tc.read, tc.value)
			check := "c_caller() == 42 && native_caller(12) == 42"
			if tc.make != "" {
				fmt.Fprintf(&source, `
native_maker: (v: u64): %[1]s = %[2]s

c_maker: (v: u64): %[1]s {
  mark: (u64) -> u64 = seven
  w: u64 = v + mark(0) - 7
  %[3]s
}

c_reader: (): u64 {
  mark: (u64) -> u64 = seven
  g: %[1]s = native_maker(30)
  r: u64 = %[4]s
  r + mark(0) - 7
}

native_reader: (v: u64): u64 {
  g: %[1]s = c_maker(v)
  %[4]s
}
`, tc.typ, tc.make, strings.ReplaceAll(strings.ReplaceAll(tc.make, "(v)", "(w)"), "v }", "w }"), tc.read)
				check += " && c_reader() == 30 && native_reader(30) == 30"
			}
			fmt.Fprintf(&source, "\nmain: (): i32 = %s ? 42 | 1\n", check)
			var msgs []string
			comp := New().WithSource("boundary.oak", source.String()).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			report := func() string { return strings.Join(msgs, "\n") }
			if _, err := comp.SemanticModel().Get(); err != nil {
				t.Fatalf("the native lane must build the program: %v\n%s\n%s", err, report(), source.String())
			}
			for _, fn := range []string{"c_callee", "c_caller"} {
				if !strings.Contains(report(), "native backend: "+fn+" left to the C backend") {
					t.Errorf("%s is not the C backend's:\n%s", fn, report())
				}
			}
			kept := 0
			for _, fn := range []string{"native_callee", "native_caller", "native_maker", "native_reader"} {
				if strings.Contains(report(), "native backend: asm unit "+fn+":") {
					kept++
				}
			}
			if kept != tc.native {
				t.Errorf("the lane keeps %d of the native functions, the test expects %d:\n%s", kept, tc.native, report())
			}
			if code, abnormal := runNativeLane(t, "boundary", source.String()); abnormal || code != 42 {
				t.Errorf("the native lane gives %d, want 42 (abnormal %v)\n%s", code, abnormal, report())
			}
		})
	}
}
