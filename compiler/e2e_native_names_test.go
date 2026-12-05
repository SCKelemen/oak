package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// Three names the native lane read as something else, each of which ended
// a build of a program the C lane runs (docs/spec/94-assembler.md §9,
// "Names the lane reads twice"). The checker refused the bodies, or the
// object writer the symbols, so no wrong program was built: the defect
// was the refusal. Each program here builds on the native lane and exits 0.
func TestE2ENativeNamesReadTwice(t *testing.T) {
	requireArm64Host(t)
	cases := []struct {
		name, source string
		// reports are substrings of the native log that must be present.
		reports []string
	}{
		// A function of the program under a float intrinsic's name is a
		// call. The lowering knew; the test for "does this body call" did
		// not, so the caller had no frame and no saved link register.
		{"function_named_as_an_intrinsic", `pub max: (a: u32, b: u32): u32 = a + b + u32(100)

f: (a: u32, b: u32): u32 = max(a, b)

main: (): i32 = f(u32(1), u32(2)) == u32(103) ? 0 | 1
`, []string{"asm unit f: proven"}},
		{"float_function_named_as_an_intrinsic", `max: (a: f64, b: f64): f64 = a + b + 1.0

f: (a: f64, b: f64): f64 = max(a, b) * 2.0 + a

main: (): i32 = i32_trunc_f64(f(3.0, 4.0)) == 19 ? 0 | 1
`, []string{"asm unit f: proven"}},
		// The same name in an index and in a stored value: the places the
		// liveness of a call's operands is decided.
		{"function_named_as_an_intrinsic_in_a_store", `max: (a: u32, b: u32): u32 = (a + b) % u32(4)

main: (): i32 {
  w: [4]u32 = [10, 20, 30, 40]
  a: u32 = 1
  b: u32 = 2
  w[max(a, b)] = max(b, b) + a + b
  w[3] + w[0] + a == u32(14) ? 0 | 1
}
`, nil},
		// An array lowered as its elements goes out of scope with its
		// block. It stayed bound, and a span of the same name in a sibling
		// block was read as the array's elements, which no longer exist.
		{"sibling_blocks_reuse_a_name", `g: (v: []u32): u32 {
  a: u32 = 0
  {
    m: [4]u32 = [1, 2, 3, 4]
    a = m[0] + m[3]
  }
  {
    m: []u32 = v
    a = a + m[1] + len(m)
  }
  a
}

f: (): u32 {
  w: [2]u32 = [10, 20]
  g(view(&w))
}

main: (): i32 = f() == u32(27) ? 0 | 1
`, nil},
		{"sibling_blocks_reuse_a_name_five_ways", `g: (v: []u32): u32 {
  a: u32 = 0
  { m: [4]u32 = [1, 2, 3, 4]
    a = m[0] + m[3] }
  { m: [2]u32 = [7, 9]
    a = a + m[1] }
  { m: u32 = 5
    a = a + m }
  { m: []u32 = v
    a = a + m[1] + len(m) }
  { m: [4]u32 = [1, 2, 3, 4]
    a = a + m[2] }
  a
}

main: (): i32 {
  w: [2]u32 = [10, 20]
  g(view(&w)) == u32(44) ? 0 | 1
}
`, nil},
		// The table t has the data symbol data_t, and a function may be
		// spelled data_t. The array is then no table of the lane: the body
		// that indexes it is the C backend's, and the function keeps its
		// symbol.
		{"table_beside_a_function_of_its_symbol", `t: [4]u32 = [1, 2, 3, 4]

data_t: (i: u32): u32 = i + u32(1)

f: (i: u32): u32 = i < u32(4) ? t[i] + data_t(i) | u32(0)

main: (): i32 = f(u32(2)) == u32(6) ? 0 | 1
`, []string{"f left to the C backend", "asm unit data_t: proven"}},
		{"zero_table_beside_a_function_of_its_symbol", `t: [4]u32

data_t: (i: u32): u32 = i + u32(1)

f: (i: u32): u32 = i < u32(4) ? t[i] + data_t(i) | u32(0)

main: (): i32 = f(u32(2)) == u32(3) ? 0 | 1
`, []string{"f left to the C backend"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var msgs []string
			comp := New().WithSource(tc.name+".oak", tc.source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			report := func() string { return strings.Join(msgs, "\n") }
			if _, err := comp.SemanticModel().Get(); err != nil {
				t.Fatalf("the native lane must build the program: %v\n%s", err, report())
			}
			for _, want := range tc.reports {
				if !strings.Contains(report(), want) {
					t.Errorf("the report lacks %q:\n%s", want, report())
				}
			}
			if strings.Contains(report(), "disagrees") {
				t.Errorf("a unit disagrees with its Oak body:\n%s", report())
			}
			if failures, abnormal := runNativeLane(t, tc.name, tc.source); abnormal || failures != 0 {
				t.Errorf("the native lane computed another value: exit %d, abnormal %v\n%s", failures, abnormal, report())
			}
		})
	}
}

// A natively linked program has no C backend, so a table that is left to
// it is refused, and the refusal says why.
func TestNativeLinkRefusesATableNamedAsAFunctionIs(t *testing.T) {
	requireArm64Host(t)
	const source = `t: [4]u32 = [1, 2, 3, 4]

data_t: (i: u32): u32 = i + u32(1)

main: (): i32 = t[2] + data_t(u32(2)) == u32(6) ? 0 | 1
`
	_, err := New().WithSource("clash.oak", source).EmitExecutable().Get()
	want := "the global t is a table whose data symbol data_t is the name of a function of the program"
	if err == nil || !strings.Contains(err.Error(), want) {
		t.Errorf("the natively linked build answers\n  %v\nwant a refusal that says\n  %s", err, want)
	}
}
