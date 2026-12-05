package compiler

import (
	"strings"
	"testing"
)

// An instance of a generic function is a function of the program, and the
// effect analysis reads a call of it as a call of that function: what the
// instance performs is the caller's, and a function value handed to a
// parameter of the instance is held to the parameter's row
// (docs/spec/60-effects-allocation.md sections 2 and 2a,
// docs/spec/20-types.md section 11.2).
//
// The analysis asks the checker what a call is a call of
// (docs/spec/83-modules.md section 3.4), and a call the checker bound to a
// value in scope reaches no function by its name. The record of a call of
// an instance is the instance's. It was not, for one call: the checker
// respells the callee of a call of a constrained function to its instance
// after it has typed the call under the name the program wrote, and the
// call kept that name's record, for a function declared inside a body a
// value in scope. The analysis read the callee's spelling then, and found
// the instance. Asked for the record instead, it read a call through a
// value: the call lost the row check of its arguments, so that `oak vet`
// accepted a function value that performs what the parameter's row
// excludes, and what the instance performs was unknown where the same
// function declared at the package, or without a constraint, names the
// path. The checker makes the record from the instance
// (TestTheCallOfAnInstanceCarriesTheRecordOfTheInstance).
func TestACallOfAnInstanceIsACallOfTheFunctionItNames(t *testing.T) {
	const prelude = "sys: (n: c.Int): c.Int effects { Os.Syscall } = c.extern(\"abs\")\nShape: type = { v: u32 }\nHas: type = struct { v: u32 }\n"
	// A placement declares g where the row says, and f around the call.
	placements := []struct {
		name string
		// program writes the program from the declaration of g, the
		// clause of f and the call.
		program func(g, clause, call string) string
	}{
		{"a constrained function declared in the body", func(g, clause, call string) string {
			return "f: (x: u32): u32" + clause + " {\n  " + strings.Replace(g, "[T]", "[T: Shape]", 1) + "\n  " + call + "\n}\n"
		}},
		{"a constrained function of the package", func(g, clause, call string) string {
			return strings.Replace(g, "[T]", "[T: Shape]", 1) + "\nf: (x: u32): u32" + clause + " {\n  " + call + "\n}\n"
		}},
		{"a function declared in the body without a constraint", func(g, clause, call string) string {
			return "f: (x: u32): u32" + clause + " {\n  " + g + "\n  " + call + "\n}\n"
		}},
		{"a function of the package without a constraint", func(g, clause, call string) string {
			return g + "\nf: (x: u32): u32" + clause + " {\n  " + call + "\n}\n"
		}},
	}
	for _, test := range []struct {
		name, g, clause, call string
		// code and says are the refusal; code is "" for a program the
		// analysis accepts.
		code, says string
	}{
		{"an instance that performs nothing, under an empty row",
			"g[T]: (p: T, n: u32): u32 = n", " effects { }", "g(Has { v: x }, x)", "", ""},
		{"a function value that performs what the row of the instance's parameter excludes",
			"g[T]: (p: T, n: u32, run: (c.Int) -> c.Int effects { }): u32 = n", "", "g(Has { v: x }, x, sys)",
			CodeEffectRow, "the value for parameter run of g[Has], whose type allows effects {  }, performs Os.Syscall: sys"},
		{"an instance that performs what the caller forbids",
			"g[T]: (p: T, n: u32): u32 = u32_bits_i32(i32(sys(c.Int(i32_bits_u32(n)))))", " forbids { Os.Syscall }", "g(Has { v: x }, x)",
			CodeEffectForbidden, "which sys performs: f -> g[Has] -> sys"},
		{"an instance that performs what the caller's empty row excludes",
			"g[T]: (p: T, n: u32): u32 {\n    arm64.isb()\n    n\n  }", " effects { }", "g(Has { v: x }, x)",
			CodeEffectBody, "f -> g[Has] -> arm64.isb"},
	} {
		for _, placement := range placements {
			t.Run(test.name+", "+placement.name, func(t *testing.T) {
				source := prelude + placement.program(test.g, test.clause, test.call) + "\nmain: (): i32 = f(u32(42)) == u32(42) ? 42 | 1\n"
				for lane, check := range map[string]func(Compilation) error{
					"a check":         func(comp Compilation) error { _, err := comp.Check().Get(); return err },
					"a check for vet": func(comp Compilation) error { _, err := comp.WithCodegenChecks().Check().Get(); return err },
					"a build":         func(comp Compilation) error { _, err := comp.EmitC().Get(); return err },
				} {
					err := check(New().WithSource("instance.oak", source))
					switch {
					case test.code == "" && err != nil:
						t.Errorf("%s: refused: %v\n%s", lane, err, source)
					case test.code != "" && (err == nil || !strings.Contains(err.Error(), test.code) || !strings.Contains(err.Error(), test.says)):
						t.Errorf("%s: want %s saying %q, got %v\n%s", lane, test.code, test.says, err, source)
					}
				}
			})
		}
	}
}
