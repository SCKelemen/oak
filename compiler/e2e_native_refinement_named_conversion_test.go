package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A refinement may carry the name of a builtin the native lane reads by
// its spelling. Under a primitive's name the lane already left the
// function to the C backend; under a conversion's, `u8_trunc_u32: type =
// u32 where value > 5`, it lowered the construction as the truncation and
// the verifier, reading the Oak body the same way, proved it: 300 came
// out as 44 with a proven unit (docs/spec/94-assembler.md §9, "A
// refinement named like a primitive"). Every such name leaves the
// function to the C backend, and the program has its value, or its trap
// where the value is outside the predicate.
func TestE2ENativeRefinementNamedLikeABuiltinIsLeftToC(t *testing.T) {
	requireArm64Host(t)
	// One or more of each family the lane reads by name (asm
	// nativeBuiltinSpelling): the scalars, the conversion rows, the
	// arithmetic family, the float intrinsics, the atomics, and the
	// builtins over aggregates. A sweep of every lower-case string of
	// `nativegen/`, `asm/`'s lowering, `typechecker/` and `semir/` as a
	// refinement's name (1,399 the checker takes) found no other name
	// with a proven unit or a value other than 42.
	for _, name := range []string{
		"u8", "i64", "byte", "rune",
		"u8_trunc_u32", "u8_bits_i8", "u8_saturating_u32", "u32_bits_f32", "f32_round_i32",
		"u32_saturating_add", "u8_trapping_sub", "i64_saturating_mul",
		"sqrt", "abs", "min", "max", "fma", "is_nan", "total_order",
		// `span`, `view`, `subslice` and the atomics are in the lane's
		// list too; the borrow checker (the first three) and the checker
		// (the atomics) refuse a program that constructs a refinement
		// under one of them.
		"len", "assert",
	} {
		t.Run(name, func(t *testing.T) {
			source := fmt.Sprintf(`%[1]s: type = u32 where value > 5
f: (x: u32): u32 = u32(%[1]s(x))
main: (): i32 = f(u32(300)) == u32(300) ? 42 | 7
`, name)
			var msgs []string
			comp := New().WithSource("refined.oak", source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			report := func() string { return strings.Join(msgs, "\n") }
			if _, err := comp.SemanticModel().Get(); err != nil {
				t.Fatalf("the native lane must build the program: %v\n%s", err, report())
			}
			// A name the root gives up (ast.GivenUpName) reaches the lane
			// as a refinement under a spelling of its own, and the
			// function is left to the C backend as any refinement's
			// construction is; a name it keeps (a float intrinsic's) is
			// still caught by the lane's guard for a builtin's spelling.
			// Either way the report names the refinement as the program
			// wrote it.
			guarded := "the refinement " + name + " shadows a native primitive"
			construction := "f left to the C backend (a call to " + name + ")"
			if !strings.Contains(report(), guarded) && !strings.Contains(report(), construction) {
				t.Errorf("the report lacks %q and %q:\n%s", guarded, construction, report())
			}
			if strings.Contains(report(), "0own_") {
				t.Errorf("the report prints an internal spelling:\n%s", report())
			}
			// No unit is proven. (A caller that is a unit of the lane
			// is trusted, and the lane's remark on its optimized forms
			// says "only proven selects an optimized body".)
			if strings.Contains(report(), ": proven") || strings.Contains(report(), "comparison proven") {
				t.Errorf("a unit over the refinement's construction is proven:\n%s", report())
			}
			if code, abnormal := runNativeLane(t, "refined", source); abnormal || code != 42 {
				t.Errorf("the native lane gives %d, want 42 (abnormal %v)\n%s", code, abnormal, report())
			}
			// Outside the predicate the construction traps, and the trap
			// survives: read as the builtin, the construction of 3 was a
			// value and the program went on.
			outside := fmt.Sprintf(`%[1]s: type = u32 where value > 5
seed: u32 = 3
f: (): u32 = u32(%[1]s(seed))
main: (): i32 = f() == u32(3) ? 42 | 7
`, name)
			if code, abnormal := runNativeLane(t, "refined_outside", outside); !abnormal {
				t.Errorf("outside the predicate the native lane gives %d; want the construction's trap", code)
			}
		})
	}
}
