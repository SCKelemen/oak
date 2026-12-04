package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// An operator over literals alone has one value on every lane: the one the
// language gives it at the type its context gives it
// (docs/spec/25-type-inference.md section 3a, docs/spec/20-types.md section
// 11.1). The C backend left three kinds of it to the C compiler, which
// computes in int or wider, or not at all
// (docs/notes/library-language-requests-2026-11.md, D53):
//
//   - a division or a remainder by a literal zero, which the checker
//     accepts, was undefined behavior in the emitted C: the built program
//     gave one value at one optimization level and another, or none, at the
//     next, where the native lane and the interpreter trap;
//   - a minus over more than one literal was negated in int: `-(3 - 2)`
//     beside a u8 was -1, not 255, and `-(-127 - 1)` beside an i8 was 128,
//     not -128, so a comparison with them gave the other answer, and at i32
//     and i64 the negation of the least value overflowed in C;
//   - a complement of a literal beside a u32 was a negative int or long.
//
// The provers decided theorems over the second kind that the built
// program contradicted.

func TestAnOperatorOverLiteralsHasOneValueOnEveryLane(t *testing.T) {
	for _, tc := range []struct {
		name, source string
	}{
		{"a_minus_over_a_difference_at_u8", `f: (): Bool = -(3 - 2) > u8(0)
g: (): u8 = -(3 - 2)
main: (): i32 = (f() ? i32(40) | i32(0)) + (g() == u8(255) ? i32(2) | i32(0))
`},
		{"a_minus_over_the_least_i8", `f: (): Bool = -(-127 - 1) < i8(0)
g: (): Bool = -(-128) < i8(0)
h: (): Bool = -(127 + 1) < i8(0)
main: (): i32 = (f() ? i32(30) | i32(0)) + (g() ? i32(10) | i32(0)) + (h() ? i32(2) | i32(0))
`},
		{"a_minus_over_the_least_i32_and_i64", `f: (): i32 = -(-2147483647 - 1)
g: (): i64 = -(-9223372036854775807 - 1)
h: (x: i32): i32 = x * -(2147483647 + 1)
main: (): i32 = (f() < i32(0) ? i32(30) | i32(0)) + (g() < i64(0) ? i32(10) | i32(0)) + (h(i32(1)) == f() ? i32(2) | i32(0))
`},
		{"a_complement_of_literals_beside_a_u32", `f: (): Bool = u32(0) == ^4294967295
g: (): Bool = u32(4294967295) == (^0 | 4294967295)
h: (): Bool = (u32(1) | ^4294967294) == u32(1)
k: (): Bool = u32(1) < ^4294967294
main: (): i32 = (f() ? i32(20) | i32(0)) + (g() ? i32(10) | i32(0)) + (h() ? i32(8) | i32(0)) + (k() ? i32(0) | i32(4))
`},
		{"a_complement_of_literals_at_u64_and_u8", `f: (): Bool = u64(0) == ^18446744073709551615
g: (): Bool = u8(250) == ^5
h: (): u64 = ^5
main: (): i32 = (f() ? i32(30) | i32(0)) + (g() ? i32(10) | i32(0)) + (h() == u64(18446744073709551610) ? i32(2) | i32(0))
`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := func() Compilation { return New().WithSource("literals.oak", tc.source) }
			if _, err := comp().WithCodegenChecks().Check().Get(); err != nil {
				t.Fatalf("a check for vet: %v", err)
			}
			checkOnEveryLane(t, "literals_"+tc.name, comp, 42, false)
		})
	}
}

// A division or a remainder by a literal zero traps where it is evaluated,
// on every lane and in every position: the body itself, an argument, an
// index, a shift count, beside a typed operand, and under a minus.
func TestALiteralDivisionByZeroTrapsOnEveryLane(t *testing.T) {
	for _, tc := range []struct {
		name, source, says string
	}{
		{"a_quotient", "f: (): u32 = 7 / 0\nmain: (): i32 = f() == u32(0) ? i32(1) | i32(2)\n", "division by zero"},
		{"a_remainder", "f: (): u32 = 7 % 0\nmain: (): i32 = f() == u32(0) ? i32(1) | i32(2)\n", "modulo by zero"},
		{"a_signed_quotient", "f: (): i64 = -7 / 0\nmain: (): i32 = f() == i64(0) ? i32(1) | i32(2)\n", "division by zero"},
		{"a_quotient_at_u8_by_a_difference", "f: (): u8 = (255 + 1) / (2 - 2)\nmain: (): i32 = f() == u8(0) ? i32(1) | i32(2)\n", "division by zero"},
		{"a_quotient_at_u128", "f: (): u128 = 7 / 0\nmain: (): i32 = f() == u128(0) ? i32(1) | i32(2)\n", "division by zero"},
		{"a_sum_over_a_quotient", "f: (): u32 = (7 / 0) + 1\nmain: (): i32 = f() == u32(0) ? i32(1) | i32(2)\n", "division by zero"},
		{"a_product_of_a_quotient_and_zero", "f: (): i32 = (7 / 0) * 0\nmain: (): i32 = f() == i32(0) ? i32(1) | i32(2)\n", "division by zero"},
		{"a_minus_over_a_quotient", "f: (): i32 = -(7 / 0)\nmain: (): i32 = f() == i32(0) ? i32(1) | i32(2)\n", "division by zero"},
		{"a_quotient_beside_a_typed_operand", "f: (x: u8): u8 = x + (7 / 0)\nmain: (): i32 = f(u8(1)) == u8(0) ? i32(1) | i32(2)\n", "division by zero"},
		{"a_quotient_as_an_argument", "g: (x: u32): u32 = x\nf: (): u32 = g(7 % 0)\nmain: (): i32 = f() == u32(0) ? i32(1) | i32(2)\n", "modulo by zero"},
		{"a_quotient_as_an_index", "t: [4]u8 = [10, 20, 30, 40]\nf: (): u8 = t[7 / 0]\nmain: (): i32 = f() == u8(0) ? i32(1) | i32(2)\n", "division by zero"},
		{"a_quotient_as_a_shift_count", "f: (): u8 = 1 << (7 / 0)\nmain: (): i32 = f() == u8(0) ? i32(1) | i32(2)\n", "division by zero"},
		{"a_quotient_in_a_condition", "f: (): u32 = (7 / 0) == u32(0) ? u32(1) | u32(2)\nmain: (): i32 = f() == u32(0) ? i32(1) | i32(2)\n", "division by zero"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := func() Compilation { return New().WithSource("traps.oak", tc.source) }
			if _, err := comp().WithCodegenChecks().Check().Get(); err != nil {
				t.Fatalf("a check for vet: %v", err)
			}
			t.Run("interpreter", func(t *testing.T) {
				if said := interpreterStops(t, comp()); !strings.Contains(said, tc.says) {
					t.Errorf("the interpreter says %q, want %q", said, tc.says)
				}
			})
			t.Run("c", func(t *testing.T) {
				if _, code, abnormal := buildAndRunFrom(t, "traps_"+tc.name, comp()); !abnormal {
					t.Errorf("compiled exit=%d, want a trap", code)
				}
			})
			t.Run("native", func(t *testing.T) {
				if code, abnormal := buildNativeAndRun(t, "traps_"+tc.name+"_native", comp()); !abnormal {
					t.Errorf("native exit=%d, want a trap", code)
				}
			})
		})
	}
}

// interpreterStops evaluates main() of comp in the interpreter and returns
// the error it stops with; a program that gives a value fails the test.
func interpreterStops(t *testing.T, comp Compilation) string {
	t.Helper()
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		t.Fatalf("interpreter error evaluating program: %s", e.Message)
	}
	result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
	stopped, isErr := result.(*object.Error)
	if !isErr {
		t.Fatalf("main() gave %s, want it to stop", result.Inspect())
	}
	return stopped.Message
}
