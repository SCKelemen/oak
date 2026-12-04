package typechecker

import (
	"strings"
	"testing"
)

// A literal that no context gives a type is an int
// (docs/spec/25-type-inference.md section 3a) and is held to the range of
// int, as a literal that a context types is held to the range of that type
// (OAK-T1501). The checker asked it only where an operator passed int down:
// `(0 - 4294967295) < 0` was refused, and `4294967295 > 0`, `-4294967295 <
// 0` and `y := 4294967295` were accepted, to be read at 64 bits by the C
// lane and the interpreter and at 32 by the native lane
// (int_default.go).

func TestALiteralWithoutContextIsHeldToTheRangeOfInt(t *testing.T) {
	const pastInt = "literal 4294967295 does not fit in type int"
	for _, tc := range []struct {
		name, source string
		intSize      int
		want         string
	}{
		// Where the checker gives the literal the type int itself.
		{"the left operand of a comparison", "f: (): Bool = 4294967295 > 0\n", 32, pastInt},
		{"the first operand of an equality", "f: (): Bool = 4294967295 == 0\n", 32, pastInt},
		{"under a minus", "f: (): Bool = -4294967295 < 0\n", 32, "literal -4294967295 does not fit in type int"},
		{"an inferred binding", "f: (): Bool {\n  y := 4294967295\n  y > 0\n}\n", 32, pastInt},
		{"an inferred binding of a negated literal", "f: (): Bool {\n  y := -2147483649\n  y < 0\n}\n", 32, "literal -2147483649 does not fit in type int"},
		{"an element of an inferred list", "f: (): Bool {\n  xs := [4294967295, 1]\n  xs[0] > 0\n}\n", 32, pastInt},
		{"an arm of an inferred conditional", "f: (c: Bool): Bool {\n  y := c ? 4294967295 | 0\n  y > 0\n}\n", 32, pastInt},
		{"an operand of && after a comparison", "f: (): Bool = true && 4294967295 > 0\n", 32, pastInt},
		{"the argument of an assertion", "f: (): () {\n  assert(4294967295 > 0)\n}\n", 32, pastInt},
		{"an operand of assert_ne", "f: (): () {\n  y := 5\n  assert_ne(y, 4294967295)\n}\n", 32, pastInt},
		{"a discarded value", "f: (): () {\n  _ = 4294967295\n}\n", 32, pastInt},
		{"the body of a theorem", "holds: theorem () { 4294967295 > 0 }\n", 32, pastInt},
		{"an argument of a method whose parameter is an int", "S: type = | A | B: u32\nfn (v: S) add(n: int) -> int = n\nf: (): Bool {\n  s: S = .A\n  s.add(4294967295) > 0\n}\n", 32, pastInt},
		{"the first literal past 32 bits", "f: (): Bool = 2147483648 > 0\n", 32, "literal 2147483648 does not fit in type int"},
		{"a literal past 64 bits where int has 64", "f: (): Bool = 9223372036854775808 > 0\n", 64, "literal 9223372036854775808 does not fit in type int"},
		// What int holds.
		{"the last int", "f: (): Bool = 2147483647 > 0\n", 32, ""},
		{"the least int, which is one constant", "f: (): Bool = -2147483648 < 0\n", 32, ""},
		{"the least int bound to a name", "f: (): Bool {\n  y := -2147483648\n  y < 0\n}\n", 32, ""},
		{"a literal past 32 bits where int has 64", "f: (): Bool = 4294967295 > 0\n", 64, ""},
		// What a context types, also where the checker reads the
		// expression once without one.
		{"the argument of a constructor", "f: (): Bool = u64(4294967295) > u64(0)\n", 32, ""},
		{"a negated argument of a constructor", "f: (): Bool = i64(-5000000000) < i64(0)\n", 32, ""},
		{"a sum under a constructor", "f: (): Bool = u64(4294967295 + 1) > u64(0)\n", 32, ""},
		{"a minus over a sum under a constructor", "f: (): Bool = i64(-(4294967295 + 2)) < i64(0)\n", 32, ""},
		{"the arms of a conditional under a constructor", "f: (c: Bool): i64 = i64(c ? -5000000000 | 5000000000)\n", 32, ""},
		{"a declared type", "f: (): Bool {\n  x: i64 = -4294967295\n  x < i64(0)\n}\n", 32, ""},
		{"the arms of a conditional with a declared type", "f: (c: Bool): Bool {\n  x: i64 = c ? 4294967295 | 0\n  x > i64(0)\n}\n", 32, ""},
		{"a typed operand on the left", "f: (x: u64): Bool = x > 4294967295\n", 32, ""},
		{"a typed operand on the right", "f: (x: u64): Bool = 4294967295 < x\n", 32, ""},
		{"an argument of a function", "g: (n: i64): i64 = n\nf: (): Bool = g(4294967295) > i64(0)\n", 32, ""},
		{"a returned value", "f: (): i64 = 4294967295\n", 32, ""},
		{"a field of a record", "P: type = struct { v: i64 }\nf: (): P = P { v: 4294967295 }\n", 32, ""},
		{"an element of a declared array", "f: (): [2]i64 = [4294967295, 1]\n", 32, ""},
		{"an explicit instance of a generic function", "id[T]: (x: T): T = x\nf: (): Bool = id[i64](4294967295) > i64(0)\n", 32, ""},
		// What the checker already refused, with the same words.
		{"under an arithmetic operator", "f: (): Bool = (0 - 4294967295) < 0\n", 32, pastInt},
		{"the second operand of a comparison", "f: (): Bool = 0 < 4294967295\n", 32, pastInt},
		{"a declared int", "f: (): int = 4294967295\n", 32, pastInt},
	} {
		t.Run(tc.name, func(t *testing.T) {
			checker := setupTypeChecker(tc.source)
			checker.SetIntSize(tc.intSize)
			checker.CheckProgram(parseSyntaxSpec(t, tc.source))
			errs := checker.Errors()
			if tc.want == "" {
				if len(errs) != 0 {
					t.Fatalf("unexpected errors: %v", errs)
				}
				return
			}
			if len(errs) != 1 || !strings.Contains(errs[0], tc.want) {
				t.Fatalf("errors %q, want one that says %q", errs, tc.want)
			}
		})
	}
}

// Each literal is reported once, in the order of the source, however many
// times the checker reads it: a template is checked for each
// instantiation, at one place.
func TestALiteralPastIntIsReportedOnceInSourceOrder(t *testing.T) {
	const source = `g: (): Bool = 4294967294 > 0
above[T]: (x: T): Bool {
  first := 4294967295 > 0
  second := -4294967296 < 0
  first && second
}
f: (): Bool = above(u8(1)) && above(u16(1)) && 4294967297 > 0
`
	checker := setupTypeChecker(source)
	checker.SetIntSize(32)
	checker.CheckProgram(parseSyntaxSpec(t, source))
	errs := checker.Errors()
	want := []string{
		"literal 4294967294 does not fit in type int",
		"literal 4294967295 does not fit in type int",
		"literal -4294967296 does not fit in type int",
		"literal 4294967297 does not fit in type int",
	}
	if len(errs) != len(want) {
		t.Fatalf("%d errors, want %d: %q", len(errs), len(want), errs)
	}
	for i, said := range want {
		if !strings.Contains(errs[i], said) {
			t.Errorf("error %d is %q, want %q", i, errs[i], said)
		}
	}
}
