package prove

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/target"
)

// The exhaustive rung evaluates a theorem under the data model of the target
// the program is built for (docs/spec/125-verification.md section 4): an
// integer without a type from its context is an `int`, its arithmetic wraps
// at the target's `int` width, and a binding inferred from it holds an `int`
// of that width. Each theorem below is false at that width and true at any
// wider one; the prover's compilation checked them with a 64-bit `int`,
// which no target has, and decided all of them.
//
// Two more theorems stood here, over a binding inferred from a literal past
// the range of `int`. Such a literal is refused where the program is checked
// (TestALiteralPastIntIsNoTheorem).
func TestExhaustiveRungWrapsIntAtTheTargetWidth(t *testing.T) {
	intBits, _ := target.Host().DataModel()
	last := int64(1)<<(intBits-1) - 1
	half := int64(1) << (intBits / 2)
	src := fmt.Sprintf(`
no_wrap: theorem () {
  x := %[1]d
  x + 1 > x
}

no_wrap_literal: theorem () = %[1]d + 1 > %[1]d

square_is_positive: theorem () {
  x := %[2]d
  x * x != 0
}

below_stays_below: theorem () {
  x := -%[1]d
  x - 2 < x
}

under_a_parameter: theorem (n: u8) {
  x := %[1]d
  x + 1 > x || n > u8(200)
}

doubling: theorem () {
  x := 1
  i := 0
  while i < %[3]d {
    x = x * 2
    i = i + 1
  }
  x != 0
}

main: (): i32 = 0
`, last, half, intBits)
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatal(err)
	}
	if len(results) != 6 {
		t.Fatalf("got %d results, want 6: %+v", len(results), results)
	}
	for _, r := range results {
		if r.Status != Refuted {
			t.Errorf("%s: status %s (%s), want refuted at a %d-bit int", r.Name, r.Status, r.Detail, intBits)
		}
	}
}

// A literal with no context at all is an `int`, and the checker reports an
// error at the literal when the value does not fit its type: inference never
// widens a literal to escape a range error (docs/spec/25-type-inference.md
// section 3a, OAK-T1501). The checker did not ask that of a literal it typed
// `int` for want of a context, so a binding inferred from a literal past the
// range was accepted. #904 made every command agree on what such a binding
// holds, the value wrapped at the target's width, and two theorems of the
// test above held the prover to it: `x > 0` was refuted for `x := 2147483648`
// and for `x := c ? 2147483648 | 1`. The checker holds the literal to the
// range of `int` now, so the prover's compilation refuses both programs and
// no theorem is asked of them
// (docs/notes/library-language-requests-2026-11.md, D53).
func TestALiteralPastIntIsNoTheorem(t *testing.T) {
	intBits, _ := target.Host().DataModel()
	past := uint64(1) << (intBits - 1)
	for _, tc := range []struct{ name, source, place string }{
		{"stored", fmt.Sprintf("past: theorem () {\n  x := %d\n  x > 0\n}\n", past), "2:8"},
		{"chosen", fmt.Sprintf("past: theorem (c: Bool) {\n  x := c ? %d | 1\n  x > 0\n}\n", past), "2:12"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource("theorems.oak", tc.source+"main: (): i32 = 0\n").Check().Get()
			if err == nil {
				t.Fatalf("a binding of %d was accepted at a %d-bit int", past, intBits)
			}
			want := fmt.Sprintf("OAK-T1501]: %s: [type error] literal %d does not fit in type int", tc.place, past)
			if !strings.Contains(err.Error(), want) {
				t.Fatalf("the refusal: %v\nwant: %s", err, want)
			}
		})
	}
}

// A constant wider than `int` keeps its value when its constructor names the
// width: `i64(-5000000000)` is an i64 constant, not an `int` negation widened
// afterwards. Under a 32-bit `int` the interpreter read it as -705032704 and
// these theorems, true in the built program, were refuted.
func TestConstructorConstantsKeepTheirWidth(t *testing.T) {
	src := `
negated: theorem () {
  a: i64 = i64(-5000000000)
  b: i64 = -5000000000
  a == b
}

negated_sum: theorem () {
  a: i64 = i64(-5000000000 + 1)
  a + 4999999999 == 0
}

negated_twice: theorem () {
  a: i64 = i64(-(-5000000000))
  a - 5000000000 == 0
}

least: theorem () {
  a: i64 = i64(-9223372036854775807) - 1
  a < 0 && a - 1 > 0
}

chosen: theorem (c: Bool) {
  a: i64 = i64(c ? -5000000000 | 5000000000)
  a + 5000000000 == 0 || a - 5000000000 == 0
}

main: (): i32 = 0
`
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatal(err)
	}
	if len(results) != 5 {
		t.Fatalf("got %d results, want 5: %+v", len(results), results)
	}
	for _, r := range results {
		if r.Status != Decided {
			t.Errorf("%s: status %s (%s), want decided", r.Name, r.Status, r.Detail)
		}
	}
}

// Only a binding of the default `int` is stored at the width of `int`. An
// inferred binding of any other type keeps its value, in a generic instance
// as elsewhere: the instance at `int` and the instances at wider types share
// a body and must not share its width.
func TestInferredBindingsOfOtherTypesKeepTheirValues(t *testing.T) {
	src := `
pick[T]: (x: T): T {
  kept := x
  kept
}

wide_then_int: theorem () {
  b: u64 = pick(u64(4294967313))
  a := pick(5)
  a == 5 && b == u64(4294967313)
}

int_then_wide: theorem () {
  a := pick(7)
  b: i64 = pick(i64(-5000000000))
  c: u64 = pick(u64(18446744073709551615))
  a == 7 && b == -5000000000 && c == u64(18446744073709551615)
}

inferred_wide: theorem () {
  a: u64 = 4294967313
  copy := a
  sum := a + u64(1)
  copy == u64(4294967313) && sum == u64(4294967314)
}

loop_local: theorem (n: u8) {
  total: u64 = 0
  i: u8 = 0
  while i < n {
    step := u64(4294967296)
    total = total + step
    i = i + u8(1)
  }
  total == u64(n) * u64(4294967296)
}

main: (): i32 = 0
`
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatal(err)
	}
	if len(results) != 4 {
		t.Fatalf("got %d results, want 4: %+v", len(results), results)
	}
	for _, r := range results {
		if r.Status != Decided {
			t.Errorf("%s: status %s (%s), want decided", r.Name, r.Status, r.Detail)
		}
	}
}
