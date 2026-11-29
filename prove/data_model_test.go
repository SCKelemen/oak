package prove

import (
	"fmt"
	"testing"

	"github.com/SCKelemen/oak/target"
)

// The exhaustive rung evaluates a theorem under the data model of the target
// the program is built for (docs/spec/125-verification.md section 3): an
// integer without a type from its context is an `int`, and its arithmetic
// wraps at the target's `int` width. Each theorem below is false at that
// width and true at any wider one; the prover's compilation checked them
// with a 64-bit `int`, which no target has, and decided all of them.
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
