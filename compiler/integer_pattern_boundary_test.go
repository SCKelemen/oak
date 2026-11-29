package compiler

import (
	"strings"
	"testing"
)

func TestU128PatternEquality(t *testing.T) {
	const src = `
pick: (x: u128): i32 = x ? | 0 => 1 | 7 => 2 | 18446744073709551615 => 3 | _ => 4
main: (): i32 {
  high: u128 = u128(1) << u128(64)
  assert(pick(u128(0)) == 1)
  assert(pick(u128(7)) == 2)
  assert(pick(u128(18446744073709551615)) == 3)
  assert(pick(high + u128(7)) == 4)
  assert(pick(u128(0) - u128(1)) == 4)
  42
}`
	t.Run("interpreter", func(t *testing.T) {
		if got := interpretChecked(t, src); got != 42 {
			t.Fatalf("got %d", got)
		}
	})
	t.Run("C", func(t *testing.T) {
		if got := buildAndReturn(t, "u128_pattern", src); got != 42 {
			t.Fatalf("got %d", got)
		}
	})
}

func TestOutOfRangePatternOwnsDiagnostic(t *testing.T) {
	for _, test := range []struct{ name, source string }{
		{"scalar", "pick: (x: u8): i32 = x ? | 18446744073709551615 => 1"},
		{"payload", "Box: type = Some: u8 | None\npick: (x: Box): i32 = x ? | .Some(18446744073709551615) => 1"},
	} {
		t.Run(test.name, func(t *testing.T) {
			_, err := New().WithSource("pattern.oak", test.source+"\nmain: (): i32 = 0\n").Check().Get()
			if err == nil || !strings.Contains(err.Error(), "pattern literal 18446744073709551615 does not fit in scrutinee type u8") || strings.Contains(err.Error(), "OAK-T0201") {
				t.Fatalf("expected the out-of-range pattern literal alone, got %v", err)
			}
		})
	}
}

func TestInRangePatternStillNeedsRemainder(t *testing.T) {
	const src = "pick: (x: u8): i32 = x ? | 255 => 1\nmain: (): i32 = 0\n"
	_, err := New().WithSource("pattern.oak", src).Check().Get()
	if err == nil || !strings.Contains(err.Error(), "OAK-T0201") || strings.Contains(err.Error(), "does not fit") {
		t.Fatalf("expected an exhaustiveness diagnostic for the open integer domain, got %v", err)
	}
}
