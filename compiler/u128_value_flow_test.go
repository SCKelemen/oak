package compiler

import "testing"

func TestU128ContextualLiteralArithmetic(t *testing.T) {
	const src = `
Result[T,E]: type = Ok: T | Err: E
Overflow: type = | Overflow
Stamp: type = struct { value: u128 }
WRAPPED: u128 = 18446744073709551615 + 1
NEXT: u128 = WRAPPED + 17
wide_check: (largest_low: u128, one: u128): i32 {
  high: u128 = u128(1) << u128(64)
  assert(largest_low + one == high)
  assert(-one == u128(0) - u128(1))
  assert(^one == -one - one)
  assert_eq(largest_low, u128(18446744073709551615))
  assert_eq(u128(18446744073709551615), largest_low)
  left := Stamp { value: largest_low }
  right := Stamp { value: u128(18446744073709551615) }
  assert(left == right && right == left)
  fits := u64_checked_u128(largest_low) ? .Ok(v) => v == u64(18446744073709551615) | .Err(_) => false
  assert(fits)
  42
}
main: (): i32 {
  largest_low: u128 = 18446744073709551615
  one: u128 = 1
  assert(wide_check(largest_low, one) == 42)
  computed: u128 = 18446744073709551615 + 1
  assert(computed == WRAPPED && computed == u128(1) << u128(64))
  assert(NEXT == computed + 17)
  wide_check(u64(18446744073709551615), u64(1))
}`
	t.Run("interpreter", func(t *testing.T) {
		if got := interpretChecked(t, src); got != 42 {
			t.Fatalf("got %d", got)
		}
	})
	t.Run("C", func(t *testing.T) {
		if got := buildAndReturn(t, "u128_context", src); got != 42 {
			t.Fatalf("got %d", got)
		}
	})
}
