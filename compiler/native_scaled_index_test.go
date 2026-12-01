package compiler

import (
	"strings"
	"testing"
)

func TestNativeScaledIndexKeepsOrderAndWidth(t *testing.T) {
	requireArm64Host(t)
	t.Setenv("OAK_NATIVE_ONLY", "sample,read_next,widened")
	const source = `
read_next: (state: [*]u32): u32 {
  old: u32 = state[0]
  state[0] = old + u32(1)
  old
}
sample: (state: [*]u32, rounds: u32): u32 {
  i: u32 = 0
  result: u32 = 0
  while i < rounds {
    result = read_next(state) - read_next(state) * u32(4)
    i = i + u32(1)
  }
  result
}
widened: (a: u64, x: u32, rounds: u32): u64 {
  n: u32 = rounds
  result: u64 = a
  while n > u32(0) {
    result = result + u64(x * u32(4))
    n = n - u32(1)
  }
  result
}
main: (): i32 {
  state: [1]u32 = [1]u32{0xffffffff}
  y: u32 = sample(span(&state), u32(2))
  y == u32(0xfffffff9) && state[0] == u32(3) && widened(u64(9), u32(0x40000000), u32(1)) == u64(9) ? i32(42) | i32(1)
}`
	host := New().WithSource("scale_order.oak", source)
	if _, code, abnormal := buildAndRunFrom(t, "scale_order_hosted", host); abnormal || code != 42 {
		t.Fatalf("hosted calculation returned %d (abnormal=%v)", code, abnormal)
	}
	if code, diagnostics := nativeLowered(t, "scale_order", source); code != 42 ||
		!strings.Contains(diagnostics, "asm unit sample:") || !strings.Contains(diagnostics, "asm unit widened:") {
		t.Fatalf("native calculation returned %d\n%s", code, diagnostics)
	}
}
