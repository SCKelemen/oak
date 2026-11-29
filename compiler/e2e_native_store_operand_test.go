package compiler

import "testing"

func TestNativeIndexedStoreOperandOrder(t *testing.T) {
	requireOperandOrder(t, `
pub index_digit: (trace: [*]u32): u32 { trace[0] = trace[0] * 10 + 1; u32(0) }
pub value_digit: (trace: [*]u32): u32 { trace[0] = trace[0] * 10 + 2; u32(7) }
pub owned: (trace: [*]u32): u32 {
  a: [2]u32 = [3,4]
  a[index_digit(trace)] = value_digit(trace)
  a[0] + a[1]
}
pub borrowed: (a: [*]u32, trace: [*]u32): () {
  a[index_digit(trace)] = value_digit(trace)
}
pub snapshot: (n: i32): i32 {
  a: [2]i32 = [3,4]
  i: i32 = 0
  a[i] = true ? { i = 1; n } | 9
  a[0] * 10 + a[1]
}
main: (): i32 {
  trace: [1]u32
  a: [2]u32 = [3,4]
  assert(owned(span(&trace)) == 11)
  assert(trace[0] == 12)
  borrowed(span(&a), span(&trace))
  assert(trace[0] == 1212)
  assert(a[0] == 7)
  snapshot(7)
}
`, 74)
}
