package compiler

import "testing"

func TestNestedValueMatchEvaluatesOnce(t *testing.T) {
	const src = `State: type = A: u32 | B
next: (n: [*]u32):u32 {
  n[0] = n[0] + 1
  n[0]
}
sample: (n: [*]u32):u32 {
  v := u32(10) + (next(n) ? | 0 => u32(70) | 2 => u32(40) | _ => u32(3))
  v + n[0]
}
score: (s: State):u32 {
  v := u32(10) + (s ? | .A(x) => x | .B => u32(3))
  v
}
guarded: (skip: Bool, s: State, counter: [*]u32): Bool {
  skip || (s ? | .A(x) => { counter[0] = x; true } | .B => false)
}
main: ():i32 {
  n:[1]u32
  assert(sample(span(&n))==u32(14))
  assert(score(.A(u32(32)))==u32(42))
  assert(score(.B)==u32(13))
  assert(guarded(true,.A(u32(55)),span(&n)))
  assert(n[0]==u32(1))
  assert(guarded(false,.A(u32(55)),span(&n)))
  assert(n[0]==u32(55))
  assert(!guarded(false,.B,span(&n)))
  42
}
`
	if got := interpretChecked(t, src); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if got, abnormal := buildAndRun(t, "nested_value_match", src); abnormal || got != 42 {
		t.Fatalf("C returned %d, abnormal %v", got, abnormal)
	}
}
