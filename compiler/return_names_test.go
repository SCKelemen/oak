package compiler

import "testing"

func TestGeneratedReturnNamesPreserveSourceBindings(t *testing.T) {
	const source = `
return__operand_1: i32 = 39
keep: (b: Bool): i32 {
  values := [2]i32{i32(3), b ? { return 11 } | return__operand_1}
  values[0] + values[1]
}
loop: (return__value: i32, return__done: Bool): i32 {
  while return__done { return return__value }
  9
}
main: (): i32 {
  assert(keep(false) == 42)
  assert(keep(true) == 11)
  assert(loop(42, true) == 42)
  assert(loop(7, false) == 9)
  42
}`
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if got := buildAndReturn(t, "return_names", source); got != 42 {
		t.Fatalf("compiled program returned %d", got)
	}
}
