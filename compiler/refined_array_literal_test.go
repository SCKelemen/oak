package compiler

import "testing"

func TestRefinedArrayLiteralValueFlow(t *testing.T) {
	const src = `Positive: type = u8 where value > u8(0)
Row: type = struct { pair: [2]Positive }
make_row: (a: Positive, b: Positive): Row = Row { pair: [a, b] }
trace: u32 = 0
pub hold: (v: [2]Positive): [2]Positive { trace = trace * 10 + 1; v }
pub mark_index: (): u32 { trace = trace * 10 + 2; 1 }
pub take_pair: (v: [2]Positive, n: u32): u8 = u8(v[n])
main: (): i32 {
  row := make_row(Positive(17), Positive(25))
  values := row.pair
  x := take_pair(values, u32(0))
  y := take_pair(hold([Positive(3), Positive(25)]), mark_index())
  assert(trace == 12)
  i32(x + y)
}`
	if got := interpretChecked(t, src); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if got := buildAndReturn(t, "refined_array_literal", src); got != 42 {
		t.Fatalf("C returned %d", got)
	}
}
