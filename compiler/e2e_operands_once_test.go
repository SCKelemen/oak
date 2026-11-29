package compiler

import "testing"

// TestE2EOperandsEvaluatedOnce checks two bounds-checked forms against
// one left-to-right evaluation (docs/spec/10-syntax.md section 3d). The C
// emitter wrote an operand twice, so the check saw one value and the
// access another (review: redteam-memory-safety MS-1 (b) and (c)):
//   - a slice of an owned array spelled each bound once for the check and
//     again for the length, so `a[u32(0):next()]` checked 4 and took 4096
//     elements of 4 (ASan: stack-buffer-overflow);
//   - a record element read through a view that is not a name spelled the
//     view for the base and again for the length, so `pick(v)[i].x` checked
//     one view and read another.
//
// The slice sums to 14; the element access traps (index 1 of a one-element
// view).
func TestE2EOperandsEvaluatedOnce(t *testing.T) {
	slice := "COUNTER: u32 = 0\nspin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))\n" +
		"next: (): u32 {\n  COUNTER = COUNTER + u32(1) + spin(u32(2))\n  COUNTER == u32(1) ? u32(4) | u32(4096)\n}\n" +
		"sum: (v: []u8): u32 {\n  t: u32 = 0\n  i: u32 = 0\n  while i < len(v) {\n    t = t + u32(v[i])\n    i = i + u32(1)\n  }\n  t\n}\n" +
		"main: (): i32 {\n  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }\n  s: []u8 = a[u32(0):next()]\n  i32_bits_u32(sum(s) + len(s))\n}\n"
	if code, abnormal := buildAndRun(t, "slice_once", slice); abnormal || code != 14 {
		t.Fatalf("slice: exit = (%d, abnormal=%v), want 14", code, abnormal)
	}
	element := "Rec: type = struct { x: u32, y: u32 }\nCOUNTER: u32 = 0\nspin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))\n" +
		"pick[R]: (v: View[Rec, R]): View[Rec, R] {\n  COUNTER = COUNTER + u32(1) + spin(u32(2))\n  COUNTER == u32(1) ? subslice(v, u32(7), u32(1)) | v\n}\n" +
		"peek: (v: []Rec, i: u32): u32 = pick(v)[i].x\n" +
		"main: (): i32 {\n  recs: [8]Rec\n  recs[7].x = 5\n  i32_bits_u32(peek(view(&recs), u32(1)))\n}\n"
	if code, abnormal := buildAndRun(t, "element_once", element); !abnormal {
		t.Fatalf("element: exit = %d, want the bounds trap (index 1 of a one-element view)", code)
	}
}

func TestE2ESliceSuffixUsesFirstReceiverLength(t *testing.T) {
	const source = `
CALLS: u32 = 0
pick[R]: (v: View[u8,R]): View[u8,R] {
  CALLS = CALLS + u32(1)
  CALLS == u32(1) ? v | subslice(v, 0, 1)
}
main: (): i32 {
  a: [3]u8 = [11,20,21]
  v: []u8 = view(&a)
  s: []u8 = pick(v)[1:]
  i32_bits_u32(u32(s[0]) + u32(s[1]) + CALLS)
}
`
	if code, abnormal := buildAndRun(t, "suffix_once", source); abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v), want 42", code, abnormal)
	}
}

func TestE2EOwnedArraySliceInExpression(t *testing.T) {
	const source = `
main: (): i32 {
  a: [3]u8 = [10,20,21]
  i32_bits_u32(u32(a[1:][1]) + u32(a[0:2][1]) + len(a[2:]))
}
`
	if code, abnormal := buildAndRun(t, "owned_slice_value", source); abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v), want 42", code, abnormal)
	}
}
