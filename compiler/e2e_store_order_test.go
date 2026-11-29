package compiler

import "testing"

// TestE2EIndexedStoreOrder checks indexed stores against left-to-right
// evaluation (docs/spec/10-syntax.md section 3d): the index is evaluated
// once, before the stored value. Two miscompiles found in review stored
// out of bounds from safe code: the store macro evaluated a call index
// twice (checked at one index, wrote at the next), and a global index was
// read after the call that produced the stored value advanced it, because
// a plain name was never copied out of an unsequenced group. Each callee
// loops once so the source-level inliner leaves the call in place. Each
// program exits 42.
func TestE2EIndexedStoreOrder(t *testing.T) {
	const advance = "i: u32 = 0\n  while i < u32(1) {\n    cursor = cursor + u32(1000)\n    i = i + u32(1)\n  }\n"
	cases := map[string]string{
		"global index, owned array": "cursor: u32 = 0\nnext_byte: (): u8 {\n  " + advance + "  u8(42)\n}\n\nmain: (): i32 {\n  buf: [4]u8\n  buf[cursor] = next_byte()\n  i32(buf[0])\n}\n",
		"global index, span":        "cursor: u32 = 0\nnext_byte: (): u8 {\n  " + advance + "  u8(42)\n}\n\nfill: (out: [*]u8): () {\n  out[cursor] = next_byte()\n}\n\nmain: (): i32 {\n  buf: [4]u8\n  fill(span(&buf))\n  i32(buf[0])\n}\n",
		"call index evaluated once": "calls: u32 = 6\nnext: (): u32 {\n  i: u32 = 0\n  while i < u32(1) {\n    calls = calls + u32(1)\n    i = i + u32(1)\n  }\n  calls\n}\n\nmain: (): i32 {\n  a: [8]u8\n  a[next()] = u8(42)\n  i32(a[7])\n}\n",
		// The same rule for an operator: the global is read before the
		// call that changes it (1 + 41).
		"global operand before a call": "counter: u32 = 1\nbump: (): u32 {\n  i: u32 = 0\n  while i < u32(1) {\n    counter = counter + u32(40)\n    i = i + u32(1)\n  }\n  counter\n}\n\nmain: (): i32 {\n  r: u32 = counter + bump()\n  i32_bits_u32(r)\n}\n",
	}
	for name, src := range cases {
		t.Run(name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, "store", src); abnormal || code != 42 {
				t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
			}
		})
	}
}
