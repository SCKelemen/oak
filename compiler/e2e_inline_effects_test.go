package compiler

import "testing"

// TestE2EInlineKeepsCallByValueAndOrder checks the source-level inliner
// against left-to-right, call-by-value evaluation (docs/spec/10-syntax.md
// section 3d) on the shapes a review found it miscompiling at every --opt
// level. It modeled only writes through span parameters as effects, so a
// helper writing package state was spliced as if pure: an argument naming
// a global became a by-name read of it, and a helper's body ran ahead of
// operands to its left. Each program exits 42 under the interpreter's
// order, at every optimization level.
func TestE2EInlineKeepsCallByValueAndOrder(t *testing.T) {
	cases := map[string]string{
		// The argument is the global's value at the call (41), not the
		// value the callee stores before reading its parameter.
		"argument naming a global the callee writes": "current: u32 = 41\n\nexchange: (next: u32, old: u32): u32 {\n  current = next\n  old\n}\n\nmain: (): i32 {\n  i32_bits_u32(exchange(u32(7), current) + u32(1))\n}\n",
		// slow_a runs before mark_b: journal reads 12, and r is 3.
		"two calls keep their order": "journal: u32 = 0\n\nslow_a: (): u32 {\n  i: u32 = 0\n  while i < u32(1) {\n    i = i + u32(1)\n  }\n  journal = journal * u32(10) + u32(1)\n  u32(1)\n}\n\nmark_b: (): u32 {\n  journal = journal * u32(10) + u32(2)\n  u32(2)\n}\n\npair: (a: u32, b: u32): u32 = a + b\n\nmain: (): i32 {\n  r: u32 = pair(slow_a(), mark_b())\n  i32_bits_u32(journal + r + u32(27))\n}\n",
		// g is read before bump changes it: 4 * 10 + 5 - 3.
		"a read before a writing call": "g: u32 = 4\nbump: (): u32 {\n  g = g + 1\n  g\n}\nmain: (): i32 {\n  i32_bits_u32(g * u32(10) + bump() - u32(3))\n}\n",
	}
	for name, src := range cases {
		for _, opt := range []string{"0", "2"} {
			t.Run(name+"/O"+opt, func(t *testing.T) {
				t.Setenv("OAKOPT", opt)
				if code, abnormal := buildAndRun(t, "inline", src); abnormal || code != 42 {
					t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
				}
			})
		}
	}
}
