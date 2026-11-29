package asm

import (
	"fmt"
	"testing"
)

func TestArm64WordArgumentsHaveUnspecifiedUpperHalf(t *testing.T) {
	for _, tc := range []struct{ typ, bind, word, wide string }{
		{"u32", "bind w0 = a", "w0", "x0"},
		{"i32", "bind w0 = a", "w0", "x0"},
		{"Bool", "bind w0 = a", "w0", "x0"},
		{"u8", "bind w0 = a", "w0", "x0"},
		{"[]u32", "bind x0, w1 = a", "w1", "x1"},
	} {
		t.Run(tc.typ, func(t *testing.T) {
			decl := "word: (a: " + tc.typ + ") -> u32"
			body := fmt.Sprintf("  tbz %s, #32, good\n  mov w0, #1\n  ret\ngood:\n  mov w0, #42\n  ret", tc.wide)
			if got := verifyCase(t, decl, "u32(42)", "  "+tc.bind+"\n"+body); got.Kind != VerdictMismatch {
				t.Fatalf("expected a witness with a nonzero upper half, got %s", got.Message)
			}
			clean := fmt.Sprintf("  %s\n  mov %s, %s\n", tc.bind, tc.word, tc.word)
			if got := verifyCase(t, decl, "u32(42)", clean+body); got.Kind != VerdictProven {
				t.Fatalf("a real word write must clear the upper half: %s", got.Message)
			}
		})
	}
}

func TestLoopMayObserveIncomingUpperWordAfterZeroIterations(t *testing.T) {
	const source = "{ i: u32 = n\n while i != u32(0) { i = i - u32(1) }\n u64(0) }"
	const code = "  bind x0 = a\n  bind w1 = n\nloop:\n  cbz w1, done\n  sub w1, w1, #1\n  b loop\ndone:\n  mov x0, x1\n  ret"
	v := verifyCase(t, "count: (a: u64, n: u32) -> u64", source, code)
	if v.Kind == VerdictProven {
		t.Fatalf("a zero-trip loop may return the incoming padding: %s", v.Message)
	}
}
