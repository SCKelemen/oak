package asm

import (
	"strings"
	"testing"
)

func TestVerifyWideIndexDomain(t *testing.T) {
	for _, tc := range []struct {
		name, declaration, source, binds, access string
	}{
		{"read", "peek: (v: []u32, i: u64) -> u32", "v[i]", "", "ldr w0, [x0, w2, uxtw #2]"},
		{"write", "set: (v: [*]u32, i: u64, x: u32) -> ()", "{\n v[i] = x\n}", "  bind w3 = x\n", "str w3, [x0, w2, uxtw #2]"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			prefix := "  bind x0, w1 = v\n  bind x2 = i\n" + tc.binds + "  clobber x9\n  lsr x9, x2, #32\n  cbnz x9, trap\n"
			body := "  cmp w2, w1\n  b.hs trap\n  " + tc.access + "\n  ret\ntrap:\n  brk #1"
			if v := verifyCase(t, tc.declaration, tc.source, prefix+body); v.Kind != VerdictProven {
				t.Fatalf("full-width guard: %s %s", v.Kind, v.Message)
			}
			if v := verifyCase(t, tc.declaration, tc.source, prefix+"  cmp w2, #1234\n  b.eq trap\n"+body); v.Kind == VerdictProven {
				t.Fatal("extra trap on in-range 1234 proved")
			}
			narrowed := strings.Replace(tc.source, "v[i]", "v[u32_trunc_u64(i)]", 1)
			if v := verifyCase(t, tc.declaration, narrowed, prefix+body); v.Kind == VerdictProven {
				t.Fatal("high-word trap proved for an explicitly narrowed index")
			}
		})
	}
}
