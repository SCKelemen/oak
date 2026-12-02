package asm

import (
	"strings"
	"testing"
)

// The verifier counts an array in 32 bits and does not read a longer one
// (maxVerifiedArrayLength; docs/spec/94-assembler.md, "Arrays the verifier
// does not count"). A body over a global of 2^32 or more elements, handed
// to the verifier as the lane would hand it, is trusted with the reason:
// it was proven through the count read modulo 2^32 (2^32 + 1 as one
// element, so index 0 in bounds) or refused as a disagreement (index 1).
// The longest counted array is still read. The lane itself leaves such
// bodies to the C backend; this holds the verifier without it.
func TestVerifyDoesNotCountLongArrays(t *testing.T) {
	const decl = "poke: () -> u32"
	body := func(index string) string { return "{\n  big[" + index + "] = u8(42)\n  u32(big[" + index + "])\n}" }
	machine := func(offset string) string {
		return "  clobber x9, x10\n  adrp x9, big\n  add x9, x9, :lo12:big\n  mov w10, #42\n  strb w10, [x9" + offset + "]\n  mov w0, #42\n  ret"
	}
	for _, c := range []struct {
		name         string
		count        int64
		typ          string
		index, where string
		counted      bool
	}{
		{"the longest counted", 4294967295, "[4294967295]u8", "1", ", #1", true},
		{"one more, index zero", 4294967296, "[4294967296]u8", "0", "", false},
		{"two more, index zero", 4294967297, "[4294967297]u8", "0", "", false},
		{"two more, index one", 4294967297, "[4294967297]u8", "1", ", #1", false},
	} {
		globals := map[string]Global{"big": {Type: c.typ, Aggregate: true, Size: c.count}}
		v := verifyGlobalsCase(t, decl, body(c.index), machine(c.where), globals)
		if c.counted {
			if v.Kind != VerdictProven {
				t.Errorf("%s: want proven, got %s: %s", c.name, v.Kind, v.Message)
			}
			continue
		}
		if v.Kind != VerdictTrusted {
			t.Errorf("%s: want trusted, got %s: %s", c.name, v.Kind, v.Message)
		}
		if !strings.Contains(v.Message, "the verifier counts an array in 32 bits") {
			t.Errorf("%s: the verdict does not say why: %s", c.name, v.Message)
		}
	}
}
