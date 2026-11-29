package asm

import (
	"fmt"
	"strings"
	"testing"
)

func TestVerifySubviewUsesRelativeIndex(t *testing.T) {
	for _, tc := range []struct {
		name, decls, arm string
		want             int
	}{
		{"read", "v: []u32 = view(&a)\n w: []u32", "w[u32(1)]", 3},
		{"write", "v: [*]u32 = span(&a)\n w: [*]u32", "{ w[u32(1)] = 9; w[u32(1)] }", 9},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := fmt.Sprintf("{\n a: [3]u32 = [1,2,3]\n %s = subslice(v, u32(1), u32(2))\n b == u32(0) ? %s | u32(7)\n}", tc.decls, tc.arm)
			const sig = "get: (b: u32) -> u32"
			const wrong = "  bind w0 = b\n  cbz w0, trap\n  mov w0, #7\n  ret\ntrap:\n  brk #1"
			v := verifyCase(t, sig, src, wrong)
			if v.Kind != VerdictMismatch || !strings.Contains(v.Message, "traps where Oak yields") {
				t.Fatalf("trapping at a valid relative index: %s %s", v.Kind, v.Message)
			}
			correct := fmt.Sprintf("  bind w0 = b\n  cbnz w0, other\n  mov w0, #%d\n  ret\nother:\n  mov w0, #7\n  ret", tc.want)
			if v := verifyCase(t, sig, src, correct); v.Kind != VerdictProven {
				t.Fatalf("matching return: %s %s", v.Kind, v.Message)
			}
		})
	}
}

func TestSubviewBoundBeforeOwnerOffset(t *testing.T) {
	for extent := uint64(0); extent <= 5; extent++ {
		for start := uint64(0); start <= extent; start++ {
			for length := uint64(0); length <= extent-start; length++ {
				view := aggView{offset: constTerm(start, 32), length: constTerm(length, 32)}
				for _, i := range []uint64{0, 1, 2, 3, 4, 5, 6, 1<<32 - 1, 1 << 32, 1<<32 + 1, ^uint64(0)} {
					lo := oakLowering{concrete: map[string]uint64{}}
					at := lo.checkedOwnerIndex(constTerm(i, 64), int64(extent), &view)
					if lo.witnessTrapped != (i >= length) || !lo.witnessTrapped && at.value != start+i {
						t.Fatalf("owner %d, subview [%d, %d), index %d: trap %t, offset %d", extent, start, start+length, i, lo.witnessTrapped, at.value)
					}
				}
			}
		}
	}
}

// Adding the owner offset must also agree at the largest representable extent.
func TestSubviewLastOwnerElement(t *testing.T) {
	const extent = 1<<32 - 1
	view := aggView{offset: constTerm(extent-3, 32), length: constTerm(3, 32)}
	for _, i := range []uint64{0, 2, 3, 1<<32 + 2} {
		lo := oakLowering{concrete: map[string]uint64{}}
		at := lo.checkedOwnerIndex(constTerm(i, 64), extent, &view)
		if lo.witnessTrapped != (i >= 3) || !lo.witnessTrapped && at.value != extent-3+i {
			t.Fatalf("index %d: trap %t, offset %d", i, lo.witnessTrapped, at.value)
		}
	}
}
