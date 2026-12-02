package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/diagnostic"
)

// The verifier counts an array in 32 bits, so it does not read an array of
// more elements (asm.maxVerifiedArrayLength; docs/spec/94-assembler.md,
// "Arrays the verifier does not count"). It read `[4294967297]u8` as one
// element: a store at index 0 was proven through that reading, and a store
// at index 1, which the lowering folds against the whole length, was
// refused as a disagreement ("Oak traps where the machine yields a
// value") and failed the build. Neither body is verified now, and neither
// fails the build. The programs are judged, not run: an image with such an
// array is not loaded on darwin/arm64.
func TestE2ENativeLongArrayIsNotVerified(t *testing.T) {
	for _, c := range []struct {
		name, source string
		long         bool
	}{
		{"index zero", "big: [4294967297]u8\n\nmain: (): i32 {\n  big[0] = u8(42)\n  i32(big[0])\n}\n", true},
		{"index one", "big: [4294967297]u8\n\nmain: (): i32 {\n  big[1] = u8(42)\n  i32(big[1])\n}\n", true},
		{"a power of two", "big: [4294967296]u8\n\nmain: (): i32 {\n  big[0] = u8(42)\n  i32(big[0])\n}\n", true},
		// The longest array the verifier counts is still read.
		{"the longest counted", "big: [4294967295]u8\n\nmain: (): i32 {\n  big[1] = u8(42)\n  i32(big[1])\n}\n", false},
	} {
		t.Run(c.name, func(t *testing.T) {
			var msgs []string
			comp := New().WithSource("long.oak", c.source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			model, err := comp.SemanticModel().Get()
			joined := strings.Join(msgs, "\n")
			if err != nil {
				t.Fatalf("the build must not fail: %v\n%s", err, joined)
			}
			verdict, lowered := model.NativeVerdicts["main"]
			if !lowered {
				// Left to the C backend: nothing was judged.
				return
			}
			if c.long {
				if verdict.Kind == asm.VerdictProven {
					t.Errorf("a body over an array the verifier does not count is proven: %s", verdict.Message)
				}
				if !strings.Contains(verdict.Message, "the verifier counts an array in 32 bits") {
					t.Errorf("the verdict does not name the array: %s", verdict.Message)
				}
			} else if verdict.Kind != asm.VerdictProven {
				t.Errorf("want proven, got %s: %s", verdict.Kind, verdict.Message)
			}
		})
	}
}
