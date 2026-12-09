package asm

import (
	"testing"
)

// verifyVectorResult must verify side effects (span writes and global cells)
// as well as the 128-bit vector return value.
func TestVerifyVectorResultChecksEffects(t *testing.T) {
	decl := "store_and_return: (b: [*]u8, v: simd.U8x16) -> simd.U8x16"
	oak := "{\n  simd.store_u8x16(b, u32(0), v)\n  v\n}"
	guard := `  bind x0, w1 = b
  bind v0 = v
  clobber v1
  cmp w1, #16
  b.lo trap
`
	// Matching span store and matching vector return value -> Proven.
	matching := verifyCase(t, decl, oak, guard+"  str q0, [x0]\n  ret\ntrap:\n  brk #1")
	if matching.Kind != VerdictProven {
		t.Fatalf("matching vector store and return must be proven, got %s: %s", matching.Kind, matching.Message)
	}

	// Same vector return value, but writes a different value to the span -> Mismatch.
	wrongStore := verifyCase(t, decl, oak, guard+"  movi v1.16b, #1\n  str q1, [x0]\n  ret\ntrap:\n  brk #1")
	if wrongStore.Kind != VerdictMismatch {
		t.Fatalf("vector result with wrong span store must be a mismatch, got %s: %s", wrongStore.Kind, wrongStore.Message)
	}

	// Same vector return value, but omits the span store altogether -> must not be Proven.
	missingStore := verifyCase(t, decl, oak, guard+"  ret\ntrap:\n  brk #1")
	if missingStore.Kind == VerdictProven {
		t.Fatalf("vector result omitting span store must not be proven, got %s: %s", missingStore.Kind, missingStore.Message)
	}
}
