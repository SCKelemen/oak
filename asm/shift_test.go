package asm

import (
	"strings"
	"testing"
)

// Variable shift counts (docs/spec/94-assembler.md §8, variable shift
// counts): Oak traps at the width and so does the native code — `cmp wN,
// #width; b.hs trap` before the register shift — so the equivalence is
// over the counts below the width, where the guarded machine shift is
// Oak's. A narrow operand shifts in a w register and is masked back; on
// the dropped counts the lowered term is the machine's value, so no
// mismatch is invented there (Oak.Shifts). The other direction of the
// shift is refuted.
func TestVerifyVariableShift(t *testing.T) {
	word := "  bind w0 = x\n  bind w1 = n\n  clobber x9, x10, x1\n  frame 80\n  sub sp, sp, #80\nhead_1:\n  mov w9, w0\n  mov w10, w1\n  cmp w10, #32\n  b.hs trap_3\n  lsl w9, w9, w10\n  mov w0, w9\nret_2:\n  add sp, sp, #80\n  ret\ntrap_3:\n  brk #1"
	if v := verifyCase(t, "shl32: (x: u32, n: u32) -> u32", "x << n", word); v.Kind != VerdictProven {
		t.Fatalf("shl32 must be proven, got %s: %s", v.Kind, v.Message)
	}
	if v := verifyCase(t, "shl32: (x: u32, n: u32) -> u32", "x >> n", word); v.Kind != VerdictMismatch {
		t.Fatalf("a right shift against lsl must be a mismatch, got %s: %s", v.Kind, v.Message)
	}
	byte := "  bind w0 = x\n  bind w1 = n\n  clobber x9, x10, x1\n  frame 80\n  sub sp, sp, #80\nhead_1:\n  mov w9, w0\n  mov w10, w1\n  cmp w10, #8\n  b.hs trap_3\n  lsl w9, w9, w10\n  and w9, w9, #255\n  mov w0, w9\nret_2:\n  add sp, sp, #80\n  ret\ntrap_3:\n  brk #1"
	// AAPCS64 leaves the bits above the u8 parameter unspecified. A
	// full-register guard can trap even for n=0 if those bits are nonzero:
	// the refuted trap obligation names such bits, and the trap witness
	// runs the machine on them (docs/spec/94-assembler.md §9, "The upper
	// bits of a narrow argument on a trap witness").
	if v := verifyCase(t, "shl8: (x: u8, n: u8) -> u8", "x << n", byte); v.Kind != VerdictMismatch ||
		!strings.Contains(v.Message, "n#hi=1") || !strings.Contains(v.Message, "the machine traps where Oak yields a value") {
		t.Fatalf("a guard on unspecified upper bits must be a mismatch at bits that are not zero: %s: %s", v.Kind, v.Message)
	}
	byte = strings.Replace(byte, "mov w10, w1", "and w10, w1, #255", 1)
	if v := verifyCase(t, "shl8: (x: u8, n: u8) -> u8", "x << n", byte); v.Kind != VerdictProven {
		t.Fatalf("shl8 must be proven, got %s: %s", v.Kind, v.Message)
	}
	// A signed operand keeps the refusal: the backends leave it to C.
	if v := verifyCase(t, "shl8: (x: i8, n: i8) -> i8", "x << n", byte); v.Kind != VerdictTrusted {
		t.Fatalf("a signed variable shift must stay trusted, got %s: %s", v.Kind, v.Message)
	}
	// A guard at the register's width rather than the operand's leaves
	// counts in [8, 32) where Oak traps and the machine delivers: no claim.
	wide := strings.Replace(byte, "cmp w10, #8", "cmp w10, #32", 1)
	if v := verifyCase(t, "shl8: (x: u8, n: u8) -> u8", "x << n", wide); v.Kind != VerdictTrusted || !strings.Contains(v.Message, "not guarded at the width") {
		t.Fatalf("a shift guarded above the operand's width must stay trusted, got %s: %s", v.Kind, v.Message)
	}
	// A guard on another register is no guard on the count: the body is
	// not lowered, and it traps wherever x is 32 or more. The trap
	// witness runs an edge of x (all ones) with a count below the width,
	// where the Oak body yields: a mismatch, where the grid's first
	// inputs held no such x and the verdict stayed trusted
	// (trapWitnessInputs).
	if v := verifyCase(t, "shl32: (x: u32, n: u32) -> u32", "x << n", strings.Replace(word, "cmp w10, #32", "cmp w9, #32", 1)); v.Kind != VerdictMismatch || !strings.Contains(v.Message, "the machine traps where Oak yields") {
		t.Fatalf("a shift guarded on its operand must be a mismatch where the operand is large, got %s: %s", v.Kind, v.Message)
	}
}

// A 64-bit operand: the count guard compares the x register (`cmp x, #64`),
// which bounds the count as a w compare bounds an index.
func TestVerifyVariableShift64(t *testing.T) {
	wide := "  bind x0 = x\n  bind x1 = n\n  clobber x9, x10, x1\n  frame 80\n  sub sp, sp, #80\nhead_1:\n  mov x9, x0\n  mov x10, x1\n  cmp x10, #64\n  b.hs trap_3\n  lsr x9, x9, x10\n  mov x0, x9\nret_2:\n  add sp, sp, #80\n  ret\ntrap_3:\n  brk #1"
	if v := verifyCase(t, "shr64: (x: u64, n: u64) -> u64", "x >> n", wide); v.Kind != VerdictProven {
		t.Fatalf("shr64 must be proven, got %s: %s", v.Kind, v.Message)
	}
	if v := verifyCase(t, "shr64: (x: u64, n: u64) -> u64", "x >> n", strings.Replace(wide, "cmp x10, #64", "cmp x10, #128", 1)); v.Kind != VerdictTrusted {
		t.Fatalf("a 64-bit shift guarded above the width must stay trusted, got %s: %s", v.Kind, v.Message)
	}
}

// The RV64 lane: sllw for a 32-bit operand, sll at XLEN with the mask
// back for a byte, both under `bgeu n, width, trap`.
func TestRV64VerifyVariableShift(t *testing.T) {
	word := "  bind a0 = x\n  bind a1 = n\n  clobber t0, t1, t2\n  frame 96\n  addi sp, sp, -96\n  sd s1, 0(sp)\n  sd s2, 8(sp)\n  mv s1, a0\n  mv s2, a1\nhead_1:\n  mv t0, s1\n  mv t1, s2\n  li t2, 32\n  bgeu t1, t2, trap_3\n  sllw t0, t0, t1\n  mv a0, t0\nret_2:\n  ld s1, 0(sp)\n  ld s2, 8(sp)\n  addi sp, sp, 96\n  ret\ntrap_3:\n  ebreak"
	if v := rv64Verify(t, "shl32: (x: u32, n: u32) -> u32", "x << n", word); v.Kind != VerdictProven {
		t.Fatalf("shl32 must be proven, got %s: %s", v.Kind, v.Message)
	}
	if v := rv64Verify(t, "shl32: (x: u32, n: u32) -> u32", "x >> n", word); v.Kind != VerdictMismatch {
		t.Fatalf("a right shift against sllw must be a mismatch, got %s: %s", v.Kind, v.Message)
	}
	byte := "  bind a0 = x\n  bind a1 = n\n  clobber t0, t1, t2\n  frame 96\n  addi sp, sp, -96\n  sd s1, 0(sp)\n  sd s2, 8(sp)\n  mv s1, a0\n  mv s2, a1\nhead_1:\n  mv t0, s1\n  mv t1, s2\n  li t2, 8\n  bgeu t1, t2, trap_3\n  sll t0, t0, t1\n  andi t0, t0, 255\n  mv a0, t0\nret_2:\n  ld s1, 0(sp)\n  ld s2, 8(sp)\n  addi sp, sp, 96\n  ret\ntrap_3:\n  ebreak"
	if v := rv64Verify(t, "shl8: (x: u8, n: u8) -> u8", "x << n", byte); v.Kind != VerdictProven {
		t.Fatalf("shl8 must be proven, got %s: %s", v.Kind, v.Message)
	}
	if v := rv64Verify(t, "shl8: (x: u8, n: u8) -> u8", "x << n", strings.Replace(byte, "li t2, 8", "li t2, 64", 1)); v.Kind != VerdictTrusted {
		t.Fatalf("a shift guarded at XLEN rather than the byte must stay trusted, got %s: %s", v.Kind, v.Message)
	}
}
