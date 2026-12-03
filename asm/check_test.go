package asm

import (
	"strconv"
	"strings"
	"testing"
)

// The seam checker's rejection matrix (docs/spec/94-assembler.md §3): each
// case is a body the assembler must refuse, with the reason it names.
func TestCheckerRejections(t *testing.T) {
	cases := []struct {
		name string
		decl string
		body string
		want string
	}{
		{"unbound parameter", "f: (x: u32) -> u32", "  mov w0, #1\n  ret", "never bound"},
		{"binding at wrong register", "f: (x, y: u32) -> u32", "  bind w0 = x\n  bind w2 = y\n  ret", "arrives in w1"},
		{"binding at wrong width", "f: (x: u64) -> u64", "  bind w0 = x\n  ret", "arrives in x0"},
		{"undeclared clobber", "f: (x: u32) -> u32", "  bind w0 = x\n  mov w9, #1\n  ret", "undeclared register w9"},
		{"width mismatch", "f: (x: u32) -> u32", "  bind w0 = x\n  clobber x9\n  add x9, w0, w0\n  ret", "width discipline"},
		{"uninitialized read", "f: (x: u32) -> u32", "  bind w0 = x\n  clobber w9\n  add w0, w0, w9\n  ret", "uninitialized register"},
		{"flags without producer", "f: (x: u32) -> u32", "  bind w0 = x\n  b.eq done\ndone:\n  ret", "consumes flags"},
		{"flags invalidated by a flagless predecessor", "f: (x: u32) -> u32", "  bind w0 = x\n  cbz w0, again\n  cmp w0, #0\nagain:\n  b.eq again\n  ret", "consumes flags"},
		{"csel without producer", "f: (x, y: u32) -> u32", "  bind w0 = x\n  bind w1 = y\n  csel w0, w0, w1, lo\n  ret", "consumes flags"},
		{"csel width mismatch", "f: (x, y: u32) -> u32", "  bind w0 = x\n  bind w1 = y\n  cmp w0, w1\n  csel w0, x1, w0, lo\n  ret", "width discipline"},
		{"memory without frame", "f: (x: u64) -> u64", "  bind x0 = x\n  str x0, [sp, #-16]!\n  ldr x0, [sp], #16\n  ret", "without a declared frame"},
		{"memory outside frame", "f: (x: u64) -> u64", "  bind x0 = x\n  frame 16\n  str x0, [sp, #-32]!\n  ldr x0, [sp], #32\n  ret", "leaves the declared"},
		{"ret with live frame", "f: (x: u64) -> u64", "  bind x0 = x\n  frame 16\n  str x0, [sp, #-16]!\n  ret", "frame must be fully released"},
		{"system without capability", "f: () -> u64", "  mrs x0, cntvct_el0\n  ret", "`system` capability"},
		{"eret without capability", "f: () -> never", "  eret", "`system` capability"},
		{"ret from never", "f: () -> never", "  ret", "declared never to return"},
		{"fall off the end", "f: (x: u32) -> u32", "  bind w0 = x\n  add w0, w0, w0", "falls off the end"},
		{"unreachable after b", "f: (x: u32) -> u32", "  bind w0 = x\n  b out\n  add w0, w0, w0\nout:\n  ret", "unreachable instruction"},
		{"callee-saved write without save", "f: (x: u32) -> u32", "  bind w0 = x\n  clobber x19\n  mov x19, #1\n  ret", "before saving it to the frame"},
		{"callee-saved not restored", "f: (x: u64) -> u64", "  bind x0 = x\n  clobber x19\n  frame 16\n  str x19, [sp, #-16]!\n  mov x19, #1\n  add sp, sp, #16\n  ret", "without restoring callee-saved x19"},
		{"tail branch without restoring x19", "f: (x: u64) -> u64", "  bind x0 = x\n  clobber x19\n  frame 16\n  str x19, [sp, #-16]!\n  mov x19, #1\n  add sp, sp, #16\n  b helper", "b without restoring callee-saved x19"},
		{"restore from wrong slot", "f: (x: u64) -> u64", "  bind x0 = x\n  clobber x19, x20\n  frame 32\n  stp x19, x20, [sp, #-32]!\n  mov x19, #1\n  ldr x19, [sp, #8]\n  add sp, sp, #32\n  ret", "without restoring callee-saved x19"},
		{"write after restore", "f: (x: u64) -> u64", "  bind x0 = x\n  clobber x19\n  frame 16\n  str x19, [sp, #-16]!\n  mov x19, #1\n  ldr x19, [sp], #16\n  mov x19, #2\n  ret", "without restoring callee-saved x19"},
		{"bl without lr saved", "f: (x: u32) -> u32", "  bind w0 = x\n  clobber x30\n  frame 16\n  sub sp, sp, #16\n  bl helper\n  add sp, sp, #16\n  ret", "before saving the link register"},
		{"callee-saved d8 write without save", "f: (x: f32) -> f32", "  bind s0 = x\n  clobber v8\n  fmov s8, s0\n  fmov s0, s8\n  ret", "write to callee-saved s8 before saving it"},
		{"callee-saved d8 not restored", "f: (x: f32) -> f32", "  bind s0 = x\n  clobber v8\n  frame 16\n  str d8, [sp, #-16]!\n  fmov s8, s0\n  fmov s0, s8\n  add sp, sp, #16\n  ret", "without restoring callee-saved d8"},
		{"align extent overflow", "f: () -> never", "  system\n  align 8\n  eret\n  nop\n  nop\n  eret", "exceeding its 8-byte stride"},
		{"branch outside", "f: (x: u32) -> u32", "  bind w0 = x\n  b elsewhere", "neither a label"},
		{"bl without lr clobber", "f: (x: u32) -> u32", "  bind w0 = x\n  bl helper\n  ret", "clobber x30"},
		{"label named as a function", "f: (x: u32) -> u32", "  bind w0 = x\n  cbz w0, helper\n  add w0, w0, w0\nhelper:\n  ret", "label helper has the name of an Oak-visible function"},
		{"bl to a label with the function's name", "f: (x: u32) -> u32", "  bind w0 = x\n  clobber x30\n  frame 16\n  str x30, [sp, #-16]!\n  bl f\n  ldr x30, [sp], #16\nf:\n  ret", "bl target f is a label of this body"},
		{"result never produced", "f: (x: u32) -> u64", "  bind w0 = x\n  clobber x9\n  mov x9, #1\n  ret", ""}, // x0 bound as w0 counts as produced; documented v1 latitude
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			unit, errs := ParseUnit(tc.name+".oakasm", tc.decl+" = {\n"+tc.body+"\n}\n")
			if len(errs) != 0 {
				t.Fatalf("parse errors: %v", errs)
			}
			decl, err := parseSignature(tc.decl)
			if err != nil {
				t.Fatal(err)
			}
			findings := Check(unit.Functions[0], decl, map[string]bool{"helper": true, "f": true})
			joined := strings.Join(findings, "\n")
			if tc.want == "" {
				return
			}
			if !strings.Contains(joined, tc.want) {
				t.Fatalf("expected a finding mentioning %q, got:\n%s", tc.want, joined)
			}
		})
	}
}

// Sound bodies pass the checker with no findings.
func TestCheckerAccepts(t *testing.T) {
	cases := []struct {
		name string
		decl string
		body string
	}{
		{"add", "add_asm: (left, right: u32) -> u32", "  bind w0 = left\n  bind w1 = right\n  add w0, w0, w1\n  ret"},
		{"frame pair", "swap: (a, b: u64) -> u64", "  bind x0 = a\n  bind x1 = b\n  frame 16\n  stp x0, x1, [sp, #-16]!\n  ldp x1, x0, [sp], #16\n  ret"},
		{"loop", "cd: (n: u32) -> u32", "  bind w0 = n\n  clobber w9\n  mov w9, #0\nloop:\n  cmp w0, #0\n  b.eq done\n  sub w0, w0, #1\n  add w9, w9, #1\n  b loop\ndone:\n  mov w0, w9\n  ret"},
		{"vector entry", "v: () -> never", "  system\n  align 128\n  eret"},
		{"system read", "cnt: () -> u64", "  system\n  mrs x0, cntvct_el0\n  ret"},
		{"barrier", "fence: () -> ()", "  dmb sy\n  isb\n  ret"},
		{"callee-saved save and restore", "scratch: (a: u64) -> u64", "  bind x0 = a\n  clobber x19, x20\n  frame 16\n  stp x19, x20, [sp, #-16]!\n  mov x19, #40\n  mov x20, #2\n  add x0, x19, x20\n  ldp x19, x20, [sp], #16\n  ret"},
		{"call with lr saved", "caller: (a: u64) -> u64", "  bind x0 = a\n  clobber x29, x30\n  frame 16\n  stp x29, x30, [sp, #-16]!\n  bl helper\n  ldp x29, x30, [sp], #16\n  ret"},
		// Flags cross a label every predecessor reaches with them: the
		// fall-through from the compare and the back edge that reads it.
		{"flags across a label", "f: (x: u32) -> u32", "  bind w0 = x\n  cmp w0, #0\nagain:\n  b.eq again\n  ret"},
		// A conditional chain's else arm reads its guard's compare.
		{"compare reused at the else label", "f: (x, y: u32) -> u32", "  bind w0 = x\n  bind w1 = y\n  cmp w0, w1\n  b.ne other\n  mov w0, #1\n  ret\nother:\n  b.hs above\n  mov w0, #2\n  ret\nabove:\n  mov w0, #3\n  ret"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			unit, errs := ParseUnit(tc.name+".oakasm", tc.decl+" = {\n"+tc.body+"\n}\n")
			if len(errs) != 0 {
				t.Fatalf("parse errors: %v", errs)
			}
			decl, err := parseSignature(tc.decl)
			if err != nil {
				t.Fatal(err)
			}
			if findings := Check(unit.Functions[0], decl, map[string]bool{"helper": true}); len(findings) != 0 {
				t.Fatalf("unexpected findings: %v", findings)
			}
		})
	}
}

// Owned arrays in the frame: `add xN, sp, #imm` records a frame address,
// and memory through it is checked against the declared frame — a plain
// offset must lie inside it, an indexed access needs a dominating constant
// index guard whose bound keeps every element inside it (the native
// backend's lowering of `buf[i]`).
func TestCheckerFrameArrays(t *testing.T) {
	decl := "pick: (i: u32) -> u32"
	accept := "  bind w0 = i\n  clobber x9, x10\n  frame 16\n  sub sp, sp, #16\n  mov x9, #0\n  stp x9, x9, [sp]\n  add x9, sp, #0\n  cmp w0, #4\n  b.hs trap\n  ldr w0, [x9, w0, uxtw #2]\n  add sp, sp, #16\n  ret\ntrap:\n  brk #1"
	unit, errs := ParseUnit("frame_array.oakasm", decl+" = {\n"+accept+"\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	sig, _ := parseSignature(decl)
	if findings := Check(unit.Functions[0], sig, nil); len(findings) != 0 {
		t.Fatalf("a guarded frame-array access must pass: %v", findings)
	}
	prologue := "  bind w0 = i\n  clobber x9, x10\n  frame 16\n  sub sp, sp, #16\n  mov x9, #0\n  stp x9, x9, [sp]\n"
	cases := []struct{ name, body, want string }{
		{"unguarded index", prologue + "  add x9, sp, #0\n  ldr w0, [x9, w0, uxtw #2]\n  add sp, sp, #16\n  ret", "without a dominating constant index guard"},
		{"guard admits too many", prologue + "  add x9, sp, #0\n  cmp w0, #5\n  b.hs trap\n  ldr w0, [x9, w0, uxtw #2]\n  add sp, sp, #16\n  ret\ntrap:\n  brk #1", "past the declared 16-byte frame"},
		{"base past the frame", prologue + "  add x9, sp, #8\n  cmp w0, #4\n  b.hs trap\n  ldr w0, [x9, w0, uxtw #2]\n  add sp, sp, #16\n  ret\ntrap:\n  brk #1", "past the declared 16-byte frame"},
		{"offset outside the frame", prologue + "  add x9, sp, #8\n  ldr w0, [x9, #12]\n  add sp, sp, #16\n  ret", "outside the declared 16-byte frame"},
		{"scale not the element", prologue + "  add x9, sp, #0\n  cmp w0, #4\n  b.hs trap\n  ldr w0, [x9, w0, uxtw #1]\n  add sp, sp, #16\n  ret\ntrap:\n  brk #1", "whole elements"},
		// A register holding a known constant (`mov w10, #4`) guards as the
		// immediate would: the checker knows the value (constFacts) until
		// the register is written.
		{"guard against a register holding a constant", prologue + "  add x9, sp, #0\n  mov w10, #4\n  cmp w0, w10\n  b.hs trap\n  ldr w0, [x9, w0, uxtw #2]\n  add sp, sp, #16\n  ret\ntrap:\n  brk #1", ""},
		// Two predecessors with different frame addresses in x9: the meet
		// holds neither, and block versioning checks the access once per
		// arriving address (docs/spec/94-assembler.md, "Block versioning by
		// fact context"). Inside the frame under both, it is admitted;
		// outside under one of them, refused.
		{"an address that differs per path is admitted per context", prologue + "  cbz w0, other\n  add x9, sp, #0\n  b join\nother:\n  add x9, sp, #8\njoin:\n  ldr w0, [x9, #4]\n  add sp, sp, #16\n  ret", ""},
		// The surviving finding keeps the meet's wording; what the version
		// pass decides is whether the place is refused at all, and the
		// place is what the per-line fallback reads.
		{"an address outside the frame on one path is refused", prologue + "  cbz w0, other\n  add x9, sp, #0\n  b join\nother:\n  add x9, sp, #12\njoin:\n  ldr w0, [x9, #8]\n  add sp, sp, #16\n  ret", "x9 is neither"},
		// One predecessor: the address and the index guard flow through the label.
		{"facts flow through a single-predecessor label", prologue + "  add x9, sp, #0\n  cmp w0, #4\n  b.hs trap\nagain:\n  ldr w0, [x9, w0, uxtw #2]\n  add sp, sp, #16\n  ret\ntrap:\n  brk #1", ""},
		{"fact lost at a call", "  bind w0 = i\n  clobber x9, x29, x30\n  frame 32\n  sub sp, sp, #32\n  stp x29, x30, [sp]\n  add x9, sp, #16\n  bl helper\n  ldr w0, [x9, #0]\n  ldp x29, x30, [sp]\n  add sp, sp, #32\n  ret", "memory operands go through the declared sp frame or a bound span base"},
		// In a callee-saved register the address survives the call: the
		// callee preserves x19–x28 (a span over a frame array is parked
		// there and walked after a call).
		{"fact kept across a call in a callee-saved register", "  bind w0 = i\n  clobber x19, x29, x30\n  frame 32\n  sub sp, sp, #32\n  stp x29, x30, [sp]\n  str x19, [sp, #16]\n  add x19, sp, #24\n  bl helper\n  ldr w0, [x19, #0]\n  ldr x19, [sp, #16]\n  ldp x29, x30, [sp]\n  add sp, sp, #32\n  ret", ""},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			unit, errs := ParseUnit(tc.name+".oakasm", decl+" = {\n"+tc.body+"\n}\n")
			if len(errs) != 0 {
				t.Fatalf("parse errors: %v", errs)
			}
			joined := strings.Join(Check(unit.Functions[0], sig, map[string]bool{"helper": true}), "\n")
			if tc.want == "" {
				if joined != "" {
					t.Fatalf("expected no findings, got:\n%s", joined)
				}
				return
			}
			if !strings.Contains(joined, tc.want) {
				t.Fatalf("expected a finding mentioning %q, got:\n%s", tc.want, joined)
			}
		})
	}
}

// Spans of records: the element idiom over a span base — the index guarded
// against the span's length register — yields a one-element region,
// writable only through a `[*]T` span.
func TestCheckerRecordSpans(t *testing.T) {
	composites := map[string]Composite{"Node": {Size: 8}, "Cell": {Size: 12}}
	check := func(t *testing.T, decl, body string) string {
		unit, errs := ParseUnit("rspan.oakasm", decl+" = {\n"+body+"\n}\n")
		if len(errs) != 0 {
			t.Fatalf("parse errors: %v", errs)
		}
		sig, err := parseSignature(decl)
		if err != nil {
			t.Fatal(err)
		}
		unit.Functions[0].Composites = composites
		return strings.Join(Check(unit.Functions[0], sig, nil), "\n")
	}
	accepts := []struct{ name, decl, body string }{
		{"field read through a view of records", "second: (pool: []Node, i: u32) -> u32", "  bind x0, w1 = pool\n  bind w2 = i\n  clobber x9\n  cmp w2, w1\n  b.hs trap\n  add x9, x0, w2, uxtw #3\n  ldr w0, [x9, #4]\n  ret\ntrap:\n  brk #1"},
		{"field store through a span of 12-byte records", "poke: (pool: [*]Cell, i: u32) -> u32", "  bind x0, w1 = pool\n  bind w2 = i\n  clobber x9, x10\n  cmp w2, w1\n  b.hs trap\n  movz w10, #12\n  umaddl x9, w2, w10, x0\n  str w2, [x9, #8]\n  ldr w0, [x9]\n  ret\ntrap:\n  brk #1"},
		{"constant index under a length guard", "first: (pool: []Node) -> u32", "  bind x0, w1 = pool\n  clobber x9, x10\n  cmp w1, #2\n  b.lo trap\n  mov w10, #1\n  cmp w10, #2\n  b.hs trap\n  add x9, x0, w10, uxtw #3\n  ldr w0, [x9]\n  ret\ntrap:\n  brk #1"},
	}
	for _, tc := range accepts {
		t.Run(tc.name, func(t *testing.T) {
			if findings := check(t, tc.decl, tc.body); findings != "" {
				t.Fatalf("expected no findings, got:\n%s", findings)
			}
		})
	}
	rejects := []struct{ name, decl, body, want string }{
		{"store through a view of records", "poke: (pool: []Node, i: u32) -> u32", "  bind x0, w1 = pool\n  bind w2 = i\n  clobber x9\n  cmp w2, w1\n  b.hs trap\n  add x9, x0, w2, uxtw #3\n  str w2, [x9, #4]\n  mov w0, #0\n  ret\ntrap:\n  brk #1", "read-only copy"},
		{"unguarded element", "second: (pool: []Node, i: u32) -> u32", "  bind x0, w1 = pool\n  bind w2 = i\n  clobber x9\n  add x9, x0, w2, uxtw #3\n  ldr w0, [x9, #4]\n  ret", "memory operands go through the declared sp frame or a bound span base"},
		{"wrong stride", "second: (pool: []Node, i: u32) -> u32", "  bind x0, w1 = pool\n  bind w2 = i\n  clobber x9\n  cmp w2, w1\n  b.hs trap\n  add x9, x0, w2, uxtw #4\n  ldr w0, [x9, #4]\n  ret\ntrap:\n  brk #1", "memory operands go through the declared sp frame or a bound span base"},
		{"guard against another register", "second: (pool: []Node, i: u32, n: u32) -> u32", "  bind x0, w1 = pool\n  bind w2 = i\n  bind w3 = n\n  clobber x9\n  cmp w2, w3\n  b.hs trap\n  add x9, x0, w2, uxtw #3\n  ldr w0, [x9, #4]\n  ret\ntrap:\n  brk #1", "memory operands go through the declared sp frame or a bound span base"},
		{"field past the element", "second: (pool: []Node, i: u32) -> u32", "  bind x0, w1 = pool\n  bind w2 = i\n  clobber x9\n  cmp w2, w1\n  b.hs trap\n  add x9, x0, w2, uxtw #3\n  ldr w0, [x9, #8]\n  ret\ntrap:\n  brk #1", "outside its 8 bytes"},
	}
	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			if findings := check(t, tc.decl, tc.body); !strings.Contains(findings, tc.want) {
				t.Fatalf("expected a finding mentioning %q, got:\n%s", tc.want, findings)
			}
		})
	}
}

// Arrays of records: an element address derived under a constant index
// guard is a bounded writable region — `add xE, xB, wI, uxtw #s` for a
// power-of-two stride, `movz wK, #c; umaddl xE, wI, wK, xB` otherwise — and
// `add xD, xE, #imm` narrows it to a field's tail.
func TestCheckerElementRegions(t *testing.T) {
	decl := "pick: (i: u32) -> u32"
	prologue := "  bind w0 = i\n  clobber x9, x10, x11\n  frame 64\n  sub sp, sp, #64\n  mov x9, #0\n  stp x9, x9, [sp]\n  stp x9, x9, [sp, #16]\n  stp x9, x9, [sp, #32]\n  stp x9, x9, [sp, #48]\n"
	epilogue := "  add sp, sp, #64\n  ret\ntrap:\n  brk #1"
	accepts := []struct{ name, body string }{
		{"power-of-two stride", prologue + "  add x9, sp, #0\n  cmp w0, #4\n  b.hs trap\n  add x10, x9, w0, uxtw #4\n  ldr w0, [x10, #12]\n" + epilogue},
		{"umaddl stride", prologue + "  add x9, sp, #0\n  cmp w0, #5\n  b.hs trap\n  movz w11, #12\n  umaddl x10, w0, w11, x9\n  str w0, [x10, #8]\n  ldr w0, [x10]\n" + epilogue},
		{"field tail and indexed array inside the element", prologue + "  add x9, sp, #0\n  cmp w0, #2\n  b.hs trap\n  movz w11, #32\n  umaddl x10, w0, w11, x9\n  add x11, x10, #8\n  mov w9, #3\n  cmp w9, #6\n  b.hs trap\n  ldr w0, [x11, w9, uxtw #2]\n" + epilogue},
	}
	for _, tc := range accepts {
		t.Run(tc.name, func(t *testing.T) {
			unit, errs := ParseUnit("elem.oakasm", decl+" = {\n"+tc.body+"\n}\n")
			if len(errs) != 0 {
				t.Fatal(errs)
			}
			sig, _ := parseSignature(decl)
			if findings := Check(unit.Functions[0], sig, nil); len(findings) != 0 {
				t.Fatalf("the element idiom must pass: %v", findings)
			}
		})
	}
	rejects := []struct{ name, body, want string }{
		{"access past the element", prologue + "  add x9, sp, #0\n  cmp w0, #4\n  b.hs trap\n  add x10, x9, w0, uxtw #4\n  ldr w0, [x10, #16]\n" + epilogue, "outside its 16 bytes"},
		{"no index guard", prologue + "  add x9, sp, #0\n  add x10, x9, w0, uxtw #4\n  ldr w0, [x10]\n" + epilogue, "memory operands go through the declared sp frame or a bound span base"},
		{"guard too large for the frame", prologue + "  add x9, sp, #0\n  cmp w0, #5\n  b.hs trap\n  add x10, x9, w0, uxtw #4\n  ldr w0, [x10]\n" + epilogue, "memory operands go through the declared sp frame or a bound span base"},
		{"stride without a constant fact", prologue + "  add x9, sp, #0\n  cmp w0, #5\n  b.hs trap\n  umaddl x10, w0, w0, x9\n  ldr w0, [x10]\n" + epilogue, "memory operands go through the declared sp frame or a bound span base"},
		{"field tail past the element", prologue + "  add x9, sp, #0\n  cmp w0, #4\n  b.hs trap\n  add x10, x9, w0, uxtw #4\n  add x11, x10, #12\n  ldr x0, [x11]\n" + epilogue, "outside its 4 bytes"},
		{"inner array guard past the tail", prologue + "  add x9, sp, #0\n  cmp w0, #2\n  b.hs trap\n  movz w11, #32\n  umaddl x10, w0, w11, x9\n  add x11, x10, #8\n  mov w9, #3\n  cmp w9, #7\n  b.hs trap\n  ldr w0, [x11, w9, uxtw #2]\n" + epilogue, "past the 24 bytes"},
	}
	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			unit, errs := ParseUnit("elem.oakasm", decl+" = {\n"+tc.body+"\n}\n")
			if len(errs) != 0 {
				t.Fatal(errs)
			}
			sig, _ := parseSignature(decl)
			joined := strings.Join(Check(unit.Functions[0], sig, nil), "\n")
			if !strings.Contains(joined, tc.want) {
				t.Fatalf("expected a finding mentioning %q, got:\n%s", tc.want, joined)
			}
		})
	}
}

// The derived-span idiom (subslice): `cmp wS, wL; b.hi trap` (start <= len),
// `sub wT, wL, wS`, `cmp wN, wT; b.hi trap` (n <= len - start), then
// `add xD, xB, wS, uxtw #s` derives the span at xD of length wN.
func TestCheckerSubslice(t *testing.T) {
	decl := "second: (v: []u32, s: u32, n: u32) -> u32"
	idiom := "  bind x0, w1 = v\n  bind w2 = s\n  bind w3 = n\n  clobber x9, x10, x11\n  cmp w2, w1\n  b.hi trap\n  sub w9, w1, w2\n  cmp w3, w9\n  b.hi trap\n  add x10, x0, w2, uxtw #2\n  mov w11, w3\n"
	epilogue := "\ntrap:\n  brk #1"
	accepts := []struct{ name, body string }{
		{"indexed through the derived span", idiom + "  mov w9, #1\n  cmp w9, w11\n  b.hs trap\n  ldr w0, [x10, w9, uxtw #2]\n  ret" + epilogue},
		{"guarded against the original count register", idiom + "  mov w9, #1\n  cmp w9, w3\n  b.hs trap\n  ldr w0, [x10, w9, uxtw #2]\n  ret" + epilogue},
		{"length guard on the derived span", idiom + "  cmp w11, #1\n  b.lo trap\n  ldr w0, [x10]\n  ret" + epilogue},
	}
	for _, tc := range accepts {
		t.Run(tc.name, func(t *testing.T) {
			unit, errs := ParseUnit("sub.oakasm", decl+" = {\n"+tc.body+"\n}\n")
			if len(errs) != 0 {
				t.Fatal(errs)
			}
			sig, _ := parseSignature(decl)
			if findings := Check(unit.Functions[0], sig, nil); len(findings) != 0 {
				t.Fatalf("the subslice idiom must pass: %v", findings)
			}
		})
	}
	rejects := []struct{ name, body, want string }{
		{"count check missing", "  bind x0, w1 = v\n  bind w2 = s\n  bind w3 = n\n  clobber x9, x10, x11\n  cmp w2, w1\n  b.hi trap\n  add x10, x0, w2, uxtw #2\n  mov w11, w3\n  mov w9, #0\n  cmp w9, w11\n  b.hs trap\n  ldr w0, [x10, w9, uxtw #2]\n  ret" + epilogue, "memory operands go through the declared sp frame or a bound span base"},
		{"start check missing", "  bind x0, w1 = v\n  bind w2 = s\n  bind w3 = n\n  clobber x9, x10, x11\n  sub w9, w1, w2\n  cmp w3, w9\n  b.hi trap\n  add x10, x0, w2, uxtw #2\n  mov w11, w3\n  mov w9, #0\n  cmp w9, w11\n  b.hs trap\n  ldr w0, [x10, w9, uxtw #2]\n  ret" + epilogue, "memory operands go through the declared sp frame or a bound span base"},
		{"wrong scale", "  bind x0, w1 = v\n  bind w2 = s\n  bind w3 = n\n  clobber x9, x10, x11\n  cmp w2, w1\n  b.hi trap\n  sub w9, w1, w2\n  cmp w3, w9\n  b.hi trap\n  add x10, x0, w2, uxtw #3\n  mov w11, w3\n  mov w9, #0\n  cmp w9, w11\n  b.hs trap\n  ldr w0, [x10, w9, uxtw #2]\n  ret" + epilogue, "memory operands go through the declared sp frame or a bound span base"},
		{"start rewritten before the add", "  bind x0, w1 = v\n  bind w2 = s\n  bind w3 = n\n  clobber x9, x10, x11\n  cmp w2, w1\n  b.hi trap\n  sub w9, w1, w2\n  cmp w3, w9\n  b.hi trap\n  mov w2, #7\n  add x10, x0, w2, uxtw #2\n  mov w11, w3\n  mov w9, #0\n  cmp w9, w11\n  b.hs trap\n  ldr w0, [x10, w9, uxtw #2]\n  ret" + epilogue, "memory operands go through the declared sp frame or a bound span base"},
		{"derived from a view stays read-only", idiom + "  mov w9, #0\n  cmp w9, w11\n  b.hs trap\n  str w9, [x10, w9, uxtw #2]\n  mov w0, #0\n  ret" + epilogue, "read-only view"},
		{"guard against an unrelated register", idiom + "  mov w9, #0\n  cmp w9, w1\n  b.hs trap\n  ldr w0, [x10, w9, uxtw #2]\n  ret" + epilogue, "not this span's length register"},
	}
	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			unit, errs := ParseUnit("sub.oakasm", decl+" = {\n"+tc.body+"\n}\n")
			if len(errs) != 0 {
				t.Fatal(errs)
			}
			sig, _ := parseSignature(decl)
			joined := strings.Join(Check(unit.Functions[0], sig, nil), "\n")
			if !strings.Contains(joined, tc.want) {
				t.Fatalf("expected a finding mentioning %q, got:\n%s", tc.want, joined)
			}
		})
	}
}

// A vector access over lanes wider than a byte (docs/spec/94-assembler.md
// §9.x, nativegen/simd.go): the element address `add xE, xB, wI, uxtw #s`
// under the slack guard `wI + K <= len` (with `len >= K`) is a region of
// K elements, so a sixteen-byte `ldr q` through it lies inside the span
// (Oak.Assembler.index_access_lanes); a guard leaving fewer elements, or a
// plain index guard, leaves a region the access overruns.
func TestCheckerLaneRegion(t *testing.T) {
	decl := "first: (v: []u32, i: u32) -> u32"
	guard := func(k int) string {
		return "  bind x0, w1 = v\n  bind w2 = i\n  clobber x9, x10, v0\n  cmp w1, #" + strconv.Itoa(k) + "\n  b.lo trap\n  sub w9, w1, #" + strconv.Itoa(k) + "\n  cmp w2, w9\n  b.hi trap\n  add x10, x0, w2, uxtw #2\n"
	}
	epilogue := "  ldr q0, [x10]\n  mov w0, v0.s[1]\n  ret\ntrap:\n  brk #1"
	unit, errs := ParseUnit("lanes.oakasm", decl+" = {\n"+guard(4)+epilogue+"\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	sig, _ := parseSignature(decl)
	if findings := Check(unit.Functions[0], sig, nil); len(findings) != 0 {
		t.Fatalf("the four-lane load under the slack guard must pass: %v", findings)
	}
	rejects := []struct{ name, body, want string }{
		{"guard leaves two elements", guard(2) + epilogue, "outside its 8 bytes"},
		{"plain index guard", "  bind x0, w1 = v\n  bind w2 = i\n  clobber x9, x10, v0\n  cmp w2, w1\n  b.hs trap\n  add x10, x0, w2, uxtw #2\n" + epilogue, "outside its 4 bytes"},
		{"store through a view", guard(4) + "  ldr q0, [x10]\n  str q0, [x10]\n  mov w0, v0.s[1]\n  ret\ntrap:\n  brk #1", "read-only"},
	}
	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			unit, errs := ParseUnit("lanes.oakasm", decl+" = {\n"+tc.body+"\n}\n")
			if len(errs) != 0 {
				t.Fatal(errs)
			}
			joined := strings.Join(Check(unit.Functions[0], sig, nil), "\n")
			if !strings.Contains(joined, tc.want) {
				t.Fatalf("expected a finding mentioning %q, got:\n%s", tc.want, joined)
			}
		})
	}
}

// Records at the boundary (AAPCS64 composites): up to 16 bytes as x-register
// chunks, larger by reference to the caller's read-only copy, a large result
// through the writable area in x8.
func TestCheckerComposites(t *testing.T) {
	composites := map[string]Composite{"Pair": {Size: 16}, "Wide": {Size: 24}, "Small": {Size: 8}, "Hfa": {Size: 16, HFA: true}}
	check := func(t *testing.T, decl, body string) string {
		unit, errs := ParseUnit("records.oakasm", decl+" = {\n"+body+"\n}\n")
		if len(errs) != 0 {
			t.Fatalf("parse errors: %v", errs)
		}
		sig, err := parseSignature(decl)
		if err != nil {
			t.Fatal(err)
		}
		unit.Functions[0].Composites = composites
		return strings.Join(Check(unit.Functions[0], sig, map[string]bool{"helper": true}), "\n")
	}
	accepts := []struct{ name, decl, body string }{
		{"two chunks in, two chunks out", "swap: (p: Pair) -> Pair", "  bind x0, x1 = p\n  clobber x9\n  mov x9, x0\n  mov x0, x1\n  mov x1, x9\n  ret"},
		{"one chunk", "first: (s: Small) -> u64", "  bind x0 = s\n  ret"},
		{"by reference, read inside the extent", "sum3: (w: Wide) -> u64", "  bind x0 = w\n  clobber x9, x10\n  ldr x9, [x0]\n  ldr x10, [x0, #16]\n  add x0, x9, x10\n  ret"},
		{"indirect result written through x8", "make: (a: u64) -> Wide", "  bind x0 = a\n  str x0, [x8]\n  str x0, [x8, #8]\n  str x0, [x8, #16]\n  ret"},
		{"reference alias survives a call", "sum_after: (w: Wide) -> u64", "  bind x0 = w\n  clobber x9, x19, x29, x30\n  frame 32\n  sub sp, sp, #32\n  stp x29, x30, [sp]\n  str x19, [sp, #16]\n  mov x19, x0\n  bl helper\n  ldr x0, [x19, #16]\n  ldr x19, [sp, #16]\n  ldp x29, x30, [sp]\n  add sp, sp, #32\n  ret"},
	}
	for _, tc := range accepts {
		t.Run(tc.name, func(t *testing.T) {
			if findings := check(t, tc.decl, tc.body); findings != "" {
				t.Fatalf("expected no findings, got:\n%s", findings)
			}
		})
	}
	rejects := []struct{ name, decl, body, want string }{
		{"two-chunk record bound as one", "swap: (p: Pair) -> Pair", "  bind x0 = p\n  ret", "arrives as two chunks"},
		{"wrong second chunk", "swap: (p: Pair) -> Pair", "  bind x0, x2 = p\n  ret", "arrives as two chunks"},
		{"second result chunk missing", "make: (a: u64) -> Pair", "  bind x0 = a\n  ret", "second chunk in x1"},
		{"read past the extent", "sum3: (w: Wide) -> u64", "  bind x0 = w\n  ldr x0, [x0, #24]\n  ret", "outside its 24 bytes"},
		{"store into the caller's copy", "poke: (w: Wide) -> u64", "  bind x0 = w\n  clobber x9\n  mov x9, #1\n  str x9, [x0]\n  mov x0, x9\n  ret", "read-only copy"},
		{"indexed record memory without a guard", "idx: (w: Wide, i: u32) -> u64", "  bind x0 = w\n  bind w1 = i\n  ldr x0, [x0, w1, uxtw #3]\n  ret", "without a dominating constant index guard"},
		{"indexed record memory past the extent", "idx: (w: Wide, i: u32) -> u64", "  bind x0 = w\n  bind w1 = i\n  cmp w1, #4\n  b.hs trap\n  ldr x0, [x0, w1, uxtw #3]\n  ret\ntrap:\n  brk #1", "past the 24 bytes"},
		{"reference dead after a call", "sum_after: (w: Wide) -> u64", "  bind x0 = w\n  clobber x29, x30\n  frame 16\n  sub sp, sp, #16\n  stp x29, x30, [sp]\n  bl helper\n  ldr x0, [x0, #16]\n  ldp x29, x30, [sp]\n  add sp, sp, #16\n  ret", "memory operands go through the declared sp frame or a bound span base"},
		{"result area written past its size", "make: (a: u64) -> Wide", "  bind x0 = a\n  str x0, [x8, #24]\n  ret", "outside its 24 bytes"},
		{"HFA refused", "scale: (h: Hfa) -> u64", "  bind x0, x1 = h\n  mov x0, #0\n  ret", "homogeneous floating-point aggregate"},
	}
	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			if findings := check(t, tc.decl, tc.body); !strings.Contains(findings, tc.want) {
				t.Fatalf("expected a finding mentioning %q, got:\n%s", tc.want, findings)
			}
		})
	}
}

// A span parked in callee-saved registers: `mov x19, x0; mov w20, w1` copy
// the span's base and length facts, so the pair survives a call (the
// callee preserves x19–x28) and is walked from there; the original pair in
// x0/w1 dies with the call.
func TestCheckerSpanAliases(t *testing.T) {
	decl := "first_after: (v: []u32) -> u32"
	prologue := "  bind x0, w1 = v\n  clobber x9, x19, x20, x29, x30\n  frame 32\n  sub sp, sp, #32\n  stp x29, x30, [sp]\n  stp x19, x20, [sp, #16]\n  mov x19, x0\n  mov w20, w1\n  bl helper\n"
	epilogue := "  ldp x19, x20, [sp, #16]\n  ldp x29, x30, [sp]\n  add sp, sp, #32\n  ret\ntrap:\n  brk #1"
	accept := prologue + "  mov w9, #0\n  cmp w9, w20\n  b.hs trap\n  ldr w0, [x19, w9, uxtw #2]\n" + epilogue
	unit, errs := ParseUnit("alias.oakasm", decl+" = {\n"+accept+"\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	sig, _ := parseSignature(decl)
	if findings := Check(unit.Functions[0], sig, map[string]bool{"helper": true}); len(findings) != 0 {
		t.Fatalf("a span walked from its parked pair after a call must pass: %v", findings)
	}
	cases := []struct{ name, body, want string }{
		{"original base dies at the call", prologue + "  mov w9, #0\n  cmp w9, w20\n  b.hs trap\n  ldr w0, [x0, w9, uxtw #2]\n" + epilogue, "memory operands go through the declared sp frame or a bound span base"},
		// The overwritten copy holds a known constant, so the compare is a
		// constant guard — which proves nothing about a span with no
		// proven minimum length.
		{"length copy overwritten", prologue + "  mov w20, #8\n  mov w9, #0\n  cmp w9, w20\n  b.hs trap\n  ldr w0, [x19, w9, uxtw #2]\n" + epilogue, "the span's proven minimum length is 0"},
		{"guard against another register", prologue + "  mov w9, #0\n  mov w0, #4\n  cmp w9, w0\n  b.hs trap\n  ldr w0, [x19, w9, uxtw #2]\n" + epilogue, "the span's proven minimum length is 0"},
		{"length guard through the copy", prologue + "  cmp w20, #1\n  b.lo trap\n  ldr w0, [x19]\n" + epilogue, ""},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			unit, errs := ParseUnit(tc.name+".oakasm", decl+" = {\n"+tc.body+"\n}\n")
			if len(errs) != 0 {
				t.Fatalf("parse errors: %v", errs)
			}
			joined := strings.Join(Check(unit.Functions[0], sig, map[string]bool{"helper": true}), "\n")
			if tc.want == "" {
				if joined != "" {
					t.Fatalf("expected no findings, got:\n%s", joined)
				}
				return
			}
			if !strings.Contains(joined, tc.want) {
				t.Fatalf("expected a finding mentioning %q, got:\n%s", tc.want, joined)
			}
		})
	}
}

// Typed pointer memory: span/view parameters bind a register pair and are
// addressable only under a dominating length guard.
func TestCheckerSpanAccess(t *testing.T) {
	decl := "first_two: (frame: [*]u64) -> u64"
	accept := "  bind x0, w1 = frame\n  clobber x9\n  cmp w1, #2\n  b.lo short\n  ldr x9, [x0, #8]\n  ldr x0, [x0]\n  add x0, x0, x9\n  ret\nshort:\n  mov x0, #0\n  ret"
	unit, errs := ParseUnit("span.oakasm", decl+" = {\n"+accept+"\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	sig, _ := parseSignature(decl)
	if findings := Check(unit.Functions[0], sig, nil); len(findings) != 0 {
		t.Fatalf("guarded span access must pass: %v", findings)
	}

	cases := []struct{ name, decl, body, want string }{
		{"unguarded", decl, "  bind x0, w1 = frame\n  ldr x0, [x0]\n  ret", "without a dominating bounds guard"},
		{"beyond guard", decl, "  bind x0, w1 = frame\n  cmp w1, #2\n  b.lo short\n  ldr x0, [x0, #16]\n  ret\nshort:\n  mov x0, #0\n  ret", "guard proves only 2 elements"},
		{"padded x1 is no guard", decl, "  bind x0, w1 = frame\n  cmp x1, #2\n  b.lo short\n  ldr x0, [x0]\n  ret\nshort:\n  mov x0, #0\n  ret", "without a dominating bounds guard"},
		// The guard's own failure branch lands on the label: one predecessor
		// carries len >= 2, the other nothing, so the merge holds nothing.
		{"guard lost at merge", decl, "  bind x0, w1 = frame\n  cmp w1, #2\n  b.lo again\nagain:\n  ldr x0, [x0]\n  ret", "without a dominating bounds guard"},
		{"pre-index on span base", decl, "  bind x0, w1 = frame\n  cmp w1, #2\n  b.lo short\n  ldr x0, [x0, #8]!\n  ret\nshort:\n  mov x0, #0\n  ret", "never moved"},
		{"store through view", "peek: (bytes: []u8) -> u64", "  bind x0, w1 = bytes\n  clobber w9\n  cmp w1, #4\n  b.lo short\n  mov w9, #1\n  str w9, [x0]\n  mov x0, #0\n  ret\nshort:\n  mov x0, #0\n  ret", "read-only view"},
		{"scalar binding for span", decl, "  bind x0 = frame\n  mov x0, #0\n  ret", "binds a pair"},
		{"wrong pair widths", decl, "  bind x0, x1 = frame\n  mov x0, #0\n  ret", "w1 (length"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			unit, errs := ParseUnit(tc.name+".oakasm", tc.decl+" = {\n"+tc.body+"\n}\n")
			if len(errs) != 0 {
				t.Fatalf("parse errors: %v", errs)
			}
			sig, err := parseSignature(tc.decl)
			if err != nil {
				t.Fatal(err)
			}
			joined := strings.Join(Check(unit.Functions[0], sig, nil), "\n")
			if !strings.Contains(joined, tc.want) {
				t.Fatalf("expected a finding mentioning %q, got:\n%s", tc.want, joined)
			}
		})
	}
}

// Two spans the condition proves to have one length (`cmp wA, wB; b.ne`,
// lenEqual): the slack guard over one span's length bounds the same lanes
// of the other, for the element address's region as for the access
// (Oak.Assembler.index_under_equal_len) — `len(a) == len(b) ? { … }` over
// vector loads of both spans keeps one slack test.
func TestCheckerLaneRegionUnderEqualLengths(t *testing.T) {
	decl := "both: (a: []f32, b: []f32, i: u32) -> u32"
	body := "  bind x0, w1 = a\n  bind x2, w3 = b\n  bind w4 = i\n  clobber x9, x10, x11, v0, v1\n  cmp w1, w3\n  b.ne trap\n  cmp w1, #4\n  b.lo trap\n  sub w9, w1, #4\n  cmp w4, w9\n  b.hi trap\n  add x10, x0, w4, uxtw #2\n  ldr q0, [x10]\n  add x11, x2, w4, uxtw #2\n  ldr q1, [x11]\n  mov w0, v1.s[1]\n  ret\ntrap:\n  brk #1"
	// The same through copies of the lengths: the compare reads the
	// copies (`w12`, `w13`), the slack test the primary — one value each.
	copies := "  bind x0, w1 = a\n  bind x2, w3 = b\n  bind w4 = i\n  clobber x9, x10, x11, x12, x13, v0, v1\n  mov w12, w1\n  mov w13, w3\n  cmp w12, w13\n  b.ne trap\n  cmp w12, #4\n  b.lo trap\n  sub w9, w1, #4\n  cmp w4, w9\n  b.hi trap\n  add x10, x0, w4, uxtw #2\n  ldr q0, [x10]\n  add x11, x2, w4, uxtw #2\n  ldr q1, [x11]\n  mov w0, v1.s[1]\n  ret\ntrap:\n  brk #1"
	for name, text := range map[string]string{"direct": body, "through copies": copies} {
		unit, errs := ParseUnit("equal.oakasm", decl+" = {\n"+text+"\n}\n")
		if len(errs) != 0 {
			t.Fatal(errs)
		}
		sig, _ := parseSignature(decl)
		if findings := Check(unit.Functions[0], sig, nil); len(findings) != 0 {
			t.Fatalf("%s: the second span's lanes under the first's slack guard and the length equality must pass: %v", name, findings)
		}
	}
	// Without the equality the second span's lanes are unguarded.
	unguarded := strings.Replace(body, "  cmp w1, w3\n  b.ne trap\n", "", 1)
	unit, errs := ParseUnit("equal.oakasm", decl+" = {\n"+unguarded+"\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	sig, _ := parseSignature(decl)
	if findings := Check(unit.Functions[0], sig, nil); len(findings) == 0 {
		t.Fatalf("without the length equality the second span's load must be refused")
	}
}
