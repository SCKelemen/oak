package asm

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// The trap-domain obligation is two-way (docs/spec/94-assembler.md §8,
// "Two-way trap-domain admission"): a body is proven only if, on every
// well-typed input, the machine reaches a trap end exactly where the Oak
// body traps. Each refused case here is a machine body that returns where
// Oak traps; under the one-way rule every one of them was "proven".

type twoWayCase struct {
	name, decl, oak, machine string
}

func requireRefused(t *testing.T, tc twoWayCase, wantMismatch bool) {
	t.Helper()
	v := verifyCase(t, tc.decl, tc.oak, tc.machine)
	if v.Kind == VerdictProven {
		t.Errorf("%s: proven, but the machine returns where Oak traps: %s", tc.name, v.Message)
		return
	}
	if wantMismatch && (v.Kind != VerdictMismatch || !strings.Contains(v.Message, "Oak traps where the machine yields a value")) {
		t.Errorf("%s: want a mismatch naming the input on which Oak traps, got %s: %s", tc.name, v.Kind, v.Message)
	}
}

func requireProven(t *testing.T, tc twoWayCase) {
	t.Helper()
	if v := verifyCase(t, tc.decl, tc.oak, tc.machine); v.Kind != VerdictProven {
		t.Errorf("%s: want proven, got %s: %s", tc.name, v.Kind, v.Message)
	}
}

// verifyWithCallee verifies a caller whose callees are taken at their Oak
// bodies (call summaries).
func verifyWithCallee(t *testing.T, decl, oak, machine string, callees ...string) Verdict {
	t.Helper()
	unit, errs := ParseUnit("caller.oakasm", decl+" = {\n"+machine+"\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	sig, err := parseSignature(decl)
	if err != nil {
		t.Fatal(err)
	}
	fn := unit.Functions[0]
	fn.Callees = map[string]*ast.FunctionStatement{}
	leaf := map[string]bool{}
	for _, source := range callees {
		callee, err := parseSignatureWithBody(source)
		if err != nil {
			t.Fatal(err)
		}
		fn.Callees[callee.Name.Value] = callee
		leaf[callee.Name.Value] = true
	}
	if findings := Check(fn, sig, leaf); len(findings) != 0 {
		t.Fatalf("checker: %v", findings)
	}
	spec, err := parseSignatureWithBody(decl + " = " + oak)
	if err != nil {
		t.Fatal(err)
	}
	return Verify(fn, sig, spec.Body)
}

const trapEpilogue = "\ntrap:\n  brk #1"

// A dropped assert is a dropped check: the machine returns `a` on the
// inputs the Oak body refuses.
func TestTwoWayTrapDomainDroppedAssert(t *testing.T) {
	decl := "f: (a: u64) -> u64"
	oak := "{ assert(a > u64(3)); a }"
	requireRefused(t, twoWayCase{"dropped assert", decl, oak, "  bind x0 = a\n  ret"}, true)
	// Weakened: the machine checks a > 2 where Oak asserts a > 3.
	requireRefused(t, twoWayCase{"weakened assert", decl, oak, "  bind x0 = a\n  cmp x0, #2\n  b.ls trap\n  ret" + trapEpilogue}, true)
	// Strengthened: the machine traps at a == 4 where Oak returns (the
	// first direction, as before).
	if v := verifyCase(t, decl, oak, "  bind x0 = a\n  cmp x0, #4\n  b.ls trap\n  ret"+trapEpilogue); v.Kind == VerdictProven {
		t.Errorf("strengthened assert: proven: %s", v.Message)
	}
	requireProven(t, twoWayCase{"kept assert", decl, oak, "  bind x0 = a\n  cmp x0, #3\n  b.ls trap\n  ret" + trapEpilogue})
}

// A division without its zero check: `udiv` yields zero where Oak traps.
func TestTwoWayTrapDomainDroppedDivisorCheck(t *testing.T) {
	decl := "f: (a, b: u64) -> u64"
	requireRefused(t, twoWayCase{"dropped zero check", decl, "a / b", "  bind x0 = a\n  bind x1 = b\n  udiv x0, x0, x1\n  ret"}, true)
	requireProven(t, twoWayCase{"kept zero check", decl, "a / b", "  bind x0 = a\n  bind x1 = b\n  cbz x1, trap\n  udiv x0, x0, x1\n  ret" + trapEpilogue})
	requireRefused(t, twoWayCase{"dropped zero check of a remainder", decl, "a % b", "  bind x0 = a\n  bind x1 = b\n  clobber x9\n  udiv x9, x0, x1\n  msub x0, x9, x1, x0\n  ret"}, true)
}

// A caller that fabricates a longer ABI length for a table argument: the
// callee, taken at its Oak body, checks the index against the length it
// was given, so the machine reads past the table where Oak traps.
func TestTwoWayTrapDomainFabricatedTableLength(t *testing.T) {
	tables := map[string]Table{"data_T": {Size: 16, Elem: 4}}
	for _, length := range []int{5, 100} {
		v := verifyViewArgumentCall(t, "read: (v: []u32, i: u32) -> u32 = v[i]", length, tables)
		if v.Kind == VerdictProven {
			t.Errorf("ABI length %d over a 4-element table: proven: %s", length, v.Message)
		}
	}
	if v := verifyViewArgumentCall(t, "read: (v: []u32, i: u32) -> u32 = v[i]", 4, tables); v.Kind != VerdictProven {
		t.Errorf("the table's own length: got %s: %s", v.Kind, v.Message)
	}
}

// A variable shift whose count guard is dropped or weakened: the machine
// wraps the count where Oak traps at the width.
func TestTwoWayTrapDomainShiftGuard(t *testing.T) {
	decl := "f: (a, n: u64) -> u64"
	requireProven(t, twoWayCase{"guarded shift", decl, "a << n", "  bind x0 = a\n  bind x1 = n\n  cmp x1, #64\n  b.hs trap\n  lsl x0, x0, x1\n  ret" + trapEpilogue})
	requireRefused(t, twoWayCase{"unguarded shift", decl, "a << n", "  bind x0 = a\n  bind x1 = n\n  lsl x0, x0, x1\n  ret"}, false)
	requireRefused(t, twoWayCase{"shift guarded past the width", decl, "a << n", "  bind x0 = a\n  bind x1 = n\n  cmp x1, #65\n  b.hs trap\n  lsl x0, x0, x1\n  ret" + trapEpilogue}, false)
	// A constant count at the width traps wherever it is reached.
	requireRefused(t, twoWayCase{"constant count at the width", "g: (a: u32) -> u32", "a << 32", "  bind w0 = a\n  mov w0, #0\n  ret"}, false)
}

// A trapping addition whose overflow check is dropped: the machine wraps.
func TestTwoWayTrapDomainOverflowGuard(t *testing.T) {
	decl := "f: (a, b: u32) -> u32"
	oak := "u32_trapping_add(a, b)"
	requireProven(t, twoWayCase{"checked add", decl, oak, "  bind w0 = a\n  bind w1 = b\n  adds w0, w0, w1\n  b.hs trap\n  ret" + trapEpilogue})
	requireRefused(t, twoWayCase{"wrapping add", decl, oak, "  bind w0 = a\n  bind w1 = b\n  add w0, w0, w1\n  ret"}, false)
}

// A truncating float conversion whose range check is dropped or narrowed
// on one side: fcvtzs saturates where Oak traps.
func TestTwoWayTrapDomainConversionGuard(t *testing.T) {
	decl := "low: (x: f32) -> i32"
	oak := "i32_trunc_f32(x)"
	requireRefused(t, twoWayCase{"unchecked conversion", decl, oak, "  bind s0 = x\n  fcvtzs w0, s0\n  ret"}, false)
	requireRefused(t, twoWayCase{"upper bound dropped", decl, oak, strings.Join([]string{
		"  bind s0 = x",
		"  clobber w9, s1",
		"  movz w9, #52992, lsl #16",
		"  fmov s1, w9",
		"  fcmp s0, s1",
		"  b.lt trap",
		"  fcvtzs w0, s0",
		"  ret",
	}, "\n") + trapEpilogue}, false)
}

// Bounds through a callee: the caller hands the callee a longer span than
// it was given, so the callee's check passes where Oak's fails.
func TestTwoWayTrapDomainBoundsThroughCallee(t *testing.T) {
	decl := "get: (v: []u32, i: u32) -> u32"
	read := "read: (s: []u32, i: u32) -> u32 = s[i]"
	call := func(length string) string {
		return "  bind x0, w1 = v\n  bind w2 = i\n  clobber x0, x1, x2, x30\n  frame 16\n  sub sp, sp, #16\n  str x30, [sp]\n" + length + "  bl read\n  ldr x30, [sp]\n  add sp, sp, #16\n  ret"
	}
	if v := verifyWithCallee(t, decl, "read(v, i)", call(""), read); v.Kind != VerdictProven {
		t.Errorf("the span passed whole: got %s: %s", v.Kind, v.Message)
	}
	if v := verifyWithCallee(t, decl, "read(v, i)", call("  add w1, w1, #1\n"), read); v.Kind == VerdictProven {
		t.Errorf("a length one past the span's: proven: %s", v.Message)
	}
}

// A trap behind a call summary: the Oak body calls an asserting callee
// whose result does not reach the value, and the machine drops the call.
func TestTwoWayTrapDomainDroppedTrappingCall(t *testing.T) {
	decl := "f: (a, b: u64) -> u64"
	oak := "{\n t: u64 = chk(b)\n a + (t - t)\n}"
	chk := "chk: (b: u64) -> u64 = {\n assert(b > u64(3))\n b\n}"
	if v := verifyWithCallee(t, decl, oak, "  bind x0 = a\n  bind x1 = b\n  ret", chk); v.Kind == VerdictProven {
		t.Errorf("the call to an asserting callee dropped: proven: %s", v.Message)
	}
	kept := "  bind x0 = a\n  bind x1 = b\n  clobber x0, x1, x19, x30\n  frame 16\n  sub sp, sp, #16\n  stp x19, x30, [sp]\n  mov x19, x0\n  mov x0, x1\n  bl chk\n  mov x0, x19\n  ldp x19, x30, [sp]\n  add sp, sp, #16\n  ret"
	if v := verifyWithCallee(t, decl, oak, kept, chk); v.Kind != VerdictProven {
		t.Errorf("the call kept: got %s: %s", v.Kind, v.Message)
	}
}

// A trap inside a loop on a late iteration: the machine loop drops the
// per-iteration assert, which no witness input reaches.
func TestTwoWayTrapDomainLoopGuardDropped(t *testing.T) {
	decl := "count: (n: u32) -> u32"
	source := strings.Replace(loopTrapCountSource, "  i =", "  assert(i != u32(1234))\n  i =", 1)
	dropped := strings.Replace(loopTrapCountMachine, "  cmp w9, #1234\n  b.eq trap\n", "", 1)
	dropped = strings.Replace(dropped, "\ntrap:\n  brk #1", "", 1)
	v := verifyCase(t, decl, source, dropped)
	if v.Kind == VerdictProven {
		t.Fatalf("a dropped per-iteration assert: proven: %s", v.Message)
	}
	if !strings.Contains(v.Message, "Oak may trap in the body where the machine does not") {
		t.Errorf("the refusal must name the converse body obligation: %s: %s", v.Kind, v.Message)
	}
	// The assert moved to iteration 1235 on the machine: both directions fail.
	moved := strings.Replace(loopTrapCountMachine, "#1234", "#1235", 1)
	if v := verifyCase(t, decl, source, moved); v.Kind == VerdictProven {
		t.Errorf("a moved per-iteration assert: proven: %s", v.Message)
	}
	// A source header trap the machine drops.
	header := strings.Replace(loopTrapCountSource, "while i < n", "while (true ? {\n assert(i != u32(1234))\n i\n} | u32(0)) < n", 1)
	if v := verifyCase(t, decl, header, dropped); v.Kind == VerdictProven {
		t.Errorf("a dropped header assert: proven: %s", v.Message)
	}
	// A trap after the loop the machine drops.
	after := strings.Replace(loopTrapCountSource, " i\n}", " assert(i != u32(1234))\n i\n}", 1)
	if v := verifyCase(t, decl, after, dropped); v.Kind == VerdictProven {
		t.Errorf("a dropped assert after the loop: proven: %s", v.Message)
	}
}

// A guard hoisted out of a loop is covered only when the machine evaluates
// it before the loop: the same guard placed after the loop leaves the
// iterations between unguarded.
func TestTwoWayTrapDomainHoistNeedsTheGuardBeforeTheLoop(t *testing.T) {
	decl := "count: (n, b: u32) -> u32"
	source := strings.Replace(loopTrapCountSource, "  i =", "  assert(b != u32(1234))\n  i =", 1)
	machine := strings.Replace(loopTrapCountMachine, "  bind w0 = n\n", "  bind w0 = n\n  bind w1 = b\n", 1)
	machine = strings.Replace(machine, "  cmp w9, #1234\n  b.eq trap\n", "", 1)
	before := strings.Replace(machine, "loop:\n", "  cbz w0, done\n  cmp w1, #1234\n  b.eq trap\nloop:\n", 1)
	if v := verifyCase(t, decl, source, before); v.Kind != VerdictProven {
		t.Errorf("the guard hoisted before the loop: got %s: %s", v.Kind, v.Message)
	}
	after := strings.Replace(machine, "done:\n", "done:\n  cbz w0, skip\n  cmp w1, #1234\n  b.eq trap\nskip:\n", 1)
	if v := verifyCase(t, decl, source, after); v.Kind == VerdictProven {
		t.Errorf("the guard sunk below the loop: proven: %s", v.Message)
	}
}

// Guard elision the body itself justifies costs nothing: the comparison is
// of trap sets, and an elided guard's trap lies inside a kept guard's.
func TestTwoWayTrapDomainInBodyElision(t *testing.T) {
	// One zero check covers the assert and the division.
	requireProven(t, twoWayCase{"assert covers the divisor", "f: (a, b: u64) -> u64", "{ assert(b != u64(0)); a / b }",
		"  bind x0 = a\n  bind x1 = b\n  cbz x1, trap\n  udiv x0, x0, x1\n  ret" + trapEpilogue})
	// Two divisions by the same divisor: one check.
	requireProven(t, twoWayCase{"one check for two divisions", "f: (a, b: u64) -> u64", "(a / b) + (a / b)",
		"  bind x0 = a\n  bind x1 = b\n  cbz x1, trap\n  udiv x0, x0, x1\n  add x0, x0, x0\n  ret" + trapEpilogue})
	// The assert bounds the count, so the shift guard is inside its trap.
	requireProven(t, twoWayCase{"assert covers the shift count", "f: (a, n: u64) -> u64", "{ assert(n < u64(8)); a << n }",
		"  bind x0 = a\n  bind x1 = n\n  cmp x1, #8\n  b.hs trap\n  lsl x0, x0, x1\n  ret" + trapEpilogue})
	// A stronger assert makes the weaker one redundant.
	requireProven(t, twoWayCase{"a stronger assert first", "f: (a: u64) -> u64", "{ assert(a > u64(7)); assert(a > u64(3)); a }",
		"  bind x0 = a\n  cmp x0, #7\n  b.ls trap\n  ret" + trapEpilogue})
	// The assert establishes the length the element read needs.
	requireProven(t, twoWayCase{"assert covers the bound", "f: (s: []u32) -> u32", "{ assert(len(s) >= u32(1)); s[0] }",
		"  bind x0, w1 = s\n  cbz w1, trap\n  ldr w0, [x0]\n  ret" + trapEpilogue})
	// The elision is not justified when the kept guard is the weaker one.
	requireRefused(t, twoWayCase{"the weaker guard kept", "f: (a: u64) -> u64", "{ assert(a > u64(7)); assert(a > u64(3)); a }",
		"  bind x0 = a\n  cmp x0, #3\n  b.ls trap\n  ret" + trapEpilogue}, true)
}

// A guard kept on one path and dropped on the other: the converse is
// decided on every returning end of the machine, and the end that passed
// no guard refutes no source trap.
func TestTwoWayTrapDomainGuardDroppedOnOnePath(t *testing.T) {
	decl := "f: (a, b: u64) -> u64"
	oak := "{\n assert(b != u64(0))\n a > u64(3) ? a / b | b\n}"
	both := "  bind x0 = a\n  bind x1 = b\n  cbz x1, trap\n  cmp x0, #3\n  b.ls other\n  udiv x0, x0, x1\n  ret\nother:\n  mov x0, x1\n  ret" + trapEpilogue
	requireProven(t, twoWayCase{"the guard before the fork", decl, oak, both})
	each := "  bind x0 = a\n  bind x1 = b\n  cmp x0, #3\n  b.ls other\n  cbz x1, trap\n  udiv x0, x0, x1\n  ret\nother:\n  cbz x1, trap\n  mov x0, x1\n  ret" + trapEpilogue
	requireProven(t, twoWayCase{"the guard on each side of the fork", decl, oak, each})
	one := "  bind x0 = a\n  bind x1 = b\n  cmp x0, #3\n  b.ls other\n  cbz x1, trap\n  udiv x0, x0, x1\n  ret\nother:\n  mov x0, x1\n  ret" + trapEpilogue
	requireRefused(t, twoWayCase{"the guard on one side only", decl, oak, one}, true)
	// A status computed through conditionals guards the trapping operation
	// on the Oak side; the machine branches on each test.
	status := "{\n st: u64 = a > u64(3) ? u64(4) | u64(0)\n ok: Bool = st == u64(0)\n ok ? a / b | u64(7)\n}"
	branched := "  bind x0 = a\n  bind x1 = b\n  cmp x0, #3\n  b.hi seven\n  cbz x1, trap\n  udiv x0, x0, x1\n  ret\nseven:\n  mov x0, #7\n  ret" + trapEpilogue
	requireProven(t, twoWayCase{"a status chain against branches", decl, status, branched})
	unguarded := "  bind x0 = a\n  bind x1 = b\n  cmp x0, #3\n  b.hi seven\n  udiv x0, x0, x1\n  ret\nseven:\n  mov x0, #7\n  ret"
	requireRefused(t, twoWayCase{"a status chain, the divisor unchecked", decl, status, unguarded}, true)
}
