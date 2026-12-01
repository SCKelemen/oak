package asm

import (
	"fmt"
	"strings"
	"testing"
)

// Adversarial bodies for the mechanisms that decide the converse
// trap-domain obligation (docs/spec/94-assembler.md §8, "Two-way
// trap-domain admission"). Each refused body is built so that a mistake
// in one mechanism would prove it: none may be proven, and none of the
// mechanisms may report a mismatch it has no witness for.

func mustNotProve(t *testing.T, name string, v Verdict) {
	t.Helper()
	if v.Kind == VerdictProven {
		t.Errorf("%s: proven: %s", name, v.Message)
	}
}

// The hoisted-guard premise (loopEvent.trapsBefore): a loop's iterations
// may assume only the guards the machine evaluated before reaching the
// loop on that path.
func TestConverseHoistedGuardMustPrecedeTheLoop(t *testing.T) {
	// Two loops in sequence; the Oak body asserts in the first loop's
	// body, and the machine's one guard sits between the loops, after the
	// first loop's stores.
	decl := "fill: (v: [*]u32, n: u32, b: u32) -> ()"
	oak := "{\n i: u32 = u32(0)\n while i < n {\n  assert(b != u32(1234))\n  v[i] = u32(0)\n  i = i + u32(1)\n }\n j: u32 = u32(0)\n while j < n {\n  v[j] = u32(1)\n  j = j + u32(1)\n }\n}"
	loops := func(before, between string) string {
		return "  bind x0, w1 = v\n  bind w2 = n\n  bind w3 = b\n  clobber w9, w10\n" + before + "  mov w9, #0\nfirst:\n  cmp w9, w2\n  b.hs mid\n  cmp w9, w1\n  b.hs trap\n  str wzr, [x0, w9, uxtw #2]\n  add w9, w9, #1\n  b first\nmid:\n" + between + "  mov w9, #0\n  mov w10, #1\nsecond:\n  cmp w9, w2\n  b.hs done\n  cmp w9, w1\n  b.hs trap\n  str w10, [x0, w9, uxtw #2]\n  add w9, w9, #1\n  b second\ndone:\n  ret" + trapEpilogue
	}
	guard := "  cbz w2, %s\n  cmp w3, #1234\n  b.eq trap\n%s:\n"
	mustNotProve(t, "the guard between the loops, after the first loop's stores",
		verifyCase(t, decl, oak, loops("", fmt.Sprintf(guard, "skip", "skip"))))
	if v := verifyCase(t, decl, oak, loops(fmt.Sprintf(guard, "skip", "skip"), "")); v.Kind != VerdictProven {
		t.Logf("the guard before the first loop: %s: %s", v.Kind, v.Message)
	}

	// A guard on a sibling branch that does not dominate the loop: the
	// machine checks b only where c is not zero, then both paths run the
	// loop whose every iteration the Oak body guards.
	decl = "count: (n, b, c: u32) -> u32"
	oak = "{\n i: u32 = u32(0)\n while i < n {\n  assert(b != u32(1234))\n  i = i + u32(1)\n }\n i\n}"
	sibling := "  bind w0 = n\n  bind w1 = b\n  bind w2 = c\n  clobber w9\n  cbz w0, enter\n  cbz w2, enter\n  cmp w1, #1234\n  b.eq trap\nenter:\n  mov w9, #0\nloop:\n  cmp w9, w0\n  b.hs done\n  add w9, w9, #1\n  b loop\ndone:\n  mov w0, w9\n  ret" + trapEpilogue
	mustNotProve(t, "the guard on a sibling branch", verifyCase(t, decl, oak, sibling))
	// The control: the guard on the one path that runs the loop (a zero
	// trip count leaves for the exit, as the lowering spells a hoist). Two
	// paths into one loop site keep no hoisted premise, so the form above
	// with its sibling test removed is refused too; that is the
	// conservative side.
	dominating := strings.Replace(sibling, "  cbz w2, enter\n", "", 1)
	mustNotProveOrProven := verifyCase(t, decl, oak, dominating)
	t.Logf("two paths into the loop site: %s", mustNotProveOrProven.Kind)
	dominating = strings.Replace(dominating, "  cbz w0, enter\n", "  mov w9, #0\n  cbz w0, done\n", 1)
	if v := verifyCase(t, decl, oak, dominating); v.Kind != VerdictProven {
		t.Errorf("the guard on the one path to the loop: got %s: %s", v.Kind, v.Message)
	}
}

// The machine's first-iteration projection (innerFirst): a source trap in
// the scope around a loop is covered by the machine loop's first header
// or body only where the machine reaches the loop and runs that iteration.
func TestConverseFirstIterationProjection(t *testing.T) {
	decl := "count: (n, b: u32) -> u32"
	loop := "{\n i: u32 = u32(0)\n while i < n {\n  i = i + u32(1)\n }\n i\n}"
	// The Oak body asserts before the loop, whatever n is.
	always := strings.Replace(loop, "{\n i:", "{\n assert(b != u32(1234))\n i:", 1)
	// The Oak body asserts before the loop where the loop will run.
	entered := strings.Replace(loop, "{\n i:", "{\n n != u32(0) ? { assert(b != u32(1234)) } | { }\n i:", 1)
	machine := func(guard string) string {
		return "  bind w0 = n\n  bind w1 = b\n  clobber w9\n  mov w9, #0\nloop:\n  cmp w9, w0\n  b.hs done\n" + guard + "  add w9, w9, #1\n  b loop\ndone:\n  mov w0, w9\n  ret" + trapEpilogue
	}
	firstOnly := machine("  cbnz w9, next\n  cmp w1, #1234\n  b.eq trap\nnext:\n")
	laterOnly := machine("  cbz w9, next\n  cmp w1, #1234\n  b.eq trap\nnext:\n")
	// Guarded in the first iteration only: where n is zero the loop does
	// not run, and the Oak body that asserts whatever n is traps alone.
	mustNotProve(t, "first iteration guarded, the source asserts on every input", verifyCase(t, decl, always, firstOnly))
	// Guarded in every iteration but the first: with n = 1 the machine
	// returns where the Oak body, asserting wherever the loop runs, traps.
	mustNotProve(t, "later iterations guarded, the first is not", verifyCase(t, decl, entered, laterOnly))
	mustNotProve(t, "later iterations guarded, the source asserts on every input", verifyCase(t, decl, always, laterOnly))
	if v := verifyCase(t, decl, entered, firstOnly); v.Kind != VerdictProven {
		t.Logf("first iteration guarded, the source asserts where the loop runs: %s: %s", v.Kind, v.Message)
	}

	// A rotated machine loop: entered only where n is not zero, its test
	// at the bottom, so the branch back is taken on the continue condition
	// and the fall-through is the exit. The guard is in the first body.
	rotated := "  bind w0 = n\n  bind w1 = b\n  clobber w9\n  mov w9, #0\n  cbz w0, done\nloop:\n  cbnz w9, next\n  cmp w1, #1234\n  b.eq trap\nnext:\n  add w9, w9, #1\n  cmp w9, w0\n  b.lo loop\ndone:\n  mov w0, w9\n  ret" + trapEpilogue
	mustNotProve(t, "rotated loop, the source asserts on every input", verifyCase(t, decl, always, rotated))
	// The same loop with the guard in every body but the first.
	rotatedLater := strings.Replace(rotated, "  cbnz w9, next\n", "  cbz w9, next\n", 1)
	mustNotProve(t, "rotated loop guarded after its first body", verifyCase(t, decl, entered, rotatedLater))
}

// The returning-end decision (machineReturnsRefuteTraps) rests on the
// executor's ends covering every input. Past the path budget the paths
// are merged at their joins, and a merged end stands for inputs whose
// branch conditions it no longer holds: the Oak trap on one of them must
// not be refuted by facts another path established.
func TestConverseReturningEndsUnderMergedPaths(t *testing.T) {
	decl := "bits: (a, b: u64) -> u64"
	// Sixteen independent forks, then a trap the Oak body reaches where
	// bit 0 of a is set and b is 1234.
	var oak, machine strings.Builder
	oak.WriteString("{\n r: u64 = u64(0)\n")
	machine.WriteString("  bind x0 = a\n  bind x1 = b\n  clobber x9\n  mov x9, #0\n")
	for k := 0; k < 16; k++ {
		fmt.Fprintf(&oak, " (a >> u64(%d)) & u64(1) != u64(0) ? { r = r + u64(%d) } | { }\n", k, k+1)
		fmt.Fprintf(&machine, "  tbz x0, #%d, skip%d\n  add x9, x9, #%d\nskip%d:\n", k, k, k+1, k)
	}
	oak.WriteString(" a & u64(1) != u64(0) ? { assert(b != u64(1234)) } | { }\n r\n}")
	unguarded := machine.String() + "  mov x0, x9\n  ret"
	mustNotProve(t, "sixteen forks merged, the assert dropped", verifyCase(t, decl, oak.String(), unguarded))
	// The guard on the wrong side of the fork it depends on: where bit 0
	// is clear.
	wrong := machine.String() + "  tbnz x0, #0, out\n  cmp x1, #1234\n  b.eq trap\nout:\n  mov x0, x9\n  ret" + trapEpilogue
	mustNotProve(t, "sixteen forks merged, the assert on the other side", verifyCase(t, decl, oak.String(), wrong))
	right := machine.String() + "  tbz x0, #0, out\n  cmp x1, #1234\n  b.eq trap\nout:\n  mov x0, x9\n  ret" + trapEpilogue
	if v := verifyCase(t, decl, oak.String(), right); v.Kind != VerdictProven {
		t.Logf("sixteen forks merged, the assert kept: %s: %s", v.Kind, v.Message)
	}

	// A body whose every machine path traps or returns, with one path the
	// Oak body traps on and the machine returns from: two forks, the
	// guard under only one combination.
	decl = "pick: (a, b, c: u64) -> u64"
	source := "{\n assert(c != u64(1234))\n a != u64(0) ? (b != u64(0) ? u64(1) | u64(2)) | u64(3)\n}"
	partial := "  bind x0 = a\n  bind x1 = b\n  bind x2 = c\n  cbz x0, three\n  cbz x1, two\n  cmp x2, #1234\n  b.eq trap\n  mov x0, #1\n  ret\ntwo:\n  cmp x2, #1234\n  b.eq trap\n  mov x0, #2\n  ret\nthree:\n  mov x0, #3\n  ret" + trapEpilogue
	mustNotProve(t, "the guard missing on one of three returning paths", verifyCase(t, decl, source, partial))
}

// A witness mismatch needs the machine's trap condition false under the
// witness valuation. A package cell is not among the witness inputs and
// reads zero on both sides: the Oak run then traps on `st != 0` on every
// witness while the machine's run, forking on the cell it cannot read,
// returns on one side. That is no witness of a difference. The second
// assert holds on every input and is beyond the straight-line decision
// (a quotient), so the obligation is undecided and the witness search
// runs.
func TestConverseWitnessDoesNotMistakeAnUnboundCell(t *testing.T) {
	const decl = "gate: (a: u64) -> u64"
	const oak = "{\n assert(st != u8(0))\n assert(a / u64(3) <= a)\n a\n}"
	const machine = "  bind x0 = a\n  clobber x9, x10\n  adrp x9, st\n  add x9, x9, :lo12:st\n  ldrb w10, [x9]\n  cbz w10, trap\n  ret" + trapEpilogue
	unit, errs := ParseUnit("gate.oakasm", decl+" = {\n"+machine+"\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	fn := unit.Functions[0]
	fn.Globals = map[string]Global{"st": {Type: "u8", Bits: 8}}
	sig, err := parseSignature(decl)
	if err != nil {
		t.Fatal(err)
	}
	spec, err := parseSignatureWithBody(decl + " = " + oak)
	if err != nil {
		t.Fatal(err)
	}
	v := Verify(fn, sig, spec.Body)
	if v.Kind == VerdictMismatch {
		t.Fatalf("a cell the witness does not bind was read as a difference: %s", v.Message)
	}
	t.Logf("%s: %s", v.Kind, v.Message)
	// The machine without its guard does differ, but on no witness the
	// valuation can show (the cell reads zero, where both would trap):
	// never proven, and a mismatch only if a witness shows it.
	dropped := strings.Replace(machine, "  cbz w10, trap\n", "", 1)
	dropped = strings.Replace(dropped, trapEpilogue, "", 1)
	unit, errs = ParseUnit("gate.oakasm", decl+" = {\n"+dropped+"\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	fn = unit.Functions[0]
	fn.Globals = map[string]Global{"st": {Type: "u8", Bits: 8}}
	mustNotProve(t, "the cell's guard dropped", Verify(fn, sig, spec.Body))
}
