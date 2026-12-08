package main

import (
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
)

// TestOakSolverAgrees runs the default prover — the solver written in Oak
// (prove/solver/bdd.oak) deciding the bit-level rung, the Go decider
// replaying the winning order — over the self-hosted law corpus (spec/oak)
// and requires every verdict to agree node for node: the two solvers are
// twins, and a difference in either is a bug in one of them.
func TestOakSolverAgrees(t *testing.T) {
	files, err := filepath.Glob(filepath.Join("spec", "oak", "*.oak"))
	if err != nil || len(files) == 0 {
		t.Fatalf("spec/oak: %v (%d files)", err, len(files))
	}
	for _, file := range files {
		file := file
		if strings.HasSuffix(file, "_lean.oak") {
			continue // open theorems awaiting Lean; nothing for the solver to replay
		}
		t.Run(filepath.Base(file), func(t *testing.T) {
			code, out := oak(t, "prove", "--solver", "oak", "--cross", "go", file)
			if code != 0 || strings.Contains(out, "disagrees") || strings.Contains(out, "cannot restate") {
				t.Fatalf("exit %d:\n%s", code, out)
			}
			// These law files are in the Oak lowering's subset: every
			// bit-level row there must have been lowered in Oak as well.
			if scalarLawFiles[filepath.Base(file)] {
				for _, line := range strings.Split(out, "\n") {
					if strings.Contains(line, "at the bit level") && !strings.Contains(line, "lowered and decided in Oak") {
						t.Fatalf("not lowered in Oak: %s", line)
					}
				}
			}
		})
	}
}

// theoremConstantsLaws name a package constant and reason about a
// remainder (prove/theorem_constants_test.go). The constants are computed:
// the Oak lowering reads a constant with a literal initializer
// (prove/solver/syntax.oak sr_constant) and not these, so the Oak solver
// decides the Go lowering's serialized problem and the Go decider's replay
// must build the same diagram. Both blasters spell a comparison's eq bit
// by bit from the most significant bit down (asm/blast.go condition,
// prove/solver/bdd.oak bit_equality); when the twins drifted, every row
// here was a disagreement.
const theoremConstantsLaws = `
GAP: u32 = u32(2) * u32(2)
CATALOG: u32 = u32(4) + u32(1)

inset_len: (side: u32, gap: u32): u32 = side > gap * u32(2) ? side - gap * u32(2) | u32(0)

step: (c: u32, n: u32): u32 = n == u32(0) ? u32(0) | (c + u32(1)) % n

inset_fits: theorem (side: u32) { inset_len(side, GAP) <= side }

cursor_in_range: theorem (c: u32) { step(c, CATALOG) < CATALOG }

cursor_last: theorem (c: u32) { (step(c, CATALOG) == CATALOG - u32(1)) == (step(c, CATALOG) >= CATALOG - u32(1)) }

main: (): i32 = 0
`

func TestOakSolverAgreesOnSerializedProblems(t *testing.T) {
	file := filepath.Join(t.TempDir(), "constants.oak")
	if err := os.WriteFile(file, []byte(theoremConstantsLaws), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--solver", "oak", "--cross", "go", file)
	if code != 0 || strings.Contains(out, "disagrees") || !strings.Contains(out, "decided   cursor_in_range:") {
		t.Fatalf("exit %d:\n%s", code, out)
	}
	// The simple remainder bound can finish at the word-level rung. The
	// last-index equality still exercises the serialized comparator replay.
	rows := strings.Split(out, "\n")
	for _, name := range []string{"inset_fits", "cursor_last"} {
		if !slices.ContainsFunc(rows, func(row string) bool {
			return strings.HasPrefix(row, "decided   "+name+": at the bit level") &&
				strings.Contains(row, "the Oak solver); the Go decider agrees")
		}) {
			t.Fatalf("missing serialized solver agreement for %s:\n%s", name, out)
		}
	}
}

// scalarLawFiles are the law files whose bit-level theorems the Oak
// lowering must all take: every decided file of the corpus (the Lean
// file's open theorems aside).
var scalarLawFiles = map[string]bool{"layout.oak": true, "discharge.oak": true, "extents.oak": true, "intrinsics.oak": true, "witnesses.oak": true, "floats.oak": true, "adts.oak": true, "effects.oak": true, "mono.oak": true, "shapes.oak": true, "patterns.oak": true, "sums.oak": true, "lattice.oak": true}

// TestOakSolverSelfCheck runs the solver package's own main: the diagram
// laws on a few nodes and a hand-built problem through solve.
func TestOakSolverSelfCheck(t *testing.T) {
	code, out := oak(t, "run", filepath.Join("prove", "solver"))
	if code != 0 {
		t.Fatalf("exit %d:\n%s", code, out)
	}
}

// TestOakShellAgrees runs the prover written in Oak (--solver self: the
// checked source to rows and Lean projection, no Go proof decision) on every law
// file and requires the Go ladder to agree on every row's status and the
// Go extractor to agree with the projection byte for byte.
func TestOakShellAgrees(t *testing.T) {
	shellAgrees(t)
}

// TestOakShellAgreesNative runs the same check with the prover built
// through the verified native backend (docs/spec/94-assembler.md §9,
// sixteenth increment; OAK_SOLVER_NATIVE=1): every function the backend
// reaches is checked, verified against its Oak body, and encoded by the
// Oak assembler, and the rows must be the C build's — the C realization is
// the oracle for the machine code.
func TestOakShellAgreesNative(t *testing.T) {
	if runtime.GOARCH != "arm64" {
		t.Skip("the native backend's host lane is AArch64")
	}
	t.Setenv("OAK_SOLVER_NATIVE", "1")
	shellAgrees(t)
}

// CI runs this entry point in the very same test executable as the final
// unrestricted corpus. Only the per-candidate verdicts travel between jobs.
func TestPrepareNativeSolver(t *testing.T) {
	if os.Getenv("OAK_CI_PREPARE_NATIVE_SOLVER") != "1" {
		t.Skip("explicit native solver build for CI")
	}
	t.Setenv("OAK_SOLVER_NATIVE", "1")
	if _, err := oakSolverBinary(); err != nil {
		t.Fatal(err)
	}
}

func shellAgrees(t *testing.T) {
	files, err := filepath.Glob(filepath.Join("spec", "oak", "*.oak"))
	if err != nil || len(files) == 0 {
		t.Fatalf("spec/oak: %v (%d files)", err, len(files))
	}
	for _, file := range files {
		file := file
		if strings.HasSuffix(file, "_lean.oak") {
			continue // open theorems awaiting Lean: TestOakLeanAgrees projects them
		}
		t.Run(filepath.Base(file), func(t *testing.T) {
			out := filepath.Join(t.TempDir(), "out.lean")
			code, text := oak(t, "prove", "--solver", "self", "--cross", "go", "--witness", "--lean", out, file)
			if code != 0 || strings.Contains(text, "disagrees") || !strings.Contains(text, "the Go ladder agrees on") || strings.Contains(text, "agrees on 0 of") || !strings.Contains(text, "the Lean projection agrees with the Go extractor") {
				t.Fatalf("exit %d:\n%s", code, text)
			}
			// The compiled witness, driven from the shell, annotates the
			// rows whose domains the driver enumerates.
			if witnessedLawFiles[filepath.Base(file)] != strings.Contains(text, "witnessed in the compiled program") {
				t.Fatalf("witness annotation mismatch:\n%s", text)
			}
		})
	}
}

// witnessedLawFiles are the law files with a theorem the compiled
// witness's driver enumerates (the rest have only bit-level rows over
// wide or aggregate parameters).
var witnessedLawFiles = map[string]bool{"arithmetic.oak": true, "discharge.oak": true, "effects.oak": true, "floats.oak": true, "intrinsics.oak": true, "lattice.oak": true, "machines.oak": true, "patterns.oak": true, "protocols.oak": true, "quantifiers.oak": true, "shapes.oak": true, "witnesses.oak": true}

func TestOakShellInvariantSuccessorData(t *testing.T) {
	const source = `Counter: protocol = {
  data { value: u32 }
  init { value: u32(0) }
  initial Idle
  tick: Idle -> Done when data.value == u32(0) then { data.value = u32(1) }
}
bounded: invariant (s: CounterState, d: CounterData) { d.value <= u32(1) }
unchanged: invariant (s: CounterState, d: CounterData) { d.value == u32(0) }
`
	file := filepath.Join(t.TempDir(), "counter.oak")
	if err := os.WriteFile(file, []byte(source), 0o600); err != nil {
		t.Fatal(err)
	}
	code, output := oak(t, "prove", "--solver", "self", "--cross", "go", file)
	if code != 1 {
		t.Fatalf("expected the false invariant to exit 1, got %d:\n%s", code, output)
	}
	for _, want := range []string{
		"decided   bounded__step: at the bit level",
		"refuted   unchanged: invariant fails at the reachable state Done with {value: 1}",
		"the Go ladder agrees on 4 of 4 rows",
	} {
		if !strings.Contains(output, want) {
			t.Errorf("missing %q in protocol results:\n%s", want, output)
		}
	}
}

// TestOakCounterexamplesOmitBinders: a refuted quantified claim names the
// theorem's parameters only (docs/spec/125-verification.md section 2), from
// the prover written in Oak and through the hosted lowering alike. A
// binder's leaf is read by its own parameter term, and the body ranges over
// every value of it; the rows named one (`y=0, i@q1=0`).
func TestOakCounterexamplesOmitBinders(t *testing.T) {
	const source = `below: theorem (y: u32) { forall (i: u8) { u32(i) < y } }
small: theorem (a: [2]u32) { forall (i: u8) { a[u32(i) & u32(1)] < u32(7) } }
closed: theorem () { forall (x: u8) { x < u8(200) } }
halves: theorem (y: u8) { exists (x: u8) { x + x == y } }
`
	file := filepath.Join(t.TempDir(), "binders.oak")
	if err := os.WriteFile(file, []byte(source), 0o600); err != nil {
		t.Fatal(err)
	}
	for _, solver := range []string{"self", "oak"} {
		code, output := oak(t, "prove", "--solver", solver, "--cross", "go", file)
		if code != 1 || strings.Contains(output, "@q") || strings.Contains(output, "disagrees") {
			t.Errorf("--solver %s: exit %d:\n%s", solver, code, output)
			continue
		}
		for _, want := range []string{
			"refuted   below: counterexample y=0",
			"refuted   small: counterexample a[0]=0, a[1]=7",
			"refuted   closed: counterexample ",
			"refuted   halves: counterexample y = 1",
		} {
			if !strings.Contains(output, want) {
				t.Errorf("--solver %s: missing %q in:\n%s", solver, want, output)
			}
		}
	}
}

// TestOakLeanAgrees projects the law files whose theorems are left to Lean
// (the ones the ladder reports open) with the prover written in Oak and
// requires the Go extractor to agree byte for byte; the rows may be open.
func TestOakLeanAgrees(t *testing.T) {
	files, err := filepath.Glob(filepath.Join("spec", "oak", "*_lean.oak"))
	if err != nil || len(files) == 0 {
		t.Fatalf("spec/oak: %v (%d files)", err, len(files))
	}
	for _, file := range files {
		file := file
		t.Run(filepath.Base(file), func(t *testing.T) {
			out := filepath.Join(t.TempDir(), "out.lean")
			code, text := oak(t, "prove", "--solver", "self", "--cross", "go", "--lean", out, file)
			if code > 1 || strings.Contains(text, "disagrees") || strings.Contains(text, "differs") || !strings.Contains(text, "the Lean projection agrees with the Go extractor") {
				t.Fatalf("exit %d:\n%s", code, text)
			}
		})
	}
}

// The source solver must preserve the membership predicate or decline the
// file before emitting verdicts from unconstrained base values.
func TestSolverRefinementMembership(t *testing.T) {
	const source = `Empty: type = u8 where value < u8(0)
empty_first: theorem (e: Empty, x: u32) = false
empty_last: theorem (x: u32, e: Empty) = false
`
	file := filepath.Join(t.TempDir(), "empty.oak")
	if err := os.WriteFile(file, []byte(source), 0o600); err != nil {
		t.Fatal(err)
	}
	for _, solver := range []string{"go", "oak", "self"} {
		t.Run(solver, func(t *testing.T) {
			code, output := oak(t, "prove", "--solver", solver, "--cross", "go", file)
			if strings.Contains(output, "refuted   ") || strings.Contains(output, "counterexample") {
				t.Fatal(output)
			}
			// The source parser skips the refined type's declaration
			// (reason 378; tree.oak px_recover), so the theorems over it
			// are declined one by one: open, never decided or refuted.
			if solver == "self" && code != 0 && strings.Contains(output, "open      empty_first:") && strings.Contains(output, "open      empty_last:") && !strings.Contains(output, "decided   ") {
				return
			}
			if code != 0 || !strings.Contains(output, "decided   empty_first:") || !strings.Contains(output, "decided   empty_last:") {
				t.Fatalf("exit %d: %s", code, output)
			}
		})
	}
}

// Exercise the source lowering directly so enumeration and serialized Go
// problems cannot decide the UTF-8 obligations on the solver's behalf.
func TestOakSolverUTF8LeadRanges(t *testing.T) {
	const source = `cont: (b: u8): Bool = b >= u8(128) && b <= u8(191)
three: (a: u8, b: u8, c: u8): Bool { v: [3]u8 = [3]u8{a,b,c}; is_valid_utf8(view(&v)) }
four: (a: u8, b: u8, c: u8, d: u8): Bool { v: [4]u8 = [4]u8{a,b,c,d}; is_valid_utf8(view(&v)) }
three_leads: theorem (a: u8, b: u8, c: u8) {
  !(a >= u8(224) && a <= u8(239)) || three(a,b,c) == (cont(b) && cont(c) && (a != u8(224) || b >= u8(160)) && (a != u8(237) || b <= u8(159)))
}
four_leads: theorem (a: u8, b: u8, c: u8, d: u8) {
  !(a >= u8(240) && a <= u8(244)) || four(a,b,c,d) == (cont(b) && cont(c) && cont(d) && (a != u8(240) || b >= u8(144)) && (a != u8(244) || b <= u8(143)))
}
above_limit: theorem (b: u8) { four(u8(244), u8(144), b, u8(128)) }`
	theorems := []oakTheorem{{Name: "three_leads"}, {Name: "four_leads"}, {Name: "above_limit"}}
	verdicts, err := runOakSolver(theorems, [][]byte{[]byte(source)}, 0, 180000)
	if err != nil {
		t.Fatal(err)
	}
	for i, want := range []int{0, 0, 1} {
		if got := verdicts[i]; !got.Lowered || got.Status != want {
			t.Errorf("%s: got %+v, want source-lowered status %d", theorems[i].Name, got, want)
		}
	}
}

func TestOakSolverGuardedCallFrames(t *testing.T) {
	file := filepath.Join("prove", "testdata", "guarded-call-frames.oak")
	source, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	cases := []struct {
		name   string
		status int
	}{
		{"guarded_local", 0}, {"wrong_local", 1},
		{"skipped_trap", 0}, {"reached_trap", 4},
		{"guarded_alias", 3}, {"nested_guard", 3}, {"owner_write", 0},
	}
	var theorems []oakTheorem
	for _, tc := range cases {
		theorems = append(theorems, oakTheorem{Name: tc.name})
	}
	verdicts, err := runOakSolver(theorems, [][]byte{source}, 0, 16000)
	if err != nil {
		t.Fatal(err)
	}
	for i, tc := range cases {
		if got := verdicts[i]; got.Status != tc.status || (tc.status != 3 && !got.Lowered) {
			t.Errorf("%s: got %+v, want source-lowered status %d", tc.name, got, tc.status)
		}
	}
	code, output := oak(t, "prove", "--solver", "go", "--cases", "1", file)
	if code != 1 {
		t.Fatalf("expected refuted rows to exit 1, got %d:\n%s", code, output)
	}
	for _, row := range []string{
		"decided   guarded_local:", "refuted   wrong_local:",
		"decided   skipped_trap:", "refuted   reached_trap: the body traps",
		"refuted   guarded_alias:", "refuted   nested_guard:", "decided   owner_write:",
	} {
		if !strings.Contains(output, row) {
			t.Errorf("missing %q in Go proof results:\n%s", row, output)
		}
	}
}
