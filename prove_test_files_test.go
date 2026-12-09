package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// The v1 review's reproduction (docs/notes/v1-review-2026-11/testing-infra.md
// F3, work item TI-03): a false theorem in a test file beside a passing
// test. `oak prove .` printed `no theorems` and exited 0, and `oak test
// --list` did not show the theorem.
const (
	calcSource = `buggy_abs_diff: (a: u32, b: u32): u32 =
  a >= b ? a - b | (b - a > u32(100) ? u32(100) | b - a)
`
	calcTestSource = `import(testing)

buggy_symmetric: theorem (a: u32, b: u32) { buggy_abs_diff(a, b) == buggy_abs_diff(b, a) }

TestSmall: (): () {
  test_check_eq_u32(buggy_abs_diff(u32(3), u32(10)), u32(7), u32(1))
}
`
)

// TestProveChecksTheoremsInTestFiles checks that `oak prove <dir>`
// discharges the theorems a package's test files declare
// (docs/spec/125-verification.md section 4.2): the false one is refuted and
// fails the run under the default solver and the Go ladder alike, and the
// corrected package is decided.
func TestProveChecksTheoremsInTestFiles(t *testing.T) {
	dir := writeTree(t, map[string]string{"calc.oak": calcSource, "calc_test.oak": calcTestSource})
	for _, args := range [][]string{{"prove", dir}, {"prove", "--solver", "go", dir}} {
		code, out := oak(t, args...)
		if code != 1 || !strings.Contains(out, "refuted   buggy_symmetric: counterexample") || !strings.Contains(out, "oak prove: 1 refuted") {
			t.Fatalf("oak %s: exit %d, want 1 with the theorem refuted:\n%s", strings.Join(args, " "), code, out)
		}
	}
	fixed := writeTree(t, map[string]string{
		"calc.oak":      "abs_diff: (a: u32, b: u32): u32 =\n  a >= b ? a - b | b - a\n",
		"calc_test.oak": "import(testing)\n\nsymmetric: theorem (a: u32, b: u32) { abs_diff(a, b) == abs_diff(b, a) }\n\nTestSmall: (): () {\n  test_check_eq_u32(abs_diff(u32(3), u32(10)), u32(7), u32(1))\n}\n",
	})
	code, out := oak(t, "prove", "--solver", "go", fixed)
	if code != 0 || !strings.Contains(out, "decided   symmetric: at the bit level") || !strings.Contains(out, "oak prove: 1 decided") {
		t.Fatalf("corrected package: exit %d, want 0 with the theorem decided:\n%s", code, out)
	}
	// A directory without test files loads as it always has.
	plain := writeTree(t, map[string]string{"calc.oak": calcSource})
	if code, out := oak(t, "prove", "--solver", "go", plain); code != 0 || !strings.Contains(out, "oak prove: no theorems") {
		t.Fatalf("package without test files: exit %d:\n%s", code, out)
	}
}

// TestListShowsTheoremsInTestFiles checks the same package under `oak test
// --list` (docs/spec/110-testing.md, "Theorems in test files"): the theorem
// is listed after the test and marked as one.
func TestListShowsTheoremsInTestFiles(t *testing.T) {
	dir := writeTree(t, map[string]string{"calc.oak": calcSource, "calc_test.oak": calcTestSource})
	code, out := oak(t, "test", "--list", dir)
	want := "LIST " + dir + "/TestSmall (0 cases, 0 discarded, seed 1)\n" +
		"LIST " + dir + "/buggy_symmetric (theorem, checked by oak prove)\n"
	if code != 0 || out != want {
		t.Fatalf("oak test --list: exit %d\n%s\nwant:\n%s", code, out, want)
	}
}

// TestProveTestFileTheoremsReachThePackageNotTheHost checks what a theorem
// in a test file may name (docs/spec/125-verification.md section 4.2): the
// package's private functions and the helpers of the test files evaluate
// like any function, and whatever needs the test host — a failing
// test_check, a rejected test_assume, a classification — leaves the row
// open with the reason. No such row is decided, by enumeration or at the
// bit level, under either solver.
func TestProveTestFileTheoremsReachThePackageNotTheHost(t *testing.T) {
	dir := writeTree(t, map[string]string{
		"lib.oak": "secret: (x: u8): u8 = x ^ u8(90)\n\ndouble: (x: u8): u16 = u16(x) + u16(x)\n",
		"lib_test.oak": `import(testing)

private_involution: theorem (x: u8) { secret(secret(x)) == x }

within: (value: u16, bound: u16): Bool = value <= bound

helper_bound: theorem (x: u8) { within(double(x), u16(510)) }

check_holds: theorem (x: u8) {
  test_check(double(x) <= u16(510), u32(1))
  true
}

tape_reads: theorem (x: u8) {
  state: [1]TestChoices
  choices: [*]TestChoices = span(&state)
  bytes: [1]u8
  bytes[0] = x
  data: []u8 = view(&bytes)
  test_byte(choices, data) == x
}

check_fails: theorem (x: u8) {
  test_check(x < u8(200), u32(2))
  true
}

assumes: theorem (x: u8) {
  test_assume(x < u8(10))
  x < u8(10)
}

classifies: theorem (x: u8) {
  testing_classify(u32(7))
  x == x
}

wide_check: theorem (a: u32) {
  test_check(a < u32(5), u32(9))
  true
}

wide_assumes: theorem (a: u32) {
  test_assume(a < u32(5))
  a < u32(5)
}

TestDouble: (): () {
  test_check(double(u8(2)) == u16(4), u32(3))
}
`,
	})
	for _, solver := range []string{"go", "oak"} {
		code, out := oak(t, "prove", "--solver", solver, dir)
		if code != 1 {
			t.Fatalf("--solver %s: exit %d, want 1 (open rows):\n%s", solver, code, out)
		}
		for _, want := range []string{
			"decided   private_involution: all 256 cases",
			"decided   helper_bound: all 256 cases",
			"decided   check_holds: all 256 cases",
			"decided   tape_reads: all 256 cases",
			"open      check_fails: evaluation failed at x = 200: extern bindings require the native backend",
			"open      assumes: evaluation failed at x = 10: extern bindings require the native backend",
			"open      classifies: evaluation failed at x = 0: extern bindings require the native backend",
			"open      wide_check: ",
			"a call to testing_fail_host (a method, generic, foreign, or definition-less function)",
			"open      wide_assumes: ",
			"a call to testing_discard (a method, generic, foreign, or definition-less function)",
			"oak prove: 4 decided, 5 open",
		} {
			if !strings.Contains(out, want) {
				t.Errorf("--solver %s: output lacks %q:\n%s", solver, want, out)
			}
		}
	}
}

// TestProveModulePackageTestFiles checks a module package: its test files
// join it through the module loader, as under `oak test`, so a theorem
// there names the package's private functions and what the package
// imports, and a package of test files alone is proved too (it was
// refused for containing no .oak files).
func TestProveModulePackageTestFiles(t *testing.T) {
	root := writeTree(t, map[string]string{
		"oak.mod":                "module example.com/shapes\noak 0.1.0\n",
		"geometry/area.oak":      "package geometry\n\npub area: (w: u8, h: u8): u16 = u16(w) * u16(h)\n\nhalf: (x: u16): u16 = x / u16(2)\n",
		"geometry/area_test.oak": "package geometry\n\nimport(testing)\n\nhalf_bounded: theorem (w: u8, h: u8) { half(area(w, h)) <= area(w, h) }\n\nTestArea: (): () {\n  test_check(area(u8(3), u8(4)) == u16(12), u32(1))\n}\n",
		"shapes/shapes.oak":      "package shapes\n\nimport(\"example.com/shapes/geometry\")\n\npub square: (side: u8): u16 = geometry.area(side, side)\n",
		"shapes/shapes_test.oak": "package shapes\n\nimport(testing)\n\nsquare_positive: theorem (side: u8) { square(side) > u16(0) }\n\nTestSquare: (): () {\n  test_check(square(u8(3)) == u16(9), u32(1))\n}\n",
		"laws/laws_test.oak":     "package laws\n\nimport(\"example.com/shapes/geometry\")\n\narea_zero: theorem (w: u8) { geometry.area(w, u8(0)) == u16(0) }\n",
	})
	for _, c := range []struct {
		dir  string
		code int
		want string
	}{
		{"geometry", 0, "decided   half_bounded: all 65536 cases"},
		{"shapes", 1, "refuted   square_positive: counterexample side = 0"},
		{"laws", 0, "decided   area_zero: all 256 cases"},
	} {
		code, out := oak(t, "prove", "--solver", "go", filepath.Join(root, c.dir))
		if code != c.code || !strings.Contains(out, c.want) {
			t.Errorf("%s: exit %d, want %d with %q:\n%s", c.dir, code, c.code, c.want, out)
		}
	}
}

// TestProveWitnessLeavesTestFileTheoremsToTheDecider checks --witness on a
// package with test files (docs/spec/125-verification.md section 4.2): the
// test build links only under `oak test`, so the driver is compiled from
// the package without its test files. The theorem the package declares is
// witnessed as before; the one a test file declares keeps the decider's
// verdict and is counted in the line that names what the witness left out.
func TestProveWitnessLeavesTestFileTheoremsToTheDecider(t *testing.T) {
	dir := writeTree(t, map[string]string{
		"lib.oak":      "double: (x: u8): u16 = u16(x) + u16(x)\n\nplain_bound: theorem (x: u8) { double(x) <= u16(510) }\n\nmain: (): i32 = 0\n",
		"lib_test.oak": "import(testing)\n\ntest_bound: theorem (x: u8) { double(x) >= u16(x) }\n\nTestDouble: (): () {\n  test_check(double(u8(2)) == u16(4), u32(1))\n}\n",
	})
	code, out := oak(t, "prove", "--solver", "go", "--witness", dir)
	if code != 0 {
		t.Fatalf("exit %d, want 0:\n%s", code, out)
	}
	for _, want := range []string{
		"decided   plain_bound: all 256 cases; witnessed in the compiled program\n",
		"decided   test_bound: all 256 cases\n",
		"oak prove: witness left to the interpreter: decided rows of test-file theorems: 1 (the test build links only under oak test)\n",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("output lacks %q:\n%s", want, out)
		}
	}
}

// proofDeclaration matches a top-level theorem or invariant declaration.
var proofDeclaration = regexp.MustCompile(`(?m)^[A-Za-z_][A-Za-z_0-9]*: (?:theorem|invariant)\b`)

// TestProveExamplesTestingReportsItsTheorems checks the shipped package the
// review counted (18 declarations in four test files, checked by no tool):
// `oak test --list` shows every declaration the test files make, and `oak
// prove` has a row for each. None is refuted. The protocol invariants leave
// rows open at the default budget
// (docs/notes/v1-review-2026-11/examples-corpus-health.md F12), so the test
// asks for a row per declaration and no refutation, not for exit status 0.
func TestProveExamplesTestingReportsItsTheorems(t *testing.T) {
	dir := filepath.Join("examples", "testing")
	files, err := filepath.Glob(filepath.Join(dir, "*_test.oak"))
	if err != nil {
		t.Fatal(err)
	}
	declared := 0
	for _, file := range files {
		text, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		declared += len(proofDeclaration.FindAll(text, -1))
	}
	if declared == 0 {
		t.Fatal("examples/testing declares no theorem or invariant in a test file: the test checks nothing")
	}
	code, out := oak(t, "test", "--list", "--json", dir)
	if code != 0 {
		t.Fatalf("oak test --list: exit %d:\n%s", code, out)
	}
	var theorems []string
	for _, line := range strings.Split(strings.TrimSpace(out), "\n") {
		var record struct{ Name, Kind string }
		if err := json.Unmarshal([]byte(line), &record); err != nil {
			t.Fatalf("invalid JSON %q: %v", line, err)
		}
		if record.Kind == "theorem" || record.Kind == "invariant" {
			theorems = append(theorems, record.Name)
		}
	}
	if len(theorems) != declared {
		t.Fatalf("oak test --list shows %d declarations, the test files declare %d:\n%s", len(theorems), declared, strings.Join(theorems, "\n"))
	}
	code, out = oak(t, "prove", "--solver", "go", dir)
	if code == 2 {
		t.Fatalf("oak prove: exit 2:\n%s", out)
	}
	rows := map[string]string{}
	for _, line := range strings.Split(out, "\n") {
		if status, rest, found := strings.Cut(line, " "); found {
			if name, _, isRow := strings.Cut(strings.TrimSpace(rest), ": "); isRow {
				rows[name] = status
			}
		}
	}
	for _, name := range theorems {
		switch rows[name] {
		case "decided", "open":
		case "":
			t.Errorf("oak prove has no row for %s", name)
		default:
			t.Errorf("%s is %s", name, rows[name])
		}
	}
	t.Logf("oak prove examples/testing: %d declarations of the test files have a row (exit %d)", len(theorems), code)
}
