package testrunner

import (
	"bytes"
	"encoding/json"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// The v1 review's reproduction (docs/notes/v1-review-2026-11/testing-infra.md
// F3): a false theorem in a test file beside a passing test. `oak test`
// passed over it without a word, and `--list` did not show it.
const calcSource = `buggy_abs_diff: (a: u32, b: u32): u32 =
  a >= b ? a - b | (b - a > u32(100) ? u32(100) | b - a)
`

const calcTestSource = `import(testing)

buggy_symmetric: theorem (a: u32, b: u32) { buggy_abs_diff(a, b) == buggy_abs_diff(b, a) }

TestSmall: (): () {
  test_check_eq_u32(buggy_abs_diff(u32(3), u32(10)), u32(7), u32(1))
}
`

// runText runs `oak test` with args and returns the exit status and both
// streams as text.
func runText(args ...string) (int, string, string) {
	var stdout, stderr bytes.Buffer
	code := Main(args, &stdout, &stderr)
	return code, stdout.String(), stderr.String()
}

// TestLoadReadsTheTestBuild checks the loader `oak test` and `oak prove`
// share (docs/spec/110-testing.md, "Entry points and discovery"): the test
// files and their theorems are named, and the compilation is the test
// build, in which a test file's theorem resolves the package's functions.
func TestLoadReadsTheTestBuild(t *testing.T) {
	dir := fixture(t, map[string]string{"calc.oak": calcSource, "calc_test.oak": calcTestSource, "notes_test.txt": "not Oak"})
	pkg, err := Load(dir)
	if err != nil {
		t.Fatal(err)
	}
	if pkg.Module || len(pkg.TestFiles) != 1 || pkg.TestFiles[0] != "calc_test.oak" {
		t.Fatalf("bootstrap package: module %v, test files %v", pkg.Module, pkg.TestFiles)
	}
	want := Test{Name: "buggy_symmetric", File: "calc_test.oak", Line: 3, Kind: "theorem"}
	if len(pkg.Theorems) != 1 || pkg.Theorems[0] != want {
		t.Fatalf("theorems %+v, want %+v", pkg.Theorems, want)
	}
	comp, err := pkg.Compilation()
	if err != nil {
		t.Fatal(err)
	}
	if _, err := comp.Check().Get(); err != nil {
		t.Fatalf("the test build does not check: %v", err)
	}

	module := fixture(t, map[string]string{
		"oak.mod":       "module example.com/calc\noak 0.1.0\n",
		"calc.oak":      "package calc\n\n" + calcSource,
		"calc_test.oak": "package calc\n\n" + calcTestSource,
	})
	pkg, err = Load(module)
	if err != nil {
		t.Fatal(err)
	}
	if !pkg.Module || pkg.Name != "calc" || len(pkg.Theorems) != 1 || pkg.Theorems[0].Line != 5 {
		t.Fatalf("module package: %+v", pkg)
	}
	if comp, err = pkg.Compilation(); err != nil {
		t.Fatal(err)
	}
	if _, err := comp.Check().Get(); err != nil {
		t.Fatalf("the module test build does not check: %v", err)
	}

	// Without test files there is nothing of the test build to share, and a
	// directory that breaks the package-clause rule loads but has no build.
	plain, err := Load(fixture(t, map[string]string{"calc.oak": calcSource}))
	if err != nil || len(plain.TestFiles) != 0 || len(plain.Theorems) != 0 {
		t.Fatalf("package without test files: %+v %v", plain, err)
	}
	mixed, err := Load(fixture(t, map[string]string{"a.oak": "package a\n", "a_test.oak": calcTestSource}))
	if err != nil || len(mixed.TestFiles) != 1 {
		t.Fatalf("mixed clauses: %+v %v", mixed, err)
	}
	if _, err := mixed.Compilation(); err == nil || !strings.Contains(err.Error(), "package clause") {
		t.Fatalf("mixed clauses have a test build: %v", err)
	}
	if _, err := Load(fixture(t, map[string]string{"a_test.oak": "holds: theorem (x: u8 {"})); err == nil {
		t.Fatal("a test file that does not parse loaded")
	}
}

// TestListShowsTheoremsOfTestFiles checks `oak test --list`
// (docs/spec/110-testing.md, "Theorems in test files"): a theorem of a test
// file is listed after the tests and marked as one, `--run` narrows the
// listing by name, and `--fuzz` selects tests only.
func TestListShowsTheoremsOfTestFiles(t *testing.T) {
	dir := fixture(t, map[string]string{"calc.oak": calcSource, "calc_test.oak": calcTestSource})
	code, stdout, stderr := runText("--list", dir)
	want := "LIST " + dir + "/TestSmall (0 cases, 0 discarded, seed 1)\n" +
		"LIST " + dir + "/buggy_symmetric (theorem, checked by oak prove)\n"
	if code != 0 || stdout != want || stderr != "" {
		t.Fatalf("--list: exit %d\nstdout:\n%s\nstderr:\n%s\nwant:\n%s", code, stdout, stderr, want)
	}

	code, stdout, stderr = runText("--list", "--json", dir)
	if code != 0 {
		t.Fatalf("--list --json: exit %d: %s", code, stderr)
	}
	var listed []Result
	for _, line := range strings.Split(strings.TrimSpace(stdout), "\n") {
		var r Result
		if err := json.Unmarshal([]byte(line), &r); err != nil {
			t.Fatalf("invalid JSON %q: %v", line, err)
		}
		listed = append(listed, r)
	}
	if len(listed) != 2 || listed[0].Kind != "unit" {
		t.Fatalf("--list --json: %+v", listed)
	}
	theorem := listed[1]
	if theorem.Name != "buggy_symmetric" || theorem.Kind != "theorem" || theorem.Status != "list" || theorem.File != "calc_test.oak" || theorem.Line != 3 || theorem.Package != dir {
		t.Fatalf("theorem record: %+v", theorem)
	}

	if code, stdout, _ = runText("--list", "--run", "^Test", dir); code != 0 || strings.Contains(stdout, "buggy_symmetric") || !strings.Contains(stdout, "TestSmall") {
		t.Fatalf("--run ^Test: exit %d\n%s", code, stdout)
	}
	if code, stdout, _ = runText("--list", "--run", "symmetric", dir); code != 0 || stdout != "LIST "+dir+"/buggy_symmetric (theorem, checked by oak prove)\n" {
		t.Fatalf("--run symmetric: exit %d\n%s", code, stdout)
	}
	if code, stdout, stderr = runText("--list", "--fuzz", "symmetric", dir); code != 2 || stdout != "" || !strings.Contains(stderr, "no matching Oak tests") {
		t.Fatalf("--fuzz selects tests only: exit %d\n%s%s", code, stdout, stderr)
	}
}

// TestTheoremsWithoutTests checks a test file that declares theorems and no
// test: the listing shows them, and a run, which has nothing to execute,
// still fails as before and now says what the file holds.
func TestTheoremsWithoutTests(t *testing.T) {
	dir := fixture(t, map[string]string{"laws_test.oak": "holds: theorem (x: u8) { x == x }\n\nalso: theorem (x: u8) = x <= u8(255)\n"})
	code, stdout, stderr := runText("--list", dir)
	want := "LIST " + dir + "/also (theorem, checked by oak prove)\nLIST " + dir + "/holds (theorem, checked by oak prove)\n"
	if code != 0 || stdout != want {
		t.Fatalf("--list: exit %d\n%s%s", code, stdout, stderr)
	}
	code, stdout, stderr = runText(dir)
	note := "oak test: 2 theorems in test files are not checked by oak test; run: oak prove \"" + dir + "\"\n"
	if code != 2 || stdout != note || !strings.Contains(stderr, "no matching Oak tests") {
		t.Fatalf("run: exit %d\nstdout:\n%s\nstderr:\n%s", code, stdout, stderr)
	}
}

// TestRunNamesTheoremsItDoesNotCheck checks the line that keeps a run from
// passing over a statement nobody checked (docs/spec/110-testing.md,
// "Theorems in test files"): the false theorem of the reproduction does not
// fail `oak test`, which says how many theorems the test files declare and
// which command discharges them. Under --json the line goes to standard
// error, so standard output stays one result per line.
func TestRunNamesTheoremsItDoesNotCheck(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("requires cc")
	}
	dir := fixture(t, map[string]string{"calc.oak": calcSource, "calc_test.oak": calcTestSource})
	note := "oak test: 1 theorem in test files is not checked by oak test; run: oak prove \"" + dir + "\"\n"
	code, stdout, stderr := runText("--timeout", "60s", "--build-timeout", "10m", dir)
	want := "PASS " + dir + "/TestSmall (1 cases, 0 discarded, seed 1)\n" + note
	if code != 0 || stdout != want {
		t.Fatalf("run: exit %d\nstdout:\n%s\nstderr:\n%s\nwant:\n%s", code, stdout, stderr, want)
	}
	code, results, stderr := runCLI(t, dir)
	if code != 0 || len(results) != 1 || results[0].Status != "pass" || stderr != note {
		t.Fatalf("--json: exit %d %+v\nstderr:\n%s", code, results, stderr)
	}
	// A package without theorems in its test files gets no line, and one
	// discovered beside it keeps its own.
	quiet := fixture(t, map[string]string{"a_test.oak": "TestA: (): () {}\n"})
	code, stdout, _ = runText("--timeout", "60s", "--build-timeout", "10m", quiet, filepath.Join(dir, "..."))
	if code != 0 || strings.Count(stdout, "oak test: ") != 1 || !strings.HasSuffix(stdout, note) {
		t.Fatalf("two packages: exit %d\n%s", code, stdout)
	}
}
