package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

const selfLeanLaw = "safe_div: theorem (a: u32, b: u32) { !(a < b) || a + (b-a)/u32(3) < b }\n"

// Exercise the real two extractors, the real self solver, and the public
// evidence/totality check. A disproved sibling can have a local Lean error.
func TestSelfLeanKernelVerdicts(t *testing.T) {
	lean := leanBinary(t)
	for _, test := range []struct {
		cross, extra, summary string
		code                  int
	}{
		{"none", "", "1 proved", 0},
		{"go", "identity: theorem (x: u8) { x == x }\ncounter: theorem (x: u8) { x != x }\n", "1 decided, 1 proved, 1 refuted", 1},
	} {
		t.Run(test.cross, func(t *testing.T) {
			dir := t.TempDir()
			path := filepath.Join(dir, "laws.oak")
			if err := os.WriteFile(path, []byte(selfLeanLaw+test.extra), 0600); err != nil {
				t.Fatal(err)
			}
			code, out := oak(t, "prove", "--solver", "self", "--cross", test.cross, "--lean", filepath.Join(dir, "Laws.lean"), "--check", "--lean-binary", lean, path)
			if code != test.code || !strings.Contains(out, "proved    safe_div: by Lean, from the projection\n") || !strings.Contains(out, "oak prove: "+test.summary+"\n") || strings.Contains(out, "open      safe_div") {
				t.Fatalf("exit %d:\n%s", code, out)
			}
			if test.cross == "go" {
				for _, expected := range []string{"decided   identity: all 256 cases", "refuted   counter: counterexample x = 0", "the Go ladder agrees on 3 of 3 rows", "the Lean projection agrees with the Go extractor"} {
					if !strings.Contains(out, expected) {
						t.Errorf("missing %q in %s", expected, out)
					}
				}
			} else if strings.Contains(out, "the Go ladder") {
				t.Errorf("unexpected Go decision comparison: %s", out)
			}
		})
	}
}

func TestSelfLeanEvidenceRequired(t *testing.T) {
	dir := t.TempDir()
	path, projection := filepath.Join(dir, "laws.oak"), filepath.Join(dir, "Laws.lean")
	// The refuted and already decided rows have no axiom queries.
	source := selfLeanLaw + "identity: theorem () = true\ncounter: theorem () = false\n"
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	binary, snapshot := filepath.Join(dir, "lean"), filepath.Join(dir, "stdin")
	t.Setenv("OAK_TEST_LEAN_INPUT", snapshot)
	spy := "#!/bin/sh\n[ \"$1\" = --json ] && [ \"$2\" = --stdin ] && [ -f \"$3\" ] || exit 5\ncat > \"$OAK_TEST_LEAN_INPUT\"\n"
	if err := os.WriteFile(binary, []byte(spy), 0700); err != nil {
		t.Fatal(err)
	}
	flags := []string{"prove", "--solver", "self", "--cross", "none", "--lean", projection, "--lean-binary", binary}
	run := func(extra ...string) (int, string) {
		args := append([]string(nil), flags...)
		args = append(args, extra...)
		return oak(t, append(args, path)...)
	}
	code, original := run()
	if _, err := os.Stat(snapshot); !os.IsNotExist(err) || code != 1 || !strings.Contains(original, "1 decided, 1 open, 1 refuted") {
		t.Fatalf("without --check: exit %d, probe %v: %s", code, err, original)
	}
	code, out := run("--check")
	if code != 1 || !strings.Contains(out, "the kernel gave no axiom report for Oak.Theorems.safe_div_holds") || strings.Contains(out, "proved    ") {
		t.Fatalf("without evidence: exit %d: %s", code, out)
	}
	input, err := os.ReadFile(snapshot)
	if err != nil {
		t.Fatal(err)
	}
	file, err := os.ReadFile(projection)
	if err != nil {
		t.Fatal(err)
	}
	if string(input) != string(file)+"\n#print axioms Oak.Theorems.safe_div_holds\n" {
		t.Fatalf("Lean received another projection or probed another row: %s", input)
	}
	if err := os.WriteFile(binary, []byte("#!/bin/sh\necho 'test Lean failure' >&2\nexit 4\n"), 0700); err != nil {
		t.Fatal(err)
	}
	if code, out := run("--check"); code != 2 || !strings.Contains(out, "test Lean failure") {
		t.Fatalf("broken Lean: exit %d: %s", code, out)
	}
	if err := os.Remove(binary); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, []byte("identity: theorem () = true\n"), 0600); err != nil {
		t.Fatal(err)
	}
	// Explicit --check invokes the selected binary even on a decided-only file.
	if code, out := run("--check"); code != 2 || !strings.Contains(out, binary) {
		t.Fatalf("missing Lean: exit %d: %s", code, out)
	}
}

// Parser declines are printed before the proof table and remain open.
// Advisories stay visible, and multiline paths after the table are inert.
func TestSelfLeanShellTranscript(t *testing.T) {
	text := "open      skipped: outside the Oak parser's subset (reason 282)\n" +
		"refuted   P: guards of tick from A: lines 2 and 3 can both fire\n" +
		"open      law: unsupported\n" +
		"oak prove: 1 open, 1 refuted\noak prove: wrote a\nopen      path: component\n"
	shell, err := parseSelfOutput(text)
	if err != nil || !shell.skipped || len(shell.results) != 2 || !shell.results[0].Advisory || shell.results[0].Name != "P: guards of tick from A" || shell.results[1].Name != "law" {
		t.Fatalf("unexpected transcript: %+v, %v", shell, err)
	}
	if _, err := parseSelfOutput("open      a: missing sibling\noak prove: 2 open\n"); err == nil {
		t.Fatal("accepted incomplete shell output")
	}
}

// The raw cross-check permits a shell NaN stand-down and a Go refutation.
// A successful dependency report must not erase that independent falsifier.
func TestSelfLeanKeepsIndependentRefutation(t *testing.T) {
	comp := compiler.New().WithSource("law.oak", selfLeanLaw)
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	projection, _, err := leanProjection(comp, []string{"safe_div"})
	if err != nil {
		t.Fatal(err)
	}
	path := filepath.Join(t.TempDir(), "Laws.lean")
	if err := os.WriteFile(path, []byte(projection), 0600); err != nil {
		t.Fatal(err)
	}
	text := "open      safe_div: " + selfNaNStoodDown + "\noak prove: 1 open\n"
	shell, err := parseSelfOutput(text)
	if err != nil {
		t.Fatal(err)
	}
	got, settled, err := shell.checkWithLean(model, leanBinary(t), path, projection, map[string]bool{"safe_div": true})
	if err != nil || settled || got != text {
		t.Fatalf("refutation lost: settled %v, %v: %s", settled, err, got)
	}
}
