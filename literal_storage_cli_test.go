package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// literalSpanProgram stores through a copy of a span over a list literal
// and reads the element back through the binding. `stored` is what the
// program does; `copied` is what an interpreter that copies the literal at
// the call computes.
const literalSpanProgram = `put: (s: [*]u8) {
  s[1] = u8(9)
}

f: (): u8 {
  t: [*]u8 = [1, 2, 3]
  put(t)
  t[1]
}

copied: theorem () { f() == u8(2) }

stored: theorem () { f() == u8(9) }

main: (): i32 {
  i32_bits_u32(u32(f()))
}
`

// TestProveDecidesWhatTheBuildOfALiteralSpanGives runs the program on the
// command line as a user does: built and run, and proved in every solver
// mode. A span over a list literal selects storage of the literal's own
// (docs/spec/10-syntax.md section 2c), so the built program returns 9. The
// exhaustive rung is the interpreter, which copied the literal at the call:
// on the default path, with --solver go and with --solver sat, `oak prove`
// decided `copied` and refuted `stored`, a settled theorem that is false of
// the built program (docs/notes/library-language-requests-2026-11.md,
// D37). The Oak lowering declines the program, so nothing cross-checked the
// verdict; whatever that mode says, it never settles `copied` and never
// refutes `stored`.
func TestProveDecidesWhatTheBuildOfALiteralSpanGives(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler")
	}
	dir := t.TempDir()
	file := filepath.Join(dir, "passed.oak")
	if err := os.WriteFile(file, []byte(literalSpanProgram), 0o644); err != nil {
		t.Fatal(err)
	}
	built := filepath.Join(dir, "passed")
	if status, output := oak(t, "build", "-o", built, file); status != 0 {
		t.Fatalf("oak build: exit status %d\n%s", status, output)
	}
	if status := exitCode(t, exec.Command(built).Run()); status != 9 {
		t.Fatalf("the built program exits %d, want 9", status)
	}
	for _, mode := range [][]string{nil, {"--solver", "go"}, {"--solver", "sat", "--cross", "none"}, {"--solver", "self", "--cross", "none"}} {
		_, text := oak(t, append(append([]string{"prove"}, mode...), file)...)
		rows := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				rows[strings.TrimSuffix(fields[1], ":")] = fields[0]
			}
		}
		// The Oak lowering leaves the program to no one, and may come to
		// lower it; the three modes that end in the interpreter settle it.
		lowered := len(mode) > 1 && mode[1] == "self"
		switch {
		case rows["copied"] == "decided" || rows["copied"] == "proved":
			t.Errorf("%v: copied is %s, and the built program returns 9", mode, rows["copied"])
		case rows["stored"] == "refuted":
			t.Errorf("%v: stored is refuted, and the built program returns 9", mode)
		case !lowered && (rows["copied"] != "refuted" || rows["stored"] != "decided"):
			t.Errorf("%v: copied is %q and stored is %q, want refuted and decided", mode, rows["copied"], rows["stored"])
		}
		if t.Failed() {
			t.Fatalf("%v:\n%s", mode, text)
		}
	}
}
