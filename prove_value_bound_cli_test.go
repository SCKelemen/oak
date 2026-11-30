package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The interpreter builds no zero value of more than 2^24 leaves
// (docs/spec/125-verification.md section 4.3). Found after #1104: it built
// the zero value of any type, leaf by leaf, so `oak prove` on a program
// with a global of 2^60 bytes held 15.9 GB after 49 seconds, and the REPL
// did the same for a declaration typed at it. The commands are run in this
// process, so a value that were built would be built here.

const hugeValue = "[65536][65536][65536][65536]u8"

func TestProveBuildsNoValueOverTheBound(t *testing.T) {
	interpreterSays := "the zero value of " + hugeValue + " has more than 16777216 scalar elements, and the interpreter builds no value that large"
	for _, tt := range []struct {
		name, src string
		status    int
		rows      []string
	}{
		{
			// The program does not load in the interpreter, and the
			// command says why.
			name:   "a global",
			src:    "big: " + hugeValue + "\n\nsame: theorem (x: u8) { x + u8(0) == x }\n\nmain: (): i32 = 0\n",
			status: 2,
			rows:   []string{"loading the program in the interpreter: " + interpreterSays},
		},
	} {
		for _, solver := range []string{"go", "oak"} {
			t.Run(tt.name+"/--solver "+solver, func(t *testing.T) {
				path := filepath.Join(t.TempDir(), "main.oak")
				if err := os.WriteFile(path, []byte(tt.src), 0o600); err != nil {
					t.Fatal(err)
				}
				code, out := oak(t, "prove", "--solver", solver, "--timeout", "2m", path)
				if code != tt.status {
					t.Fatalf("oak prove --solver %s: exit %d, want %d\n%s", solver, code, tt.status, out)
				}
				for _, row := range tt.rows {
					if !strings.Contains(out, row) {
						t.Errorf("oak prove --solver %s: want %q in\n%s", solver, row, out)
					}
				}
			})
		}
	}
}

// The REPL prints the error where a declaration would build such a value,
// and goes on to the next line.
func TestREPLBuildsNoValueOverTheBound(t *testing.T) {
	stdout, stderr, status := replSession(t, "a: [4294967297]u8\nlen(a)\n")
	if want := "the zero value of [4294967297]u8 has more than 16777216 scalar elements, and the interpreter builds no value that large"; !strings.Contains(strings.Join(stdout, "\n")+stderr, want) {
		t.Fatalf("the session must print %q\nstdout: %q\nstderr: %s", want, stdout, stderr)
	}
	if status != 1 {
		t.Fatalf("the session exits %d, want 1: an input failed", status)
	}
}
