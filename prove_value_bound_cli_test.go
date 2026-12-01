package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// `oak prove` and the REPL build no zero value of more than 2^24 leaves
// (docs/spec/125-verification.md section 4.3). Found after #1104: the Go
// lowering of a theorem built the value of a sum with the payload of every
// variant, and the interpreter the zero value of any type, leaf by leaf. A
// theorem that makes `Big.Not`, where Big has a variant with a payload of
// 2^64 bytes, held 22 GB after twelve seconds and did not finish; a program
// with a huge global did the same, and so did the REPL at the first
// expression typed after such a declaration. The commands are run in this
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
			// The lowering declines the sum, and the exhaustive rung
			// decides: the interpreter's `Big.Not` carries no payload.
			name: "a variant of a sum with a huge payload",
			src: "Big: type =\n  | Has: " + hugeValue + "\n  | Not\n\n" +
				"empty: (b: Big): u8 = b ?\n  | .Has(cells) => u8(0)\n  | .Not => u8(1)\n\n" +
				"not_is_empty: theorem (x: u8) { empty(Big.Not) + x == x + u8(1) }\n\nmain: (): i32 = 0\n",
			status: 0,
			rows:   []string{"decided   not_is_empty: all 256 cases"},
		},
		{
			// Neither part builds the local: the theorem is open with both
			// reasons, and the theorem beside it is decided.
			name: "a local a theorem reaches",
			src: "probe: (): u8 {\n  a: " + hugeValue + "\n  a[0][0][0][0]\n}\n\n" +
				"zero: theorem (x: u8) { probe() + x == x }\n\nsame: theorem (x: u8) { x + u8(0) == x }\n\nmain: (): i32 = 0\n",
			status: 1,
			rows: []string{
				"open      zero: evaluation failed at x = 0: " + interpreterSays,
				"a value of " + hugeValue + " with more than 16777216 leaves",
				"decided   same: all 256 cases",
			},
		},
		{
			// The global is a name without a value: the theorem that
			// reads it is open with the reason, and the theorem beside it
			// is decided.
			name: "a global a theorem reads",
			src: "big: " + hugeValue + "\n\nreads: theorem (x: u8) { big[0][0][0][0] == u8(0) || x == x }\n\n" +
				"same: theorem (x: u8) { x + u8(0) == x }\n\nmain: (): i32 = 0\n",
			status: 1,
			rows: []string{
				"open      reads: evaluation failed at x = 0: " + interpreterSays,
				"decided   same: all 256 cases",
			},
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

// The REPL evaluates the session's declarations again for each expression.
// It keeps the declaration, evaluates an expression that does not use the
// value, and prints the error for one that does.
func TestREPLBuildsNoValueOverTheBound(t *testing.T) {
	stdout, stderr, status := replSession(t, "a: [4294967297]u8\nu8(1) + u8(2)\nlen(a)\nu8(2) + u8(3)\n")
	const prompt = "🌳> "
	// After the two lines of the greeting. The input that failed has no
	// answer on standard output, so its prompt is in front of the next.
	want := []string{prompt + ": [4294967297]u8", prompt + "3", prompt + prompt + "5", prompt, "Goodbye!"}
	if len(stdout) < 2 || strings.Join(stdout[2:], "\n") != strings.Join(want, "\n") {
		t.Errorf("standard output:\n%s\nwant, after the greeting:\n%s", strings.Join(stdout, "\n"), strings.Join(want, "\n"))
	}
	if said := "the zero value of [4294967297]u8 has more than 16777216 scalar elements, and the interpreter builds no value that large"; strings.Count(stderr, said) != 1 {
		t.Errorf("want %q once on standard error, for `len(a)`:\n%s", said, stderr)
	}
	if status != 1 {
		t.Errorf("the session exits %d, want 1: an input failed", status)
	}
}
