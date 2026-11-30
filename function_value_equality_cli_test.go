package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// `==` on two function values is accepted without a rule of the language
// behind it (docs/spec/30-adts-patterns.md section 14.1, "Not settled").
// What the implementation does is compare by identity: a named function
// equals itself and differs from every other function, one with the same
// body included.
//
// This test pins that behavior on the C lane at every optimization level,
// on the native lane and under `oak prove`, so that a change of it is a
// deliberate change of the specification and not a side effect of another
// one. It does not say the behavior is right, and it leaves out the shapes
// where the lanes disagree today: a function literal evaluated twice and
// two accessors of one field.
func TestFunctionValueEqualityIsWhatItWas(t *testing.T) {
	const src = `inc: (n: u32): u32 = n + u32(1)
inc2: (n: u32): u32 = n + u32(1)
same: (f: (u32) -> u32, g: (u32) -> u32): Bool = f == g
fn_eq: theorem (x: u8) { same(inc, inc) }
fn_ne: theorem (x: u8) { !same(inc, inc2) }
main: (): i32 = (same(inc, inc) ? i32(40) | i32(0)) + (same(inc, inc2) ? i32(0) | i32(2))
`
	path := filepath.Join(t.TempDir(), "functions.oak")
	if err := os.WriteFile(path, []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	lanes := [][]string{{"--opt", "0"}, {"--opt", "1"}, {"--opt", "2"}, {"--opt", "3"}}
	if runtime.GOARCH == "arm64" {
		lanes = append(lanes, []string{"--native"})
	}
	for _, lane := range lanes {
		t.Run("build "+strings.Join(lane, " "), func(t *testing.T) {
			binary := filepath.Join(t.TempDir(), "functions")
			args := append(append([]string{"build"}, lane...), "-o", binary, path)
			if code, out := oak(t, args...); code != 0 {
				t.Fatalf("oak %s: exit %d\n%s", strings.Join(args, " "), code, out)
			}
			// 40 for inc == inc, 2 for inc != inc2.
			if code := exitCode(t, exec.CommandContext(t.Context(), binary).Run()); code != 42 {
				t.Fatalf("oak %s: the program exits %d, want 42", strings.Join(args, " "), code)
			}
		})
	}
	t.Run("prove", func(t *testing.T) {
		code, out := oak(t, "prove", path)
		if code != 0 {
			t.Fatalf("oak prove: exit %d\n%s", code, out)
		}
		for _, want := range []string{"decided   fn_eq:", "decided   fn_ne:"} {
			if !strings.Contains(out, want) {
				t.Errorf("oak prove: missing %q:\n%s", want, out)
			}
		}
	})
}
