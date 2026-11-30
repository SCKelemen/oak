package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/repl"
	oaktarget "github.com/SCKelemen/oak/target"
)

// The largest value of the host target's `int`: every command below is held
// to the data model `oak build` uses when it names no target
// (docs/spec/90-backend.md §2a).
func lastHostInt() (value uint64, bits int) {
	bits, _ = oaktarget.Host().DataModel()
	return uint64(1)<<(bits-1) - 1, bits
}

// `oak prove` decides a theorem at the width the program is built with. An
// integer without a type from its context is an `int`; at the largest `int`,
// `x + 1` wraps and `x + 1 > x` is false in the built program. The prover
// checked the file with a 64-bit `int` and reported `decided no_wrap: all 1
// cases` (the review's type-system finding F3).
func TestProveDecidesIntAtTheBuildWidth(t *testing.T) {
	last, bits := lastHostInt()
	src := fmt.Sprintf(`no_wrap: theorem () {
  x := %[1]d
  x + 1 > x
}
no_wrap_literal: theorem () = %[1]d + 1 > %[1]d
main: (): i32 = {
  x := %[1]d
  x + 1 > x ? 0 | 7
}
`, last)
	path := filepath.Join(t.TempDir(), "intw2.oak")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	// The default solver and the Go ladder share the exhaustive rung.
	for _, solver := range []string{"oak", "go"} {
		code, out := oak(t, "prove", "--solver", solver, path)
		if code != 1 || strings.Contains(out, "decided") {
			t.Fatalf("--solver %s: exit %d; a theorem that is false at a %d-bit int must not be decided:\n%s", solver, code, bits, out)
		}
		for _, want := range []string{"refuted   no_wrap:", "refuted   no_wrap_literal:", "oak prove: 2 refuted"} {
			if !strings.Contains(out, want) {
				t.Errorf("--solver %s: output lacks %q:\n%s", solver, want, out)
			}
		}
	}
}

// Every command that checks, evaluates or documents a program gives a
// literal the verdict `oak build` gives it: the largest `int` is accepted
// and the next value is rejected with OAK-T1501. Before the commands shared
// the build's data model, oak vet, oak prove, oak doc, oak mod api, the
// single-file mode and the REPL accepted both.
func TestCommandsShareTheBuildDataModel(t *testing.T) {
	// oak build and oak run take their target from the environment when no
	// flag names one; the host is what the other commands are held to.
	t.Setenv("OAKOS", "")
	t.Setenv("OAKARCH", "")
	last, bits := lastHostInt()
	program := func(value uint64) string {
		return fmt.Sprintf("pub limit: (): int = {\n  x: int = %d\n  x\n}\nmain: (): i32 = 0\n", value)
	}
	cli := func(args func(dir, file string) []string) func(*testing.T, string, string, uint64) (bool, string) {
		return func(t *testing.T, dir, file string, _ uint64) (bool, string) {
			code, out := oak(t, args(dir, file)...)
			return code == 0, out
		}
	}
	commands := []struct {
		name string
		// rejectsOnly marks a command that goes on to compile the emitted
		// C, which has no `int` yet (the review's type-system finding F4):
		// only its rejection is the checker's verdict.
		rejectsOnly bool
		accepts     func(t *testing.T, dir, file string, value uint64) (bool, string)
	}{
		{"build", false, cli(func(dir, file string) []string {
			return []string{"build", "--emit-c", "-o", filepath.Join(dir, "out.c"), file}
		})},
		{"run", true, cli(func(_, file string) []string { return []string{"run", file} })},
		{"vet", false, cli(func(_, file string) []string { return []string{"vet", file} })},
		{"prove", false, cli(func(_, file string) []string { return []string{"prove", file} })},
		{"doc", false, cli(func(dir, _ string) []string { return []string{"doc", "--package", "limits", dir} })},
		{"mod api", false, cli(func(_, file string) []string { return []string{"mod", "api", "--package", "limits", file} })},
		{"single file", false, cli(func(_, file string) []string { return []string{file} })},
		{"repl", false, func(t *testing.T, dir, _ string, value uint64) (bool, string) {
			if _, err := repl.NewSession(dir).Submit(fmt.Sprintf("x: int = %d", value)); err != nil {
				return false, err.Error()
			}
			return true, ""
		}},
	}
	for _, command := range commands {
		t.Run(command.name, func(t *testing.T) {
			for _, value := range []uint64{last, last + 1} {
				if value == last && command.rejectsOnly {
					continue
				}
				dir := t.TempDir()
				file := filepath.Join(dir, "limits.oak")
				if err := os.WriteFile(file, []byte(program(value)), 0o644); err != nil {
					t.Fatal(err)
				}
				accepted, out := command.accepts(t, dir, file, value)
				switch {
				case value == last && !accepted:
					t.Errorf("%d, the largest %d-bit int, was rejected:\n%s", value, bits, out)
				case value != last && (accepted || !strings.Contains(out, "OAK-T1501") || !strings.Contains(out, "does not fit in type int")):
					t.Errorf("%d does not fit a %d-bit int and oak build rejects it; accepted=%v:\n%s", value, bits, accepted, out)
				}
			}
		})
	}
}
