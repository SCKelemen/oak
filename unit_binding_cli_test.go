package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A binding of `()` has a meaning that the interpreter runs and no storage
// on a compiled lane (docs/spec/90-backend.md §5b). `oak vet` accepted such
// a program, and `oak build` then passed `void x`, or an `i32` initialized
// from a call that returns nothing, to the C compiler. The checker refuses
// the binding for a compilation that generates code and for `oak vet`:
// every one of those commands prints the same rejection, by the values
// phase, before any backend runs. `oak prove` generates no code and still
// accepts the program.
func TestUnitBindingIsReportedByVetAsByBuild(t *testing.T) {
	const bump = `calls: i32 = 0

bump: (): () {
  calls = calls + 1
}

`
	for _, tc := range []struct{ name, source, want string }{
		{"inferred", bump + `main: (): i32 {
  x := bump()
  calls
}
`, "error[OAK-C0302]: 8:3: variable x: no compiled lane stores a binding of type (): unit has one value and no storage (docs/spec/90-backend.md section 5b)\n  = help: write the expression alone, without a binding\n"},
		{"annotated", bump + `main: (): i32 {
  x: () = bump()
  calls
}
`, "error[OAK-C0302]: 8:3: variable x: no compiled lane stores a binding of type (): unit has one value and no storage (docs/spec/90-backend.md section 5b)\n  = help: write the expression alone, without a binding\n"},
		{"array", bump + `main: (): i32 {
  xs := [bump(), bump()]
  calls
}
`, "error[OAK-C0302]: 8:3: variable xs: no compiled lane stores a binding of type [](): unit has one value and no storage (docs/spec/90-backend.md section 5b)\n  = help: write the expression alone, without a binding\n"},
		{"global", `g: ()

main: (): i32 {
  0
}
`, "error[OAK-C0302]: 1:1: variable g: no compiled lane stores a binding of type (): unit has one value and no storage (docs/spec/90-backend.md section 5b)\n  = help: remove the binding: it holds nothing; a function names its result after the parameter list: `g: (): () { ... }`\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			file := filepath.Join(writeTree(t, map[string]string{"unit.oak": tc.source}), "unit.oak")
			out := t.TempDir()
			written := []string{filepath.Join(out, "program"), filepath.Join(out, "program.c"), filepath.Join(out, "native")}
			var first string
			for _, command := range []struct {
				name string
				args []string
			}{
				{"vet", []string{"vet", file}},
				{"build", []string{"build", "-o", written[0], file}},
				{"build --emit-c", []string{"build", "--emit-c", "-o", written[1], file}},
				{"build --native", []string{"build", "--native", "-o", written[2], file}},
				{"run", []string{"run", file}},
			} {
				status, log := oak(t, command.args...)
				if status != 1 || !strings.HasPrefix(log, "values failed:\n") || strings.Count(log, "error[") != 1 || !strings.Contains(log, placed(tc.want, file)) {
					t.Fatalf("oak %s: exit %d, want 1 and a rejection by the values phase with exactly %q:\n%s", command.name, status, placed(tc.want, file), log)
				}
				// No backend ran.
				for _, raw := range []string{"codegen:", "program.c", "C compilation", "native backend", "Built "} {
					if strings.Contains(log, raw) {
						t.Errorf("oak %s: a backend ran (%q):\n%s", command.name, raw, log)
					}
				}
				// Every command prints the same lines.
				if first == "" {
					first = log
				} else if log != first {
					t.Errorf("oak %s prints\n%s\nand oak vet prints\n%s", command.name, log, first)
				}
			}
			for _, leftover := range written {
				if _, err := os.Stat(leftover); err == nil {
					t.Errorf("%s was written by a refused build", leftover)
				}
			}
			if status, log := oak(t, "prove", file); status != 0 || strings.Contains(log, "error[") {
				t.Errorf("oak prove: exit %d, want the program accepted:\n%s", status, log)
			}
		})
	}
}

// `main: ()` is a variable of type `()`, and how `main: () { ... }` begins.
// The commands that link an executable answer with the entry point's
// diagnostic, which spells the function (docs/spec/90-backend.md §3a), and
// not with the restriction on a unit binding. `oak vet` and emitted C need
// no entry point (TestEntryPointNotRequiredByCommandsWithoutAnExecutable):
// they accepted the file, and the emitted C declared a `void`. They report
// the binding now, with the same advice.
func TestUnitVariableNamedMainIsReportedByTheEntryPoint(t *testing.T) {
	file := filepath.Join(writeTree(t, map[string]string{"unit.oak": "main: ()\n"}), "unit.oak")
	out := t.TempDir()
	written := []string{filepath.Join(out, "program"), filepath.Join(out, "native"), filepath.Join(out, "program.c")}
	entry := "entry failed:\nerror[OAK-C0201]: " + file + ":1:1: an executable starts at a function named main, and main is a variable here\n  = help: `main: () { ... }` declares a variable of type `()`; a function names its result after the parameter list: `main: (): () { ... }`\n"
	binding := "values failed:\nerror[OAK-C0302]: 1:1: variable main: no compiled lane stores a binding of type (): unit has one value and no storage (docs/spec/90-backend.md section 5b)\n  = help: remove the binding: it holds nothing; a function names its result after the parameter list: `main: (): () { ... }`\n"
	for _, command := range []struct {
		name string
		args []string
		want string
	}{
		{"build", []string{"build", "-o", written[0], file}, entry},
		{"build --native", []string{"build", "--native", "-o", written[1], file}, entry},
		{"run", []string{"run", file}, entry},
		{"vet", []string{"vet", file}, binding},
		{"build --emit-c", []string{"build", "--emit-c", "-o", written[2], file}, binding},
	} {
		t.Run(command.name, func(t *testing.T) {
			status, log := oak(t, command.args...)
			if status != 1 || strings.Count(log, "error[") != 1 || !strings.HasPrefix(log, placed(command.want, file)) {
				t.Fatalf("exit %d, want 1 and exactly\n%s\ngot\n%s", status, placed(command.want, file), log)
			}
			for _, raw := range []string{"codegen:", "C compilation", "native backend", "Built "} {
				if strings.Contains(log, raw) {
					t.Errorf("a backend ran (%q):\n%s", raw, log)
				}
			}
		})
	}
	for _, leftover := range written {
		if _, err := os.Stat(leftover); err == nil {
			t.Errorf("%s was written by a refused build", leftover)
		}
	}
}
