package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A binding of `()` and a binding of an anonymous record shape are the two
// bindings the C backend has no storage for (docs/spec/90-backend.md §6a).
// `oak vet` accepted such a program, and `oak build` then passed `void x`,
// or an `i32` with a brace initializer, to the C compiler. The check runs
// before any backend: `oak vet` and every command that builds through the
// C backend print the same one diagnostic, at the binding's name, and
// `oak prove`, which generates no code, still accepts the program.
func TestBindingWithoutStorageIsReportedByVetAsByBuild(t *testing.T) {
	for _, tc := range []struct{ name, source, want string }{
		{"unit", `calls: i32 = 0

bump: (): () {
  calls = calls + 1
}

main: (): i32 {
  x := bump()
  calls
}
`, "error[OAK-C0302]: 8:3: x has type (), which has no storage for the C backend to declare\n  = help: write the expression alone, without a binding"},
		{"shape", `main: (): i32 {
  p := { a: u8(40), b: u8(2) }
  i32(p.a) + i32(p.b)
}
`, "error[OAK-C0303]: 2:3: p is bound to an anonymous record, which the C backend has no layout for\n  = help: declare the shape as a struct and name it in the literal"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := writeTree(t, map[string]string{"binding.oak": tc.source})
			file := filepath.Join(dir, "binding.oak")
			out := t.TempDir()
			written := []string{filepath.Join(out, "program"), filepath.Join(out, "program.c"), filepath.Join(out, "native")}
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
				t.Run(command.name, func(t *testing.T) {
					status, log := oak(t, command.args...)
					if status != 1 || strings.Count(log, "error[") != 1 || !strings.Contains(log, tc.want) {
						t.Fatalf("exit %d, want 1 and exactly the diagnostic %q:\n%s", status, tc.want, log)
					}
					// No backend ran.
					for _, raw := range []string{"codegen:", "program.c", "C compilation", "native backend", "Built "} {
						if strings.Contains(log, raw) {
							t.Fatalf("a backend ran (%q):\n%s", raw, log)
						}
					}
				})
			}
			for _, leftover := range written {
				if _, err := os.Stat(leftover); err == nil {
					t.Errorf("%s was written by a refused build", leftover)
				}
			}
			t.Run("prove", func(t *testing.T) {
				if status, log := oak(t, "prove", file); status != 0 || strings.Contains(log, "error[") {
					t.Fatalf("oak prove: exit %d, want the program accepted:\n%s", status, log)
				}
			})
		})
	}
}
