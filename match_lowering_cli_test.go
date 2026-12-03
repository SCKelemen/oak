package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A binding under a nested variant pattern is the one pattern shape the C
// backend does not lower (docs/spec/90-backend.md §5a). `oak vet` accepted
// such a program, and `oak build` then refused it from inside the code
// generator: "codegen: 8:34: the pattern .Some(.Some(n)) nests a pattern
// inside a payload, which the C backend does not lower yet", with no code.
// The check now runs before any backend: `oak vet` and every command that
// builds through the C backend print the same one diagnostic, at the
// binding.
func TestNestedBindingPatternIsReportedByVetAsByBuild(t *testing.T) {
	dir := writeTree(t, map[string]string{"nested.oak": `Opt[T]: type =
  | Some: T
  | None

f: (w: Opt[Opt[i32]]): i32 {
  r: i32 = 0
  w ?
    | .Some(.Some(n)) -> { r = n }
    | .Some(.None) -> { r = 2 }
    | .None -> { r = 3 }
  r
}

main: (): i32 {
  b: Opt[Opt[i32]] = .Some(.Some(41))
  f(b)
}
`})
	file := filepath.Join(dir, "nested.oak")
	out := t.TempDir()
	written := []string{filepath.Join(out, "program"), filepath.Join(out, "program.c"), filepath.Join(out, "native")}
	const want = "error[OAK-C0301]: 8:19: the pattern .Some(.Some(n)) nests a pattern inside a payload and binds n there, which the C backend does not lower yet\n  = help: bind the payload and match it in its own arm\n"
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
			if status != 1 || strings.Count(log, "error[") != 1 || !strings.Contains(log, placed(want, file)) {
				t.Fatalf("exit %d, want 1 and exactly the diagnostic %q:\n%s", status, placed(want, file), log)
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
}
