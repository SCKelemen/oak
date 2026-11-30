package main

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"
)

// TestTopLevelStatementIsASyntaxError runs every command that compiles
// source over the review's program (v1 review, syntax-frontend F6), as one
// file and as a package directory. The call at the top level of the file
// was accepted by `oak vet` and never run: `oak run` printed nothing and
// exited 0. A file holds imports and declarations (docs/spec/83-modules.md
// section 2), so every command rejects the statement where it stands, and
// none runs the program without it.
func TestTopLevelStatementIsASyntaxError(t *testing.T) {
	const source = "import(\"host\")\nhost.host_write_all(host.host_stdout(), text_literal(\"top\\n\"))\nmain: (): i32 = 0\n"
	root := writeTree(t, map[string]string{"top.oak": source, "pkg/main.oak": source})
	t.Chdir(root)
	out := filepath.Join(root, "out")
	pkg := filepath.Join(root, "pkg")
	for _, run := range []struct {
		args []string
		file string
	}{
		{[]string{"build", "-o", out, "top.oak"}, "top.oak"},
		{[]string{"vet", "top.oak"}, "top.oak"},
		{[]string{"run", "top.oak"}, "top.oak"},
		{[]string{"prove", "top.oak"}, "top.oak"},
		{[]string{"build", "-o", out, pkg}, filepath.Join(pkg, "main.oak")},
		{[]string{"vet", pkg}, filepath.Join(pkg, "main.oak")},
		{[]string{"run", pkg}, filepath.Join(pkg, "main.oak")},
		{[]string{"prove", pkg}, filepath.Join(pkg, "main.oak")},
	} {
		command := "oak " + strings.Join(run.args, " ")
		status, output := oak(t, run.args...)
		if status == 0 {
			t.Errorf("%s: accepted a statement at the top level of a file\n%s", command, output)
		}
		if want := fmt.Sprintf("error[OAK-P1007]: %s:2:1: a call cannot stand at the top level of a file", run.file); !strings.Contains(output, want) {
			t.Errorf("%s: want a line that begins %q, got:\n%s", command, want, output)
		}
		if strings.Contains(output, "REPL") {
			t.Errorf("%s: the output names the REPL:\n%s", command, output)
		}
	}
}
