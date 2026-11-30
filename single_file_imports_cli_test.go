package main

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"
)

// TestSingleFileImportRules runs the commands that take a program over the
// two files #1054 left accepted, each as one file and as the only file of a
// package directory. A file whose only mention of `host` was its import
// passed `oak vet` and built, and so did a file that imported the standard
// library after a declaration; the directory holding the same file was
// refused. The import rules of a file (docs/spec/83-modules.md sections
// 3.2 and 3.3) hold in both forms, and each diagnostic names the file, the
// line and the column of the import.
func TestSingleFileImportRules(t *testing.T) {
	const (
		unused = "import(\"host\")\n\nmain: (): i32 = 0\n"
		late   = "f: (): i32 = 1\n\nimport(std)\n\nmain: (): i32 = f()\n"
	)
	root := writeTree(t, map[string]string{
		"unused.oak":      unused,
		"unused/main.oak": unused,
		"late.oak":        late,
		"late/main.oak":   late,
		"kept/unused.oak": unused,
		"kept/late.oak":   late,
	})
	t.Chdir(root)
	out := filepath.Join(root, "out")
	unusedDir, lateDir := filepath.Join(root, "unused"), filepath.Join(root, "late")
	const (
		unusedLine = "error[OAK-M0107]: %s:1:1: import \"host\" is unused"
		lateLine   = "error[OAK-M0111]: %s:3:1: imports must precede declarations"
	)
	for _, run := range []struct {
		args []string
		want string
	}{
		{[]string{"vet", "unused.oak"}, fmt.Sprintf(unusedLine, "unused.oak")},
		{[]string{"build", "-o", out, "unused.oak"}, fmt.Sprintf(unusedLine, "unused.oak")},
		{[]string{"run", "unused.oak"}, fmt.Sprintf(unusedLine, "unused.oak")},
		{[]string{"vet", unusedDir}, fmt.Sprintf(unusedLine, filepath.Join(unusedDir, "main.oak"))},
		{[]string{"build", "-o", out, unusedDir}, fmt.Sprintf(unusedLine, filepath.Join(unusedDir, "main.oak"))},
		{[]string{"run", unusedDir}, fmt.Sprintf(unusedLine, filepath.Join(unusedDir, "main.oak"))},

		{[]string{"vet", "late.oak"}, fmt.Sprintf(lateLine, "late.oak")},
		{[]string{"build", "-o", out, "late.oak"}, fmt.Sprintf(lateLine, "late.oak")},
		{[]string{"run", "late.oak"}, fmt.Sprintf(lateLine, "late.oak")},
		{[]string{"prove", "late.oak"}, fmt.Sprintf(lateLine, "late.oak")},
		{[]string{"vet", lateDir}, fmt.Sprintf(lateLine, filepath.Join(lateDir, "main.oak"))},
		{[]string{"build", "-o", out, lateDir}, fmt.Sprintf(lateLine, filepath.Join(lateDir, "main.oak"))},
		{[]string{"run", lateDir}, fmt.Sprintf(lateLine, filepath.Join(lateDir, "main.oak"))},
		{[]string{"prove", lateDir}, fmt.Sprintf(lateLine, filepath.Join(lateDir, "main.oak"))},

		// A single file is named as the command was given it, by both
		// rules (docs/spec/15-diagnostics.md section 2).
		{[]string{"vet", filepath.Join("kept", "unused.oak")}, fmt.Sprintf(unusedLine, filepath.Join("kept", "unused.oak"))},
		{[]string{"vet", filepath.Join("kept", "late.oak")}, fmt.Sprintf(lateLine, filepath.Join("kept", "late.oak"))},
		{[]string{"vet", filepath.Join(root, "kept", "unused.oak")}, fmt.Sprintf(unusedLine, filepath.Join(root, "kept", "unused.oak"))},
		{[]string{"vet", filepath.Join(root, "kept", "late.oak")}, fmt.Sprintf(lateLine, filepath.Join(root, "kept", "late.oak"))},
	} {
		command := "oak " + strings.Join(run.args, " ")
		status, output := oak(t, run.args...)
		if status == 0 {
			t.Errorf("%s: accepted the program\n%s", command, output)
		}
		if !strings.Contains(output, run.want) {
			t.Errorf("%s: want the line %q, got:\n%s", command, run.want, output)
		}
	}
}

// A file whose imports stand first and are used is the program it was: it
// vets and runs, alone and with a package import beside the standard
// library's.
func TestSingleFileWithImportsInPlaceStillRuns(t *testing.T) {
	root := writeTree(t, map[string]string{
		"alone.oak":  "import(std)\n\nmain: (): i32 = i32_bits_u32(option_or[u32](.None, u32(7)))\n",
		"hosted.oak": "import(std)\nimport(\"host\")\n\nmain: (): i32 {\n  host.host_write_all(host.host_stdout(), text_literal(\"in place\\n\"))\n  i32_bits_u32(option_or[u32](.None, u32(7)))\n}\n",
	})
	t.Chdir(root)
	for _, file := range []string{"alone.oak", "hosted.oak"} {
		if status, output := oak(t, "vet", file); status != 0 {
			t.Errorf("oak vet %s: exit status %d\n%s", file, status, output)
		}
		status, output := oak(t, "run", file)
		if status != 7 {
			t.Errorf("oak run %s: exit status %d, want the program's 7\n%s", file, status, output)
		}
		if file == "hosted.oak" && !strings.Contains(output, "in place") {
			t.Errorf("oak run %s did not print what the program writes:\n%s", file, output)
		}
	}
}
