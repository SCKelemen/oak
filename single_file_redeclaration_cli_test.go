package main

import (
	"fmt"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// redeclaredType declares the record P twice and reads 300 through it: by
// the second declaration the field holds it and main returns 1; laid out
// by the first, the field is one byte.
const redeclaredType = `P: type = struct { x: u8 }
P: type = struct { x: u32 }

wide: (v: u32): u32 {
  p := P { x: v }
  p.x / u32(256)
}

main: (): i32 = i32_bits_u32(wide(u32(300)))

gives: theorem () { main() == i32(1) }
`

// TestSingleFileRedeclaredTypeIsRefusedByEveryCommand gives the commands
// that take a program a file that declares one type twice, alone and as
// the only file of a directory. Alone it passed `oak vet`; `oak build` and
// `oak run` laid the record out by the first declaration and the program
// exited 0, and `oak prove`, which reads the second, decided the theorem
// that main returns 1 (docs/notes/library-language-requests-2026-11.md,
// D39). The directory was refused. A package declares a name once
// (docs/spec/83-modules.md section 2), a file given alone is a package of
// one file, and both forms give the loader's diagnostic now, at the second
// declaration.
func TestSingleFileRedeclaredTypeIsRefusedByEveryCommand(t *testing.T) {
	root := writeTree(t, map[string]string{
		"twice.oak":            redeclaredType,
		"twice/main.oak":       redeclaredType,
		"tests/twice_test.oak": redeclaredType + "\nTestWide: (): () {\n  assert(wide(u32(300)) == u32(1))\n}\n",
	})
	t.Chdir(root)
	out := filepath.Join(root, "out")
	dir := filepath.Join(root, "twice")
	const line = "error[OAK-M0103]: %[1]s:2:1: P redeclared (first in %[1]s)"
	for _, run := range []struct {
		args []string
		file string
	}{
		{[]string{"vet", "twice.oak"}, "twice.oak"},
		{[]string{"build", "-o", out, "twice.oak"}, "twice.oak"},
		{[]string{"build", "--native", "-o", out, "twice.oak"}, "twice.oak"},
		{[]string{"run", "twice.oak"}, "twice.oak"},
		{[]string{"prove", "twice.oak"}, "twice.oak"},
		{[]string{"prove", "--solver", "go", "twice.oak"}, "twice.oak"},
		{[]string{"vet", dir}, filepath.Join(dir, "main.oak")},
		{[]string{"build", "-o", out, dir}, filepath.Join(dir, "main.oak")},
		{[]string{"run", dir}, filepath.Join(dir, "main.oak")},
		{[]string{"prove", dir}, filepath.Join(dir, "main.oak")},
	} {
		command := "oak " + strings.Join(run.args, " ")
		status, output := oak(t, run.args...)
		if status == 0 {
			t.Errorf("%s: accepted the program\n%s", command, output)
		}
		if want := fmt.Sprintf(line, run.file); !strings.Contains(output, want) {
			t.Errorf("%s: want the line %q, got:\n%s", command, want, output)
		}
	}
	// `oak test` joins the files of the package it tests into one source,
	// which it names itself.
	status, output := oak(t, "test", filepath.Join("tests", "twice_test.oak"))
	if status == 0 || !strings.Contains(output, "error[OAK-M0103]") || !strings.Contains(output, "P redeclared (first in ") {
		t.Errorf("oak test: exit status %d, want the redeclaration refused:\n%s", status, output)
	}
}

// The same program with the one declaration it means is the program it
// was: it vets, the built program returns 1, and `oak prove` decides that
// it does.
func TestSingleFileDeclaredOnceStillRuns(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler")
	}
	root := writeTree(t, map[string]string{"once.oak": strings.Replace(redeclaredType, "P: type = struct { x: u8 }\n", "", 1)})
	t.Chdir(root)
	if status, output := oak(t, "vet", "once.oak"); status != 0 {
		t.Fatalf("oak vet: exit status %d\n%s", status, output)
	}
	out := filepath.Join(root, "once")
	if status, output := oak(t, "build", "-o", out, "once.oak"); status != 0 {
		t.Fatalf("oak build: exit status %d\n%s", status, output)
	}
	if status := exitCode(t, exec.Command(out).Run()); status != 1 {
		t.Errorf("the built program exits %d, want 1", status)
	}
	for _, mode := range [][]string{nil, {"--solver", "go"}} {
		if _, output := oak(t, append(append([]string{"prove"}, mode...), "once.oak")...); !strings.Contains(output, "decided   gives") {
			t.Errorf("oak prove %v: want gives decided, got:\n%s", mode, output)
		}
	}
}
