package main

import (
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// reservedName declares a function under the internal name of the
// library's UTF-8 validator and asks the builtin about one ASCII byte: the
// builtin says valid and main returns 1; with the program's function in
// the validator's place it says invalid and main returns 0.
const reservedName = `utf8__valid: (s: []u8): Bool = false

f: (): u32 {
  a: [1]u8 = [65]
  is_valid_utf8(view(&a)) ? u32(1) | u32(0)
}

ascii_is_valid: theorem () { f() == u32(1) }

main: (): i32 {
  i32_bits_u32(f())
}
`

// reservedNameLines returns what follows the place in each line of output
// that reports a reserved identifier of the file: the column and the
// message.
func reservedNameLines(output, file string) []string {
	var lines []string
	for _, line := range strings.Split(output, "\n") {
		if rest, found := strings.CutPrefix(line, "error[OAK-M0108]: "+file+":"); found {
			lines = append(lines, rest)
		}
	}
	return lines
}

// TestSingleFileReservedNameIsRefusedByEveryCommand gives the commands that
// take a program a file that spells an identifier with `__`, alone and as
// the only file of a directory. Alone it passed `oak vet`, `oak prove`
// decided that the builtin validates the byte, and the C emitter took the
// program's function for the library's validator, by its spelling, so the
// program `oak build` and `oak run` made returned 0
// (docs/notes/library-language-requests-2026-11.md, D39). The directory was
// refused. No source may write the sequence (docs/spec/83-modules.md
// section 7), a file given alone is a package of one file, and both forms
// give the loader's diagnostic now, at the name, in the same words.
func TestSingleFileReservedNameIsRefusedByEveryCommand(t *testing.T) {
	root := writeTree(t, map[string]string{
		"reserved.oak":            reservedName,
		"reserved/main.oak":       reservedName,
		"tests/reserved_test.oak": reservedName + "\nTestAscii: (): () {\n  assert(f() == u32(1))\n}\n",
	})
	t.Chdir(root)
	out := filepath.Join(root, "out")
	dir := filepath.Join(root, "reserved")
	_, output := oak(t, "vet", dir)
	want := reservedNameLines(output, filepath.Join(dir, "main.oak"))
	// The line names the identifier as the program wrote it, and the
	// sequence: a renderer decoded both as it decodes an internal name, and
	// printed `identifier "utf8.valid" contains the reserved sequence .`
	// (docs/spec/15-diagnostics.md section 4).
	if len(want) != 1 || want[0] != `1:1: identifier "utf8__valid" contains the reserved sequence __` {
		t.Fatalf("oak vet of the directory: want one reserved identifier, at 1:1, named as the file wrote it, got %q:\n%s", want, output)
	}
	for _, run := range []struct {
		args []string
		file string
	}{
		{[]string{"vet", "reserved.oak"}, "reserved.oak"},
		{[]string{"build", "-o", out, "reserved.oak"}, "reserved.oak"},
		{[]string{"build", "--native", "-o", out, "reserved.oak"}, "reserved.oak"},
		{[]string{"run", "reserved.oak"}, "reserved.oak"},
		{[]string{"prove", "reserved.oak"}, "reserved.oak"},
		{[]string{"prove", "--solver", "go", "reserved.oak"}, "reserved.oak"},
		{[]string{"build", "-o", out, dir}, filepath.Join(dir, "main.oak")},
		{[]string{"run", dir}, filepath.Join(dir, "main.oak")},
		{[]string{"prove", dir}, filepath.Join(dir, "main.oak")},
	} {
		command := "oak " + strings.Join(run.args, " ")
		status, output := oak(t, run.args...)
		if status == 0 {
			t.Errorf("%s: accepted the program\n%s", command, output)
		}
		if got := reservedNameLines(output, run.file); len(got) != 1 || got[0] != want[0] {
			t.Errorf("%s: reports %q, want the directory's %q:\n%s", command, got, want, output)
		}
		if strings.Contains(output, "ascii_is_valid") {
			t.Errorf("%s: a theorem of the refused program has a row:\n%s", command, output)
		}
	}
	// `oak test` joins the files of the package it tests into one source,
	// which it names itself. The joined source reached the emitter too.
	status, output := oak(t, "test", filepath.Join("tests", "reserved_test.oak"))
	if status == 0 || !strings.Contains(output, "error[OAK-M0108]") || strings.Contains(output, "TestAscii") {
		t.Errorf("oak test: exit status %d, want the name refused and no test run:\n%s", status, output)
	}
}

// The same program under a name it may write is the program it was: it
// vets, the built program returns 1, and `oak prove` decides that it does.
func TestSingleFileUnreservedNameStillRuns(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler")
	}
	root := writeTree(t, map[string]string{"own.oak": strings.Replace(reservedName, "utf8__valid", "utf8_valid", 1)})
	t.Chdir(root)
	if status, output := oak(t, "vet", "own.oak"); status != 0 {
		t.Fatalf("oak vet: exit status %d\n%s", status, output)
	}
	out := filepath.Join(root, "own")
	if status, output := oak(t, "build", "-o", out, "own.oak"); status != 0 {
		t.Fatalf("oak build: exit status %d\n%s", status, output)
	}
	if status := exitCode(t, exec.Command(out).Run()); status != 1 {
		t.Errorf("the built program exits %d, want 1", status)
	}
	for _, mode := range [][]string{nil, {"--solver", "go"}} {
		if _, output := oak(t, append(append([]string{"prove"}, mode...), "own.oak")...); !strings.Contains(output, "decided   ascii_is_valid") {
			t.Errorf("oak prove %v: want ascii_is_valid decided, got:\n%s", mode, output)
		}
	}
}

// TestBuildGeneratedIsTheDoorForAFileOakWrote: `oak build --generated`
// takes a file given alone that spells the reserved sequence, which is how
// the prover's shell has its witness driver built
// (docs/spec/83-modules.md section 7). The option lets the names through
// and gives them no meaning of the compiler's: the function spelled like
// the validator's internal name stays the program's, and the built program
// returns what `oak prove` decides. It is for one file, built through C,
// and a build with it is not what a later build without it reads.
func TestBuildGeneratedIsTheDoorForAFileOakWrote(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler")
	}
	root := writeTree(t, map[string]string{
		"reserved.oak":      reservedName,
		"reserved/main.oak": reservedName,
		"twice.oak":         "P__q: type = struct { x: u8 }\nP__q: type = struct { x: u32 }\nmain: (): i32 = 0\n",
	})
	t.Chdir(root)
	out := filepath.Join(root, "out")
	if status, output := oak(t, "build", "--generated", "-o", out, "reserved.oak"); status != 0 {
		t.Fatalf("oak build --generated: exit status %d\n%s", status, output)
	}
	if status := exitCode(t, exec.Command(out).Run()); status != 1 {
		t.Errorf("the built program exits %d, want 1: the builtin is the library's validator", status)
	}
	// The same bytes without the option, after a build with it.
	if status, output := oak(t, "build", "-o", out, "reserved.oak"); status == 0 || len(reservedNameLines(output, "reserved.oak")) != 1 {
		t.Errorf("oak build after a build with --generated: exit status %d, want the name refused:\n%s", status, output)
	}
	for _, run := range []struct {
		args []string
		want string
	}{
		{[]string{"build", "--generated", "-o", out, filepath.Join(root, "reserved")}, "--generated takes one file"},
		{[]string{"build", "--generated", "-o", out, "reserved.oak", "twice.oak"}, "--generated takes one file"},
		{[]string{"build", "--generated", "--native", "-o", out, "reserved.oak"}, "--generated builds through C"},
		{[]string{"build", "--generated", "--link", "oak", "-o", out, "reserved.oak"}, "--generated builds through C"},
	} {
		if status, output := oak(t, run.args...); status != 2 || !strings.Contains(output, run.want) {
			t.Errorf("oak %s: exit status %d, want 2 and %q:\n%s", strings.Join(run.args, " "), status, run.want, output)
		}
	}
	// Every other rule of a file given alone stays.
	if status, output := oak(t, "build", "--generated", "-o", out, "twice.oak"); status == 0 || !strings.Contains(output, "error[OAK-M0103]") {
		t.Errorf("oak build --generated of a type declared twice: exit status %d, want OAK-M0103:\n%s", status, output)
	}
}
