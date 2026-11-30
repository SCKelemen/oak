package pkgargs

import (
	"errors"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// module writes a module with a root package and two packages below it,
// and makes it the working directory.
func module(t *testing.T) {
	t.Helper()
	root := t.TempDir()
	for name, text := range map[string]string{
		"oak.mod":           "module example.org/m\noak 0.1.0\n",
		"main.oak":          "package main\n\nmain: (): i32 = 0\n",
		"alpha/alpha.oak":   "package alpha\n\npub one: (): i32 = 1\n",
		"cmd/prog/main.oak": "package main\n\nmain: (): i32 = 0\n",
	} {
		path := filepath.Join(root, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	t.Chdir(root)
}

// Patterned names the packages that only a pattern reaches, spelled as
// Expand spells them: a package that an argument names itself is not one,
// whichever way the argument spells its directory, and neither is anything
// when no argument is a pattern (docs/spec/115-tooling.md section 1,
// "Package patterns").
func TestPatterned(t *testing.T) {
	module(t)
	for _, c := range []struct {
		args []string
		want string
	}{
		{nil, ""},
		{[]string{"."}, ""},
		{[]string{"./alpha", "cmd/prog"}, ""},
		{[]string{"./..."}, ". alpha cmd/prog"},
		{[]string{"..."}, ". alpha cmd/prog"},
		{[]string{"./cmd/..."}, "cmd/prog"},
		{[]string{"./alpha", "./..."}, ". cmd/prog"},
		{[]string{"./...", "alpha/", "."}, "cmd/prog"},
		{[]string{"./alpha/...", "./cmd/..."}, "alpha cmd/prog"},
	} {
		patterned, err := Patterned(c.args)
		if err != nil {
			t.Errorf("Patterned(%q): %v", c.args, err)
			continue
		}
		var got []string
		for dir := range patterned {
			got = append(got, dir)
		}
		sort.Strings(got)
		if strings.Join(got, " ") != c.want {
			t.Errorf("Patterned(%q) = %q, want %q", c.args, got, c.want)
		}
		// Every key is a directory Expand returns for the same arguments.
		expanded, err := Expand(c.args)
		if err != nil {
			t.Errorf("Expand(%q): %v", c.args, err)
			continue
		}
		for _, dir := range got {
			found := false
			for _, one := range expanded {
				found = found || one == dir
			}
			if !found {
				t.Errorf("Patterned(%q) names %q, which Expand does not return: %q", c.args, dir, expanded)
			}
		}
	}
	if _, err := Patterned([]string{"./no_such_directory/..."}); err == nil {
		t.Error("Patterned accepted a pattern under a directory that does not exist")
	}
}

// A diagnostic of a single file names the file as the command was given
// it (docs/spec/15-diagnostics.md section 2), whichever way the file is
// compiled: alone, when its only imports are the bootstrap library's, or
// as a one-file package, when it imports a package by path. The one-file
// package named its file by the last element of the path, so `oak vet
// dir/unused.oak` said `unused.oak:1:1` where the file alone said
// `dir/late.oak:3:1`.
func TestSingleFileIsNamedAsGiven(t *testing.T) {
	root := t.TempDir()
	for name, text := range map[string]string{
		"dir/unused.oak": "import(\"host\")\n\nmain: (): i32 = 0\n",
		"dir/late.oak":   "f: (): i32 = 1\n\nimport(std)\n\nmain: (): i32 = f()\n",
		"dir/typed.oak":  "import(\"host\")\n\nmain: (): i32 {\n  host.host_write_all(host.host_stdout(), text_literal(\"x\\n\"))\n  missing\n}\n",
	} {
		path := filepath.Join(root, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	t.Chdir(root)
	for _, c := range []struct {
		target, code string
		line, column int
	}{
		{filepath.Join("dir", "unused.oak"), compiler.CodeImportAlias, 1, 1},
		{filepath.Join("dir", "late.oak"), compiler.CodeImportPlacement, 3, 1},
		{filepath.Join("dir", "typed.oak"), "OAK-T1001", 5, 3},
		{filepath.Join(root, "dir", "unused.oak"), compiler.CodeImportAlias, 1, 1},
		{filepath.Join(root, "dir", "late.oak"), compiler.CodeImportPlacement, 3, 1},
	} {
		comp, err := Compilation(c.target)
		if err != nil {
			t.Fatalf("%s: %v", c.target, err)
		}
		var rejected *compiler.DiagnosticError
		if err := comp.Check().Err(); !errors.As(err, &rejected) || len(rejected.Diagnostics) == 0 {
			t.Errorf("%s: want a rejection with diagnostics, got %v", c.target, err)
			continue
		}
		d := rejected.Diagnostics[0]
		if d.Code != c.code || d.File != c.target || int(d.Range.Start.Line)+1 != c.line || int(d.Range.Start.Character)+1 != c.column {
			t.Errorf("%s: %s at %s:%d:%d, want %s at %s:%d:%d", c.target, d.Code, d.File, d.Range.Start.Line+1, d.Range.Start.Character+1, c.code, c.target, c.line, c.column)
		}
	}
}
