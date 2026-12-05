package pkgargs

import (
	"bytes"
	"os"
	"path/filepath"
	"reflect"
	"testing"
)

// genericModule writes a module with a program, a plain package, a generic
// package and one below it, and makes it the working directory.
func genericModule(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	for name, text := range map[string]string{
		"oak.mod":              "module example.org/m\noak 0.1.0\n",
		"main.oak":             "package main\n\nmain: (): i32 = 0\n",
		"alpha/alpha.oak":      "package alpha\n\npub one: (): i32 = 1\n",
		"pair/pair.oak":        "package pair[T]\n\npub one: (): i32 = 1\n",
		"pair/deep/deep.oak":   "package deep\n\npub one: (): i32 = 1\n",
		"pair/table/table.oak": "package table[K, V]\n\npub one: (): i32 = 1\n",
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
	return root
}

// PatternedGeneric names the generic packages that only a pattern reaches,
// under the directory Expand gives each: the packages `oak vet` leaves out
// of what it checks (docs/spec/115-tooling.md section 1, "Generic
// packages"). A package an argument names itself is not among them, so it
// is checked as a root and refused, as before.
func TestPatternedGeneric(t *testing.T) {
	genericModule(t)
	for _, c := range []struct {
		args []string
		want map[string]string
	}{
		{nil, map[string]string{}},
		{[]string{"."}, map[string]string{}},
		{[]string{"./pair"}, map[string]string{}},
		{[]string{"./alpha/..."}, map[string]string{}},
		{[]string{"./..."}, map[string]string{"pair": "example.org/m/pair", "pair/table": "example.org/m/pair/table"}},
		{[]string{"..."}, map[string]string{"pair": "example.org/m/pair", "pair/table": "example.org/m/pair/table"}},
		{[]string{"./pair/..."}, map[string]string{"pair": "example.org/m/pair", "pair/table": "example.org/m/pair/table"}},
		{[]string{"pair/table/..."}, map[string]string{"pair/table": "example.org/m/pair/table"}},
		{[]string{"./pair", "./..."}, map[string]string{"pair/table": "example.org/m/pair/table"}},
		{[]string{"./...", "pair/", "pair/table"}, map[string]string{}},
	} {
		got, err := PatternedGeneric(c.args)
		if err != nil {
			t.Errorf("PatternedGeneric(%q): %v", c.args, err)
			continue
		}
		if !reflect.DeepEqual(got, c.want) {
			t.Errorf("PatternedGeneric(%q) = %v, want %v", c.args, got, c.want)
		}
		// The expansion is not filtered: `oak build` shares it, and refuses
		// the package.
		expanded, err := Expand(c.args)
		if err != nil {
			t.Errorf("Expand(%q): %v", c.args, err)
			continue
		}
		for dir := range got {
			found := false
			for _, one := range expanded {
				found = found || one == dir
			}
			if !found {
				t.Errorf("PatternedGeneric(%q) names %q, which Expand does not return: %q", c.args, dir, expanded)
			}
		}
	}
	if _, err := PatternedGeneric([]string{"./no_such_directory/..."}); err == nil {
		t.Error("PatternedGeneric accepted a pattern under a directory that does not exist")
	}
}

// Outside a module no package can import a generic package, so a pattern
// leaves none out there: the package is checked, and refused as a root.
func TestPatternedGenericOutsideAModule(t *testing.T) {
	root := t.TempDir()
	for name, text := range map[string]string{
		"alpha/alpha.oak": "package alpha\n\npub one: (): i32 = 1\n",
		"pair/pair.oak":   "package pair[T]\n\npub one: (): i32 = 1\n",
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
	got, err := PatternedGeneric([]string{"./..."})
	if err != nil || len(got) != 0 {
		t.Errorf("PatternedGeneric outside a module = %v, %v; want nothing", got, err)
	}
}

// The line names the command, the package's import path and its directory
// as a command names one: relative to the working directory when it lies
// in it, and the whole path when it does not.
func TestGenericLeftOutLine(t *testing.T) {
	root := genericModule(t)
	const rest = " is a generic package and is left out: it is built where a package imports it with arguments (docs/spec/83-modules.md section 6.7)"
	for _, c := range []struct {
		dir, shown string
	}{
		{filepath.Join(root, "pair"), "pair"},
		{filepath.Join(root, "pair", "table"), filepath.Join("pair", "table")},
		{root, "."},
		{"pair", "pair"},
	} {
		got := GenericLeftOut("oak mod api", "example.org/m/pair", c.dir)
		if want := "oak mod api: example.org/m/pair (" + c.shown + ")" + rest; got != want {
			t.Errorf("GenericLeftOut(%q):\n  %s\nwant\n  %s", c.dir, got, want)
		}
	}
	elsewhere := t.TempDir()
	if got, want := GenericLeftOut("oak vet", "example.org/x", elsewhere), "oak vet: example.org/x ("+elsewhere+")"+rest; got != want {
		t.Errorf("a directory outside the working directory:\n  %s\nwant\n  %s", got, want)
	}
	// One line a package, in the order of the import paths.
	var stderr bytes.Buffer
	SayGenericLeftOut(&stderr, "oak doc", map[string]string{"example.org/m/pair/table": filepath.Join(root, "pair", "table"), "example.org/m/pair": filepath.Join(root, "pair")})
	want := "oak doc: example.org/m/pair (pair)" + rest + "\noak doc: example.org/m/pair/table (" + filepath.Join("pair", "table") + ")" + rest + "\n"
	if stderr.String() != want {
		t.Errorf("lines:\n%s\nwant:\n%s", stderr.String(), want)
	}
	stderr.Reset()
	SayGenericLeftOut(&stderr, "oak doc", nil)
	if stderr.Len() != 0 {
		t.Errorf("no generic package, and a line: %q", stderr.String())
	}
}
