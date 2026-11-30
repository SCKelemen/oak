package pkgargs

import (
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"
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
