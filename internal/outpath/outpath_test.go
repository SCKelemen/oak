package outpath

import (
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// tree makes a directory with a source, a manifest, a source of another
// package, a file that is no input and a directory beside them, enters the
// first three in an Inputs and makes it the working directory.
func tree(t *testing.T) (dir string, read *Inputs) {
	t.Helper()
	dir = t.TempDir()
	// The paths of the test are compared as the system resolves them.
	if resolved, err := filepath.EvalSymlinks(dir); err == nil {
		dir = resolved
	}
	for name, text := range map[string]string{
		"p.oak":        "main: (): i32 = 0\n",
		"oak.mod":      "module example.com/over\n",
		"util/u.oak":   "package util\n",
		"other.txt":    "no input\n",
		"d/keep.txt":   "in a directory\n",
		"lib/libx.a":   "an archive\n",
		"prev.json":    "{}\n",
		"deep/a/b.oak": "package b\n",
	} {
		full := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(full, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	t.Chdir(dir)
	read = &Inputs{}
	// As a loader enters them: by their absolute paths.
	read.Add(Source, filepath.Join(dir, "p.oak"))
	read.Add(Manifest, filepath.Join(dir, "oak.mod"))
	read.Add(Source, filepath.Join(dir, "util", "u.oak"))
	read.Add(Source, filepath.Join(dir, "deep", "a", "b.oak"))
	read.Add(Linked, filepath.Join(dir, "lib", "libx.a"))
	read.AddNamed("--previous", "prev.json")
	return dir, read
}

// ignoresCase reports whether the volume of dir takes P.OAK for p.oak.
func ignoresCase(t *testing.T, dir string) bool {
	t.Helper()
	_, err := os.Stat(filepath.Join(dir, "P.OAK"))
	return err == nil
}

// An output is refused when it is an input by any spelling, and the line
// names the output as it was given and the input it is where the two
// spellings differ.
func TestCheckRefusesAnInputByEverySpelling(t *testing.T) {
	dir, read := tree(t)
	if err := os.Symlink("p.oak", "alias"); err != nil {
		t.Fatal(err)
	}
	if err := os.Link("p.oak", "hard"); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(".", "self"); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink("alias", "alias-of-alias"); err != nil {
		t.Fatal(err)
	}
	cases := []struct {
		out  Output
		want string
	}{
		{Flag("-o", "p.oak"), "error[OAK-C0501]: -o p.oak is a source file this command reads; nothing is written"},
		{Flag("-o", "./p.oak"), "error[OAK-C0501]: -o ./p.oak is a source file this command reads; nothing is written"},
		{Flag("-o", "d/../p.oak"), "error[OAK-C0501]: -o d/../p.oak is a source file this command reads; nothing is written"},
		{Flag("-o", filepath.Join(dir, "p.oak")), "error[OAK-C0501]: -o " + filepath.Join(dir, "p.oak") + " is a source file this command reads; nothing is written"},
		{Flag("--lean", "alias"), "error[OAK-C0501]: --lean alias is the source file p.oak, which this command reads; nothing is written"},
		{Flag("--lean", "alias-of-alias"), "error[OAK-C0501]: --lean alias-of-alias is the source file p.oak, which this command reads; nothing is written"},
		{Flag("--metal", "hard"), "error[OAK-C0501]: --metal hard is the source file p.oak, which this command reads; nothing is written"},
		{Flag("--header", "self/p.oak"), "error[OAK-C0501]: --header self/p.oak is the source file p.oak, which this command reads; nothing is written"},
		{Flag("-o", "util/u.oak"), "error[OAK-C0501]: -o util/u.oak is a source file this command reads; nothing is written"},
		{Flag("-o", "oak.mod"), "error[OAK-C0501]: -o oak.mod is a manifest this command reads; nothing is written"},
		{Flag("-o", "self/oak.mod"), "error[OAK-C0501]: -o self/oak.mod is the manifest oak.mod, which this command reads; nothing is written"},
		{Flag("-o", "lib/libx.a"), "error[OAK-C0501]: -o lib/libx.a is a link input this command reads; nothing is written"},
		{Flag("-o", "prev.json"), "error[OAK-C0501]: -o prev.json is the file --previous names, which this command reads; nothing is written"},
		{Flag("-o", "self/prev.json"), "error[OAK-C0501]: -o self/prev.json is prev.json, the file --previous names, which this command reads; nothing is written"},
		{Default("p.oak"), "error[OAK-C0501]: the default output p.oak is a source file this command reads; nothing is written"},
		{Variable("OAK_SOLVER_DUMP", "p.oak"), "error[OAK-C0501]: OAK_SOLVER_DUMP=p.oak is a source file this command reads; nothing is written"},
		{Derived("the executable", "p.oak", "-o p.oak.o"), "error[OAK-C0501]: the executable p.oak of -o p.oak.o is a source file this command reads; nothing is written"},
	}
	if ignoresCase(t, dir) {
		cases = append(cases, struct {
			out  Output
			want string
		}{Flag("-o", "P.OAK"), "error[OAK-C0501]: -o P.OAK is the source file p.oak, which this command reads; nothing is written"})
	}
	for _, c := range cases {
		err := read.Check(c.out)
		var refusal *Refusal
		if !errors.As(err, &refusal) {
			t.Errorf("%s: not refused (%v)", c.out, err)
			continue
		}
		if refusal.Holds {
			t.Errorf("%s: refused as a directory that holds an input", c.out)
		}
		if got := err.Error(); got != c.want {
			t.Errorf("%s:\n got  %s\n want %s", c.out, got, c.want)
		}
		if d := refusal.Diagnostic(); d.Code != CodeOutputOverInput || d.HasPosition() || strings.Contains(d.PlainText(), "\n") {
			t.Errorf("%s: the diagnostic is %q with code %s; want one line, no position, %s", c.out, d.PlainText(), d.Code, CodeOutputOverInput)
		}
	}
}

// A directory is refused when an input lies under it, by any spelling of
// the directory, and not otherwise. That is what stands between a removal
// of a directory and the sources in it.
func TestCheckRefusesADirectoryThatHoldsAnInput(t *testing.T) {
	dir, read := tree(t)
	if err := os.Symlink("util", "u-link"); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink("d", "d-link"); err != nil {
		t.Fatal(err)
	}
	holds := []struct {
		out  Output
		want string
	}{
		{Derived("the debug map", ".", "-o x"), "error[OAK-C0501]: the debug map . of -o x is a directory that holds the source file p.oak, which this command reads; nothing is written"},
		{Flag("-o", "util"), "error[OAK-C0501]: -o util is a directory that holds the source file util/u.oak, which this command reads; nothing is written"},
		{Flag("-o", "u-link"), "error[OAK-C0501]: -o u-link is a directory that holds the source file util/u.oak, which this command reads; nothing is written"},
		{Flag("-o", "deep"), "error[OAK-C0501]: -o deep is a directory that holds the source file deep/a/b.oak, which this command reads; nothing is written"},
		{Flag("-o", "d/../deep/a"), "error[OAK-C0501]: -o d/../deep/a is a directory that holds the source file deep/a/b.oak, which this command reads; nothing is written"},
		{Flag("-o", "lib"), "error[OAK-C0501]: -o lib is a directory that holds the link input lib/libx.a, which this command reads; nothing is written"},
		{Flag("-o", filepath.Dir(dir)), "error[OAK-C0501]: -o " + filepath.Dir(dir) + " is a directory that holds the source file p.oak, which this command reads; nothing is written"},
	}
	for _, c := range holds {
		err := read.Check(c.out)
		var refusal *Refusal
		if !errors.As(err, &refusal) || !refusal.Holds {
			t.Errorf("%s: not refused as a directory that holds an input (%v)", c.out, err)
			continue
		}
		if got := err.Error(); got != c.want {
			t.Errorf("%s:\n got  %s\n want %s", c.out, got, c.want)
		}
	}
	for _, path := range []string{"d", "d-link", "d/../d"} {
		if err := read.Check(Flag("-o", path)); err != nil {
			t.Errorf("-o %s, a directory that holds no input: %v", path, err)
		}
	}
	only := &Inputs{}
	only.AddNamed("--previous", "prev.json")
	want := "error[OAK-C0501]: -o . is a directory that holds prev.json, the file --previous names, which this command reads; nothing is written"
	if err := only.Check(Flag("-o", ".")); err == nil || err.Error() != want {
		t.Errorf("-o . over a named input:\n got  %v\n want %s", err, want)
	}
}

// What replaces no input is not refused: a path at which nothing is, a
// file that is no input, a link that leads nowhere, a device. Nor is
// anything refused by a command that read nothing, or of an output that
// was not asked for.
func TestCheckAllowsWhatIsNoInput(t *testing.T) {
	_, read := tree(t)
	if err := os.Symlink("nothing-there", "dangling"); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink("other.txt", "other-alias"); err != nil {
		t.Fatal(err)
	}
	for _, path := range []string{"new.out", "other.txt", "other-alias", "d/keep.txt", "d/new.out", "missing/dir/new.out", "dangling", os.DevNull, "p.oak.c", "p"} {
		if err := read.Check(Flag("-o", path)); err != nil {
			t.Errorf("-o %s: %v", path, err)
		}
	}
	if err := read.Check(Flag("--lean", "")); err != nil {
		t.Errorf("a flag that was not given: %v", err)
	}
	var none *Inputs
	if err := none.Check(Flag("-o", "p.oak")); err != nil {
		t.Errorf("a command that read nothing: %v", err)
	}
	none.Add(Source, "p.oak")
	if none.Len() != 0 {
		t.Errorf("a nil set took an input")
	}
	empty := &Inputs{}
	empty.Add(Source, "")
	empty.AddNamed("--previous", "")
	if empty.Len() != 0 {
		t.Errorf("an empty path was entered: %d inputs", empty.Len())
	}
	if err := empty.Check(Flag("-o", "p.oak")); err != nil {
		t.Errorf("an empty set: %v", err)
	}
}

// An input is entered once, and a file that is entered under two names is
// reported by the first.
func TestInputsAreEnteredOnce(t *testing.T) {
	dir, _ := tree(t)
	read := &Inputs{}
	read.Add(Source, "p.oak")
	read.Add(Source, "p.oak")
	read.Add(Source, filepath.Join(dir, "p.oak"))
	if read.Len() != 2 {
		t.Fatalf("%d inputs, want 2", read.Len())
	}
	want := "error[OAK-C0501]: -o ./p.oak is a source file this command reads; nothing is written"
	if err := read.Check(Flag("-o", "./p.oak")); err == nil || err.Error() != want {
		t.Errorf("got %v\nwant %s", err, want)
	}
}

// Same is the comparison Check makes, for a caller that must tell a copy
// of a file from the file.
func TestSame(t *testing.T) {
	tree(t)
	if err := os.Symlink("p.oak", "alias"); err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct {
		a, b string
		want bool
	}{
		{"p.oak", "./p.oak", true},
		{"p.oak", "alias", true},
		{"p.oak", "d/../p.oak", true},
		{"p.oak", "other.txt", false},
		{"p.oak", "nothing", false},
		{"nothing", "nothing", false},
	} {
		if got := Same(c.a, c.b); got != c.want {
			t.Errorf("Same(%s, %s) = %v", c.a, c.b, got)
		}
	}
}
