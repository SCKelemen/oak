package main

import (
	"path/filepath"
	"strings"
	"testing"
)

// The standard library from inside a module, through the command line
// (docs/spec/115-tooling.md section 1, the rows of `oak doc` and `oak
// list`; review report cli-dx, finding 8). The re-run of the review found
// `oak doc bytes` failing on a missing oak.mod, `oak doc --package bytes`
// printing "(no public declarations)" in a module, and `oak list std`
// exiting 1. TestDocAndListSupportStdlibAndSubdirectories runs the commands
// outside a module; internal/doccmd and internal/listcmd hold every
// spelling and what is printed.
func TestDocAndListStandardLibraryInsideAModule(t *testing.T) {
	module := writeTree(t, map[string]string{
		"oak.mod":            "module example.org/demo\noak 0.1.0\n",
		"main.oak":           "package main\n\nimport(\"example.org/demo/geometry\")\n\nmain: (): i32 = geometry.origin()\n",
		"geometry/point.oak": "package geometry\n\npub origin: (): i32 = 0\n",
	})
	for _, dir := range []string{module, filepath.Join(module, "geometry")} {
		t.Chdir(dir)
		for _, args := range [][]string{
			{"doc", "bytes"},
			{"doc", "--package", "bytes"},
			{"doc", "bytes", "equal"},
			{"doc", "--package", "bytes", "equal"},
			{"doc", "bytes.equal"},
		} {
			code, out := oak(t, args...)
			if code != 0 || !strings.HasPrefix(out, "package bytes\n") || !strings.Contains(out, "\n    pub equal: (") {
				t.Errorf("in %s, oak %s: exit %d\n%s", dir, strings.Join(args, " "), code, out)
			}
			if strings.Contains(out, "oak.mod") || strings.Contains(out, "no public declarations") {
				t.Errorf("in %s, oak %s answers as it did before the standard library was documented:\n%s", dir, strings.Join(args, " "), out)
			}
		}
		code, out := oak(t, "list", "std")
		if code != 0 || !strings.Contains(out, "\nbufio\n\tbytes\n\tstream\n") || !strings.Contains(out, "\nbytes\n") {
			t.Errorf("in %s, oak list std: exit %d\n%s", dir, code, out)
		}
		// The module's own packages are still what the bare commands show.
		if code, out := oak(t, "doc", "geometry.origin"); code != 0 || out != "package example.org/demo/geometry\n    pub origin: fn()->i32\n\n" {
			t.Errorf("in %s, oak doc geometry.origin: exit %d\n%s", dir, code, out)
		}
	}
}
