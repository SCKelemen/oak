package main

import (
	"regexp"
	"testing"
)

// barePlace is the head of a diagnostic's line whose place names no file:
// `error[OAK-T0901]: 2:6: `.
var barePlace = regexp.MustCompile(`(?m)^((?:error|warning|info)\[OAK-[A-Z]+[0-9]+\]: )([0-9]+:[0-9]+: )`)

// placed states the lines of an expected diagnostic in the file they are
// about: `error[OAK-T0901]: 2:6: ...` becomes `error[OAK-T0901]:
// <file>:2:6: ...`, which is the line a command prints. A place is
// `file:line:column`, the file as the command was given it
// (docs/spec/15-diagnostics.md section 2), for a file as for a directory.
//
// A file given alone used to be named only by the diagnostics of the
// parser, of the loader's rules and of the entry point. One whose only
// imports are import(std) and import(testing) compiled without the package
// loader, which is what stamps a token with its file, so every phase after
// it printed `2:6:` for the file and `<file>:2:6:` for the same file once
// it imported a package by path. The tests that state a line without its
// file say which file where they compare.
func placed(want, file string) string {
	return barePlace.ReplaceAllStringFunc(want, func(head string) string {
		parts := barePlace.FindStringSubmatch(head)
		return parts[1] + file + ":" + parts[2]
	})
}

func TestPlaced(t *testing.T) {
	for _, c := range []struct{ line, want string }{
		{"error[OAK-T0901]: 2:6: variable t\n  = help: x\n", "error[OAK-T0901]: dir/a.oak:2:6: variable t\n  = help: x\n"},
		{"values failed:\nerror[OAK-C0302]: 1:1: variable main\n", "values failed:\nerror[OAK-C0302]: dir/a.oak:1:1: variable main\n"},
		{"error[OAK-C0201]: dir/a.oak:1:1: an executable\n", "error[OAK-C0201]: dir/a.oak:1:1: an executable\n"},
		{"warning[OAK-D0103]: 5:3: loop\nerror[OAK-T1001]: 7:1: x\n", "warning[OAK-D0103]: dir/a.oak:5:3: loop\nerror[OAK-T1001]: dir/a.oak:7:1: x\n"},
	} {
		if got := placed(c.line, "dir/a.oak"); got != c.want {
			t.Errorf("placed(%q) = %q, want %q", c.line, got, c.want)
		}
	}
}
