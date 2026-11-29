package main

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"
)

// TestSyntaxErrorsKeepPositionAndCode runs every command that compiles
// source over each case of parser/codes_test.go, as one file and as a
// package directory. The command prints the error as the parser recorded it
// (docs/spec/15-diagnostics.md sections 2 and 10):
//
//	error[OAK-P1xxx]: <path>:<line>:<column>: <message>
//
// The path is the one given on the command line for a file and the file's
// absolute path for a package directory, as for a type error. No output
// carries a bare `parse failed:` line or the fallback code OAK-P0000.
func TestSyntaxErrorsKeepPositionAndCode(t *testing.T) {
	cases := []struct {
		code, input  string
		line, column int // 1-based start of the primary range
	}{
		{"OAK-P1001", "x := foo(1 2)", 1, 12},
		{"OAK-P1002", "x := 1 +", 1, 9},
		{"OAK-P1002", "x := 1 + )", 1, 8},
		{"OAK-P1003", "}", 1, 1},
		{"OAK-P1004", "fn f(): () = {", 1, 14},
		{"OAK-P1005", `s := "hello`, 1, 6},
		{"OAK-P1006", "x := 99999999999999999999999", 1, 6},
		{"OAK-P1006", "x := 2r102", 1, 6},
	}
	for _, tc := range cases {
		t.Run(tc.code+"/"+tc.input, func(t *testing.T) {
			// case.oak is the file; pkg is the same source as a package
			// directory; tests holds it as a test file; shapes is a module
			// package whose mistake is in a file that registers no test, two
			// lines below its package clause.
			root := writeTree(t, map[string]string{
				"case.oak":            tc.input,
				"pkg/main.oak":        tc.input,
				"tests/case_test.oak": tc.input,
				"shapes/lib.oak":      "package shapes\n\n" + tc.input,
				"shapes/ok_test.oak":  "package shapes\n\nimport(testing)\n\nTestOk: (): () {}\n",
			})
			t.Chdir(root)
			out := filepath.Join(root, "out")
			pkg, tests, shapes := filepath.Join(root, "pkg"), filepath.Join(root, "tests"), filepath.Join(root, "shapes")
			for _, run := range []struct {
				args   []string
				file   string
				line   int
				status int
			}{
				{[]string{"build", "-o", out, "case.oak"}, "case.oak", tc.line, 1},
				{[]string{"vet", "case.oak"}, "case.oak", tc.line, 1},
				{[]string{"run", "case.oak"}, "case.oak", tc.line, 1},
				{[]string{"prove", "case.oak"}, "case.oak", tc.line, 2},
				{[]string{"build", "-o", out, pkg}, filepath.Join(pkg, "main.oak"), tc.line, 1},
				{[]string{"vet", pkg}, filepath.Join(pkg, "main.oak"), tc.line, 1},
				{[]string{"run", pkg}, filepath.Join(pkg, "main.oak"), tc.line, 1},
				{[]string{"prove", pkg}, filepath.Join(pkg, "main.oak"), tc.line, 2},
				{[]string{"test", tests}, filepath.Join(tests, "case_test.oak"), tc.line, 2},
				{[]string{"test", shapes}, filepath.Join(shapes, "lib.oak"), tc.line + 2, 2},
			} {
				command := "oak " + strings.Join(run.args, " ")
				status, output := oak(t, run.args...)
				if status != run.status {
					t.Errorf("%s: exit status %d, want %d\n%s", command, status, run.status, output)
				}
				want := fmt.Sprintf("error[%s]: %s:%d:%d: ", tc.code, run.file, run.line, tc.column)
				if !strings.HasPrefix(output, want) && !strings.Contains(output, "\n"+want) {
					t.Errorf("%s: want a line that begins %q, got:\n%s", command, want, output)
				}
				for _, lost := range []string{"parse failed", "OAK-P0000"} {
					if strings.Contains(output, lost) {
						t.Errorf("%s: the output contains %q:\n%s", command, lost, output)
					}
				}
			}
		})
	}
}

// TestDirectiveInSourceIsASyntaxError checks that a REPL directive is not
// source syntax (docs/spec/10-syntax.md section 1): every command rejects a
// file or a package that holds one, with a syntax error at the directive's
// colon, in words that do not name the REPL.
func TestDirectiveInSourceIsASyntaxError(t *testing.T) {
	const source = ":help\nmain: (): i32 = {\n  :typeof 3\n  0\n}\n:exit\n"
	root := writeTree(t, map[string]string{"directives.oak": source, "pkg/main.oak": source})
	t.Chdir(root)
	out := filepath.Join(root, "out")
	pkg := filepath.Join(root, "pkg")
	for _, run := range []struct {
		args []string
		file string
	}{
		{[]string{"build", "-o", out, "directives.oak"}, "directives.oak"},
		{[]string{"vet", "directives.oak"}, "directives.oak"},
		{[]string{"run", "directives.oak"}, "directives.oak"},
		{[]string{"prove", "directives.oak"}, "directives.oak"},
		{[]string{"build", "-o", out, pkg}, filepath.Join(pkg, "main.oak")},
		{[]string{"vet", pkg}, filepath.Join(pkg, "main.oak")},
		{[]string{"run", pkg}, filepath.Join(pkg, "main.oak")},
		{[]string{"prove", pkg}, filepath.Join(pkg, "main.oak")},
	} {
		command := "oak " + strings.Join(run.args, " ")
		status, output := oak(t, run.args...)
		if status == 0 {
			t.Errorf("%s: accepted a source file with REPL directives\n%s", command, output)
		}
		for _, at := range []string{"1:1", "3:3", "6:1"} {
			if want := fmt.Sprintf("error[OAK-P1003]: %s:%s: ", run.file, at); !strings.Contains(output, want) {
				t.Errorf("%s: want a line that begins %q, got:\n%s", command, want, output)
			}
		}
		if strings.Contains(output, "REPL") {
			t.Errorf("%s: the output names the REPL:\n%s", command, output)
		}
	}
}
