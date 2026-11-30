package compiler

import (
	"strings"
	"testing"
)

// F21: an assertion in a multi-package program is attributed to its own
// source file, spelled relative to the package directory, not to the root
// package's directory.
func TestE2EAssertNamesSourceFile(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/traps\noak 0.1.0\n",
		"fuzz/fuzz.oak": `package fuzz

pub check: (n: u32): u32 = {
  assert(n < u32(100))
  n + u32(1)
}
`,
		"main.oak": `package main

import("example.com/traps/fuzz")

main: (): i32 = {
  assert(fuzz.check(u32(40)) == u32(41))
  41
}
`,
	})
	output, err := New().WithPackageDir(root).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	for _, want := range []string{`"fuzz/fuzz.oak", 4`, `"main.oak", 6`} {
		if !strings.Contains(output, want) {
			t.Fatalf("assertion site %s missing from the generated C:\n%s", want, linesContaining(output, "oak_assert("))
		}
	}
	if strings.Contains(output, `"`+root+`", `) {
		t.Fatalf("an assertion still names the package directory:\n%s", linesContaining(output, "oak_assert("))
	}
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 41 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

// An assertion in a generic function of an imported package is attributed
// to the function's source file, as one in a plain function is. The tokens
// of a specialization carry the template's stamp and the instance after it
// (`package#file|instance`), and the C backend took everything after the
// `#` for the file: the program reported "oak: assertion failed at
// <stdlib>/rings.oak|rings__mpsc_upublish_u32:599", and a #line directive
// named a file that does not exist.
func TestE2EAssertInGenericFunctionNamesSourceFile(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/traps\noak 0.1.0\n",
		"fuzz/fuzz.oak": `package fuzz

pub check[T]: (n: T, limit: T): T = {
  assert(n < limit)
  n
}
`,
		"main.oak": `package main

import("example.com/traps/fuzz")

main: (): i32 = {
  assert(fuzz.check[u32](u32(41), u32(100)) == u32(41))
  41
}
`,
	})
	output, err := New().WithPackageDir(root).WithLineDirectives().EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	for _, want := range []string{`"fuzz/fuzz.oak", 4`, `"main.oak", 6`, `#line 4 "fuzz/fuzz.oak"`} {
		if !strings.Contains(output, want) {
			t.Fatalf("%s missing from the generated C:\n%s\n%s", want, linesContaining(output, "oak_assert("), linesContaining(output, "#line "))
		}
	}
	for _, line := range strings.Split(linesContaining(output, "oak_assert(")+"\n"+linesContaining(output, "#line "), "\n") {
		if strings.Contains(line, ".oak|") {
			t.Errorf("a source position names the instance after the file: %s", line)
		}
	}
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 41 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

func linesContaining(text, needle string) string {
	var out []string
	for _, line := range strings.Split(text, "\n") {
		if strings.Contains(line, needle) {
			out = append(out, line)
		}
	}
	return strings.Join(out, "\n")
}
