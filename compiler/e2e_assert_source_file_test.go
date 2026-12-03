package compiler

import (
	"os"
	"path/filepath"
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

// A trapping arithmetic call names the file it was written in, as an
// assertion does. It named the compilation's source, which for a package
// is its directory: the built program of a directory said `oak: arithmetic
// overflow at <the directory>:3`, a call in an imported package named the
// root, and the same program given as its file named the file. The root
// package of one file given alone (WithFile) names its file as the
// command did, for a call and for an assertion alike.
func TestE2ETrappingArithmeticNamesSourceFile(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/traps\noak 0.1.0\n",
		"fuzz/fuzz.oak": `package fuzz

pub next: (n: u8): u8 = {
  u8_trapping_add(n, u8(1))
}
`,
		"main.oak": `package main

import("example.com/traps/fuzz")

main: (): i32 = {
  assert(fuzz.next(u8(40)) == u8(41))
  i32(u8_trapping_add(fuzz.next(u8(39)), u8(1)))
}
`,
	})
	output, err := New().WithPackageDir(root).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	for _, want := range []string{`"fuzz/fuzz.oak", 4 )`, `"main.oak", 7 )`, `"main.oak", 6 )`} {
		if !strings.Contains(output, want) {
			t.Errorf("the site %s is missing from the generated C:\n%s", want, linesContaining(output, "oak_arith_u8_trapping_add("))
		}
	}
	if strings.Contains(output, `"`+root+`", `) {
		t.Errorf("a trap still names the package directory:\n%s", linesContaining(output, `"`+root+`", `))
	}
	if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || code != 41 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}

	// One file given alone: the same program without the package it
	// imports, named as the command names it.
	const alone = "check: (a: u8): u8 {\n  assert(a == u8(40))\n  a\n}\n\nmain: (): i32 = i32(u8_trapping_add(check(u8(40)), u8(1)))\n"
	file := filepath.Join(t.TempDir(), "alone.oak")
	if err := os.WriteFile(file, []byte(alone), 0o644); err != nil {
		t.Fatal(err)
	}
	output, err = New().WithFile(file, alone).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation of the file failed: %v", err)
	}
	for _, want := range []string{sourceNameLiteralForTest(file) + ", 2 )", sourceNameLiteralForTest(file) + ", 6 )"} {
		if !strings.Contains(output, want) {
			t.Errorf("the site %s is missing from the generated C of the file:\n%s\n%s", want, linesContaining(output, "oak_assert("), linesContaining(output, "oak_arith_u8_trapping_add("))
		}
	}
	if strings.Contains(output, `"inline:`) {
		t.Errorf("a trap of the file names an inlined copy for its file:\n%s", linesContaining(output, `"inline:`))
	}
	if code, abnormal := buildPackageAndRun(t, New().WithFile(file, alone)); abnormal || code != 41 {
		t.Fatalf("the file: exit=(%d,%v)", code, abnormal)
	}

	// A bare source, which stamps no token with a file: the joined files
	// of `oak test`, a text a tool compiles. A call the compiler inlines
	// there is a copy with a context of its own, `#inline:check:1`, that
	// names no package and no file, and the generated C took the copy's
	// name for the file: the built program said `oak: assertion failed at
	// inline:check:1:2`, and would have said the same of the addition.
	const bare = "check: (a: u8): u8 {\n  assert(a == u8(40))\n  a\n}\nadd: (a: u8, b: u8): u8 = u8_trapping_add(a, b)\n\nmain: (): i32 = i32(add(check(u8(40)), u8(1)))\n"
	output, err = New().WithSource("bare.oak", bare).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation of the bare source failed: %v", err)
	}
	for _, want := range []string{`"bare.oak", 2 )`, `"bare.oak", 5 )`} {
		if !strings.Contains(output, want) {
			t.Errorf("the site %s is missing from the generated C of the bare source:\n%s\n%s", want, linesContaining(output, "oak_assert("), linesContaining(output, "oak_arith_u8_trapping_add("))
		}
	}
	if strings.Contains(output, `"inline:`) {
		t.Errorf("a trap of the bare source names an inlined copy for its file:\n%s", linesContaining(output, `"inline:`))
	}
	if code, abnormal := buildAndRun(t, "bare", bare); abnormal || code != 41 {
		t.Fatalf("the bare source: exit=(%d,%v)", code, abnormal)
	}
}

// sourceNameLiteralForTest spells a path of plain characters as the C
// string literal the generator writes for it.
func sourceNameLiteralForTest(path string) string {
	return `"` + strings.ReplaceAll(path, `\`, `\\`) + `"`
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
