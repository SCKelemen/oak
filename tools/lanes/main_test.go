package main

import "testing"

func TestAgrees(t *testing.T) {
	for _, c := range []struct {
		reference, cell string
		want            bool
	}{
		{"42", "42", true},
		{"42", "41", false},
		{"42", "trap", false},
		{"42", "timeout", false},
		{"timeout", "timeout", true},
		{"timeout", "trap", true},  // a Wasm engine's call stack runs out
		{"timeout", "crash", true}, // a native stack overflow
		{"timeout", "0", false},    // a value where the reference has none
	} {
		if got := agrees(c.reference, c.cell); got != c.want {
			t.Errorf("agrees(%q, %q) = %v, want %v", c.reference, c.cell, got, c.want)
		}
	}
}

func TestExpectedExitFromFileName(t *testing.T) {
	for name, want := range map[string]string{
		"compiler/testdata/syntax/control/break.exit42.oak":     "42",
		"compiler/testdata/syntax/literals/unicode.exit242.oak": "242",
		"golden/records_0_source.oak":                           "",
	} {
		got := ""
		if m := expectedExit.FindStringSubmatch(name); m != nil {
			got = m[1]
		}
		if got != want {
			t.Errorf("%s: expected exit %q, want %q", name, got, want)
		}
	}
}

func TestDeclaresMain(t *testing.T) {
	if !declaresMain.MatchString("x: i32 = 1\nmain: (): i32 = 0\n") {
		t.Error("a top-level main was not found")
	}
	if declaresMain.MatchString("  main: (): i32 = 0\n") {
		t.Error("an indented main is not a top-level declaration")
	}
}
