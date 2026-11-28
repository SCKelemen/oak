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

func TestSelectLanes(t *testing.T) {
	all := []lane{{name: "c"}, {name: "native"}, {name: "wasm"}}
	got, err := selectLanes(all, "wasm, c")
	if err != nil || len(got) != 2 || got[0].name != "c" || got[1].name != "wasm" {
		t.Fatalf("selectLanes(wasm, c) = %v, %v; want [c wasm] in table order", got, err)
	}
	if _, err := selectLanes(all, "c,nope"); err == nil {
		t.Fatal("an unknown lane name must be refused")
	}
	if got, _ := selectLanes(all, ""); len(got) != 3 {
		t.Fatalf("no selection keeps every lane, got %d", len(got))
	}
}

func TestUnmetRequirements(t *testing.T) {
	results := []result{
		{File: "a.oak", Cells: map[string]string{"c": "42", "wasm": "-", "wasip1": "refuse", "native": "trap"}},
		{File: "b.oak", Cells: map[string]string{"c": "7", "wasm": "-", "wasip1": "build-error", "native": "7"}},
	}
	if got := unmetRequirements([]string{"c", "native"}, results); len(got) != 0 {
		t.Fatalf("lanes that ran a program are met, got %v", got)
	}
	got := unmetRequirements([]string{"c", "wasm", "wasip1"}, results)
	if len(got) != 2 || got[0] != "wasm" || got[1] != "wasip1" {
		t.Fatalf("an unavailable lane and one that ran nothing are unmet, got %v", got)
	}
	if got := unmetRequirements(nil, results); len(got) != 0 {
		t.Fatalf("no requirement is met, got %v", got)
	}
}
