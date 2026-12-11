package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// Storage declared without a value is zeroed storage on a compiled lane,
// and the interpreter, which both provers evaluate a theorem with and a
// session runs, holds the zero value of its type
// (docs/spec/125-verification.md section 4.4). The corpus holds each case
// of it to `oak vet`, the build and `oak prove` at its defaults
// (regressions/cases/post-review/d99-*.oak, and d113-*.oak for the type of
// a sealed import). This holds both deciders to the same headers, and a
// session to the same values. Found after the review: where the
// interpreter had no zero value for a type it bound the storage to the
// unit value and went on, and `oak prove` refuted, in both modes, theorems
// the built program satisfies; and for the type of a sealed import it left
// them open.

var (
	zeroStorageFrontend = regexp.MustCompile(`(?m)^// frontend: (accept|reject)(?: (OAK-[A-Z][0-9]+))?$`)
	zeroStorageTheorem  = regexp.MustCompile(`(?m)^// prove: (\S+) (\S+)$`)
)

func TestStorageWithoutAValueCasesOnBothProvers(t *testing.T) {
	var cases []string
	for _, of := range []struct {
		label string
		least int
	}{{"d99", 11}, {"d113", 1}} {
		found, err := filepath.Glob(filepath.Join("regressions", "cases", "post-review", of.label+"-*.oak"))
		if err != nil {
			t.Fatal(err)
		}
		if len(found) < of.least {
			t.Fatalf("%d cases of %s in the corpus: some were lost", len(found), strings.ToUpper(of.label))
		}
		cases = append(cases, found...)
	}
	theorems := 0
	for _, path := range cases {
		source, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		if zeroStorageFrontend.FindStringSubmatch(string(source)) == nil {
			t.Fatalf("%s: no frontend line", path)
		}
		// A case that `oak vet` refuses for the compiled lanes states its
		// theorems all the same: `oak prove` is not held to what the code
		// generator lowers.
		stated := zeroStorageTheorem.FindAllStringSubmatch(string(source), -1)
		if len(stated) == 0 {
			t.Fatalf("%s: no theorem is stated", path)
		}
		theorems += len(stated)
		for _, solver := range []string{"go", "oak"} {
			t.Run(strings.TrimSuffix(filepath.Base(path), ".oak")+"/--solver "+solver, func(t *testing.T) {
				code, out := oak(t, "prove", "--solver", solver, "--timeout", "2m", path)
				if code != 0 {
					t.Errorf("exit %d, want 0: every theorem of the case is decided\n%s", code, out)
				}
				for _, theorem := range stated {
					row := regexp.MustCompile(`(?m)^(decided|proved|refuted|open)\s+` + regexp.QuoteMeta(theorem[2]) + `:`).FindStringSubmatch(out)
					if row == nil {
						t.Errorf("no row for %s in\n%s", theorem[2], out)
						continue
					}
					if row[1] != theorem[1] {
						t.Errorf("%s is %s, want %s\n%s", theorem[2], row[1], theorem[1], out)
					}
				}
			})
		}
	}
	if theorems < 46 {
		t.Errorf("the cases state %d theorems: some were lost", theorems)
	}
}

// The session that showed the fault: the sum declared without a value
// printed 1 where its twin, with the value written out, prints 0; `len`
// of a view declared without a value was an error; and a global given in
// one input with its type below it compared unequal to its first variant.
func TestREPLZeroesStorageDeclaredWithoutAValue(t *testing.T) {
	stdout, stderr, status := replSession(t, strings.Join([]string{
		"Under[L: u8]: type = u64 where value != L",
		"Table[M: u8]: type = struct { slot: Under[M], n: u8 }",
		"Holder: type = struct { t: Table[41], n: u8 }",
		"Either: type = Left: Holder | Right",
		"x: Either",
		"x ? | .Left(h) => u32(0) | _ => u32(1)",
		"y: Either = .Left(Holder { t: Table { slot: Under[41](u64(0)), n: 0 }, n: 0 })",
		"y ? | .Left(h) => u32(0) | _ => u32(1)",
		"v: []u8",
		"len(v)",
		`tag: Color \`,
		"Color: type = Red | Green",
		"tag == .Red ? u32(0) | u32(1)",
	}, "\n")+"\n")
	const prompt = "🌳> "
	// After the two lines of the greeting. A type declaration has no
	// answer, so its prompt stands in front of the next one; a binding
	// answers with its type; and the second line of an input that
	// continues has a prompt of its own.
	want := []string{
		prompt + prompt + prompt + prompt + prompt + ": Either",
		prompt + "0",
		prompt + ": Either",
		prompt + "0",
		prompt + ": []u8",
		prompt + "0",
		prompt + "  > " + prompt + "0",
		prompt,
		"Goodbye!",
	}
	if len(stdout) < 2 || strings.Join(stdout[2:], "\n") != strings.Join(want, "\n") {
		t.Errorf("standard output:\n%s\nwant, after the greeting:\n%s", strings.Join(stdout, "\n"), strings.Join(want, "\n"))
	}
	if stderr != "" || status != 0 {
		t.Errorf("exit status %d, standard error:\n%s", status, stderr)
	}
}
