package main

import (
	"path/filepath"
	"testing"

	"github.com/SCKelemen/oak/internal/indexreading"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/prove"
)

// provedIndexProgram returns what the prover's Go ladder says of each
// theorem of a program of the table of internal/indexreading, written
// below dir, as `oak prove --solver go` compiles and proves it: the
// status and how it was reached.
func provedIndexProgram(t *testing.T, dir string, program indexreading.Program, twin bool) map[string]string {
	t.Helper()
	comp, err := pkgargs.Compilation(filepath.Join(dir, filepath.FromSlash(program.Target(twin))))
	if err != nil {
		t.Fatalf("%s: %v", program.ID, err)
	}
	model, err := comp.WithSyntaxRewrite(prove.Obligations).Check().Get()
	if err != nil {
		t.Fatalf("%s is not accepted: %v", program.ID, err)
	}
	results, err := prove.Theorems(model, 0)
	if err != nil {
		t.Fatalf("%s: %v", program.ID, err)
	}
	said := map[string]string{}
	for _, result := range results {
		said[result.Name] = string(result.Status) + ": " + result.Detail
	}
	return said
}

// A theorem about a value whose name a type of the program has is decided
// as the theorem of the twin is, by the same rung (library request D84).
//
// Each program of internal/indexreading that the checker accepts states,
// for every position its value is read in, that the read gives what the
// built program gives. The prover's first rung evaluates the theorem for
// every case with the interpreter, which read an index expression by its
// own table of declared types (evaluator/index_reading.go). Where the
// value it made of the type stopped nothing, a comparison for equality
// or a pattern with a wildcard, the rung refuted a theorem that every
// build satisfies. Where the evaluation stopped on it, the ladder went on
// to a rung that reads the checker's types and decided there, or left the
// theorem open: a verdict that depends on what the theorem's body looks
// like to a rung that was never meant to be asked.
//
// This holds the ladder to the twin, which declares the type under a name
// of its own: the same status, reached the same way, and decided.
func TestATheoremAboutAValueUnderATypesNameIsDecidedAsItsTwins(t *testing.T) {
	dir := t.TempDir()
	programs := indexreading.Programs()
	if err := indexreading.Write(dir, programs); err != nil {
		t.Fatal(err)
	}
	theorems, byPlace := 0, map[string]int{}
	for _, program := range programs {
		if program.Refusal != "" {
			continue
		}
		named, twin := provedIndexProgram(t, dir, program, false), provedIndexProgram(t, dir, program, true)
		for _, position := range program.Positions {
			theorem := "th_" + position
			theorems++
			byPlace[program.Place]++
			switch {
			case twin[theorem] == "":
				t.Errorf("%s: the twin has no verdict for %s", program.ID, theorem)
			case named[theorem] != twin[theorem]:
				t.Errorf("%s, %s: %s, and of the twin %s", program.ID, theorem, named[theorem], twin[theorem])
			case named[theorem] != string(prove.Decided)+": all 256 cases":
				t.Errorf("%s, %s: %s, want decided by the evaluation of all 256 cases", program.ID, theorem, named[theorem])
			}
		}
	}
	if theorems != 676 {
		t.Errorf("%d theorems of the accepted programs; the table has 676", theorems)
	}
	t.Logf("%d theorems decided as their twins': %v", theorems, byPlace)
}
