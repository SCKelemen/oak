package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
)

// The guard elision of the binary search and the page probe is selected
// only as a proven body (opt.Search.RequireProven; docs/spec/94-assembler.md
// §9 "Loop invariants", "Reads as unknowns"), so the verdicts are pinned
// beside the shapes: a page probe that fell back to evidence would keep
// its guards, and the shape test alone would say only that it did.
func TestNativeShapesSearchVerdictsProven(t *testing.T) {
	model, err := nativeShapeModel("search.oak", nativeSearchProgram)
	if err != nil {
		t.Fatal(err)
	}
	units := map[string]*asm.Function{}
	for _, fn := range model.AsmFunctions {
		units[fn.Name] = fn
	}
	for name, loops := range map[string]string{
		"search":     "2 nested data-dependent loops coupled inductively",
		"page_probe": "3 nested data-dependent loops coupled inductively",
	} {
		verdict, found := model.NativeVerdicts[name]
		if !found {
			t.Fatalf("%s has no verdict", name)
		}
		if verdict.Kind != asm.VerdictProven {
			t.Errorf("%s must be proven, got %s: %s", name, verdict.Kind, verdict.Message)
			continue
		}
		if !strings.Contains(verdict.Message, loops) {
			t.Errorf("%s must be proven by its loops' coupling (%q), got: %s", name, loops, verdict.Message)
		}
	}
	probe, ok := units["page_probe"]
	if !ok || probe.Signature == nil {
		t.Fatal("page_probe was not lowered natively with its signature")
	}
	// The proof is found again every time the selected body is verified:
	// its budgets are counts of nodes, implications and pairings, far from
	// spent here, and not a clock.
	for round := 0; round < 5; round++ {
		if verdict := asm.Verify(probe, probe.Signature, verifiedBody(probe, probe.Signature)); verdict.Kind != asm.VerdictProven {
			t.Fatalf("round %d: the selected page_probe must be proven again, got %s: %s", round, verdict.Kind, verdict.Message)
		}
	}
}

// A page probe whose machine code decides one of its tests the other way
// is not the Oak body, and reading the keys as unknowns must not make it
// look like one: every such body is refused a proof.
func TestNativeShapesSearchWrongBranchIsNotProven(t *testing.T) {
	model, err := nativeShapeModel("search.oak", nativeSearchProgram)
	if err != nil {
		t.Fatal(err)
	}
	var probe *asm.Function
	for _, fn := range model.AsmFunctions {
		if fn.Name == "page_probe" {
			probe = fn
		}
	}
	if probe == nil || probe.Signature == nil {
		t.Fatal("page_probe was not lowered natively with its signature")
	}
	if verdict := model.NativeVerdicts["page_probe"]; verdict.Kind != asm.VerdictProven {
		t.Fatalf("page_probe must be proven before its mutants mean anything, got %s: %s", verdict.Kind, verdict.Message)
	}
	negated := map[string]string{"eq": "ne", "ne": "eq", "hs": "lo", "lo": "hs", "hi": "ls", "ls": "hi", "ge": "lt", "lt": "ge", "gt": "le", "le": "gt"}
	mutants := 0
	for at, item := range probe.Items {
		ins, isIns := item.(asm.Instruction)
		if !isIns || ins.Mnemonic != "b." || negated[ins.Cond] == "" {
			continue
		}
		changed := *probe
		changed.Items = append([]asm.Item(nil), probe.Items...)
		ins.Cond = negated[ins.Cond]
		changed.Items[at] = ins
		mutants++
		verdict := asm.Verify(&changed, probe.Signature, verifiedBody(probe, probe.Signature))
		if verdict.Kind == asm.VerdictProven {
			t.Errorf("page_probe with the branch at line %d taken on %q instead was proven: %s", ins.Line, ins.Cond, verdict.Message)
		}
		t.Logf("line %d taken on %q instead: %s", ins.Line, ins.Cond, verdict.Kind)
	}
	if mutants < 4 {
		t.Fatalf("expected the page probe's loop and comparison branches to mutate, found %d", mutants)
	}
}
