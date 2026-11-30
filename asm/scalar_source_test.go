package asm

import (
	"slices"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// The translation miter must distinguish evaluating the adder at 32 and
// 64 bits even when both formula verdicts would merely say "satisfiable".
func TestScalarTranslationCounterexampleConditions(t *testing.T) {
	fn := &ast.FunctionStatement{Name: &ast.Identifier{Value: "claim"}, Parameters: []*ast.FunctionParameter{{Name: &ast.Identifier{Value: "x"}, Type: &ast.Identifier{Value: "u32"}}}}
	x := paramTerm("x", 32)
	add := &term{kind: termBinary, op: "add", width: 32, left: x, right: constTerm(1, 32)}
	wide := &term{kind: termBinary, op: "add", width: 64, left: x, right: constTerm(1, 64)}
	claim := func(v *term) *term {
		return &term{kind: termCmp, op: "ne", width: 1, left: scalarWiden(v, 64), right: constTerm(0, 64)}
	}
	source := CNF{Names: []string{"x"}, claim: claim(add)}
	trapAt := func(v uint64) CNF {
		trap := &term{kind: termCmp, op: "eq", width: 1, left: x, right: constTerm(v, 32)}
		return CNF{claim: source.claim, traps: []*term{trap}}
	}
	for _, tc := range []struct {
		produced CNF
		input    uint64
	}{
		{CNF{claim: claim(wide)}, 0xffffffff},
		{trapAt(17), 17},
		{trapAt(0xffffffff), 0xffffffff}, // The source already returns false here.
	} {
		miter, err := ScalarTranslationCNF(fn, source, tc.produced)
		if err != nil {
			t.Fatal(err)
		}
		if miter.Settled != nil || !miter.Evaluate(map[string]uint64{"x": tc.input}) || miter.Evaluate(map[string]uint64{"x": 0}) {
			t.Fatal("translation mismatch failed to distinguish the changed condition")
		}
	}
}

func TestScalarTranslationComparesTrapDomainsBeforeValues(t *testing.T) {
	fn := &ast.FunctionStatement{Name: &ast.Identifier{Value: "partial"}, Parameters: []*ast.FunctionParameter{
		{Name: &ast.Identifier{Value: "x"}, Type: &ast.Identifier{Value: "u8"}},
	}}
	x := paramTerm("x", 8)
	trapsAt := func(n uint64) *term {
		return &term{kind: termCmp, op: "eq", width: 1, left: x, right: constTerm(n, 8)}
	}
	atEight, atNine := trapsAt(8), trapsAt(9)
	source := CNF{Names: []string{"x"}, claim: constTerm(0, 1), traps: []*term{atEight}}
	for _, tc := range []struct {
		name        string
		claim       *term
		traps       []*term
		differences []uint64
	}{
		{"missing trap even where source returns no true value", source.claim, nil, []uint64{8}},
		{"trap moved", source.claim, []*term{atNine}, []uint64{8, 9}},
		{"extra trap on false", source.claim, []*term{atEight, atNine}, []uint64{9}},
		{"different value only on a shared trap", atEight, []*term{atEight}, nil},
		{"different value on a defined input", atNine, []*term{atEight}, []uint64{9}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			obligation, err := ScalarTranslationCNF(fn, source, CNF{claim: tc.claim, traps: tc.traps})
			if err != nil {
				t.Fatal(err)
			}
			for x := range uint64(256) {
				refuted, trapped := obligation.CounterexampleAt(map[string]uint64{"x": x})
				if trapped || refuted != slices.Contains(tc.differences, x) {
					t.Fatalf("x=%d refuted=%t trapped=%t", x, refuted, trapped)
				}
			}
		})
	}
}
