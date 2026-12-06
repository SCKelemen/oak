package asm

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// verifyWithRefinements verifies a unit against an Oak body that
// constructs refinements the program declares.
func verifyWithRefinements(t *testing.T, program, decl, oakBody, asmBody string) Verdict {
	t.Helper()
	p := parser.New(layout.New(scanner.New(program)))
	parsed := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatal(errs)
	}
	adts := map[string]*ast.ADTType{}
	for _, stmt := range parsed.Statements {
		if d, isADT := stmt.(*ast.ADTType); isADT {
			adts[d.Name.Value] = d
		}
	}
	unit, errs := ParseUnit("v.oakasm", decl+" = {\n"+asmBody+"\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	sig, err := parseSignature(decl)
	if err != nil {
		t.Fatal(err)
	}
	fn := unit.Functions[0]
	fn.ADTs = adts
	if findings := Check(fn, sig, nil); len(findings) != 0 {
		t.Fatalf("checker: %v", findings)
	}
	spec, err := parseSignatureWithBody(decl + " = " + oakBody)
	if err != nil {
		t.Fatal(err)
	}
	return Verify(fn, sig, spec.Body)
}

// A handwritten unit over a refinement's construction was taken on trust
// whatever it computed: the unit verifier did not read the construction,
// so a unit that masks to eight bits stood for `Small(n)` (the value 1 at
// 257, and no trap at 300) and was built
// (docs/spec/94-assembler.md §9, "A refinement's construction in a
// unit"). The construction is its argument at the base's width and a trap
// where the predicate fails.
func TestVerifyUnitOverARefinementsConstruction(t *testing.T) {
	const program = "Small: type = u16 where value < 300\n"
	const decl = "construct: (n: u16) -> u16"
	const right = "  bind w0 = n\n  and w0, w0, #0xffff\n  cmp w0, #300\n  b.hs trap\n  ret\ntrap:\n  brk #1"
	if v := verifyWithRefinements(t, program, decl, "Small(n)", right); v.Kind != VerdictProven {
		t.Errorf("the construction with its guard: want proven, got %s: %s", v.Kind, v.Message)
	}
	for _, c := range []struct{ name, asm, want string }{
		{"a mask to eight bits", "  bind w0 = n\n  and w0, w0, #255\n  ret", "disagrees"},
		{"the value without the guard", "  bind w0 = n\n  ret", "Oak traps where the machine yields"},
		{"a guard one too far", "  bind w0 = n\n  and w0, w0, #0xffff\n  cmp w0, #301\n  b.hs trap\n  ret\ntrap:\n  brk #1", "Oak traps where the machine yields"},
		{"a guard one too near", "  bind w0 = n\n  and w0, w0, #0xffff\n  cmp w0, #299\n  b.hs trap\n  ret\ntrap:\n  brk #1", "the machine traps where Oak yields"},
	} {
		v := verifyWithRefinements(t, program, decl, "Small(n)", c.asm)
		if v.Kind != VerdictMismatch || !strings.Contains(v.Message, c.want) {
			t.Errorf("%s: want a mismatch (%s), got %s: %s", c.name, c.want, v.Kind, v.Message)
		}
	}
}

// A declaration that reaches the verifier under a primitive's own
// spelling is still set aside whole: the root's declaration stands under
// a spelling of its own (ast.GivenUpName), but a tree built by hand, or a
// declaration no pass renamed, may carry the builtin's, and there a call
// `u8(n)` cannot be told from the builtin's by its spelling
// (docs/spec/94-assembler.md §9, "A refinement named like a primitive").
func TestVerifyKeepsTheGuardForAPrimitivesSpelling(t *testing.T) {
	const program = "u8: type = u16 where value < 300\n"
	const decl = "construct: (n: u16) -> u16"
	for _, unit := range []string{
		"  bind w0 = n\n  and w0, w0, #255\n  ret",
		"  bind w0 = n\n  and w0, w0, #0xffff\n  cmp w0, #300\n  b.hs trap\n  ret\ntrap:\n  brk #1",
	} {
		v := verifyWithRefinements(t, program, decl, "u8(n)", unit)
		if v.Kind != VerdictTrusted || !strings.Contains(v.Message, "the refinement u8 shadowing a primitive") {
			t.Errorf("want the guard's refusal, got %s: %s", v.Kind, v.Message)
		}
	}
}
