package asm

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// A sum type's value stored through a span is the tag and the bytes its
// variants share. The model keeps one memory for each leaf, and gave the
// payloads of two variants at one place two memories: the Oak side wrote
// the payload to one and zero to the other, the machine side, which finds
// one leaf at a place, wrote one. So a correct store of `.Circle(6)`
// disagreed with its Oak body, and a build with one was refused
// (docs/spec/94-assembler.md §9, "A sum type stored through a span"). The
// leaves of one place have one memory now. The right store is proven, and
// a store that differs from it in the tag, in the payload, or in what it
// leaves in the payload's bytes of a variant without one, is a mismatch.
func TestVerifyUnionStoredThroughASpan(t *testing.T) {
	program := "Shape: type =\n  | Circle: i32\n  | Square: i32\n  | Empty\n"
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
	composites := map[string]Composite{"Shape": {Size: 8, Fields: []CompositeField{
		{Name: "tag", Offset: 0, Size: 4, Scalar: "u32"},
		{Name: "Circle", Offset: 4, Size: 4, Scalar: "i32"},
		{Name: "Square", Offset: 4, Size: 4, Scalar: "i32"},
	}, Variants: map[string]int64{"Circle": 0, "Square": 1, "Empty": 2}}}
	verify := func(t *testing.T, decl, asmBody, oakBody string) Verdict {
		t.Helper()
		unit, errs := ParseUnit("v.oakasm", decl+" = {\n"+asmBody+"\n}\n")
		if len(errs) != 0 {
			t.Fatal(errs)
		}
		sig, err := parseSignature(decl)
		if err != nil {
			t.Fatal(err)
		}
		fn := unit.Functions[0]
		fn.Composites = composites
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
	// The element's eight bytes in x9 (the tag low, the payload high),
	// stored whole under the bounds check, as the lane emits it.
	store := func(setup ...string) string {
		return "  bind x0, w1 = items\n  clobber x9, x10\n  cmp w1, #1\n  b.lo trap\n" + strings.Join(setup, "\n") + "\n  str x9, [x0]\n  ret\ntrap:\n  brk #1"
	}
	const decl = "set: (items: [*]Shape) -> ()"
	circle6 := store("  movz x9, #6, lsl #32")
	cases := []struct {
		name, asm, oak string
		want           VerdictKind
	}{
		{"circle", circle6, "{ items[0] = .Circle(6) }", VerdictProven},
		{"square", store("  movz x9, #1", "  movk x9, #7, lsl #32"), "{ items[0] = .Square(7) }", VerdictProven},
		{"empty", store("  movz x9, #2"), "{ items[0] = .Empty }", VerdictProven},
		// Two stores, the tag and then the payload, are the same bytes.
		{"circle in two stores", "  bind x0, w1 = items\n  clobber x9, x10\n  cmp w1, #1\n  b.lo trap\n  mov w9, wzr\n  str w9, [x0]\n  movz w9, #6\n  str w9, [x0, #4]\n  ret\ntrap:\n  brk #1", "{ items[0] = .Circle(6) }", VerdictProven},
		{"another payload", store("  movz x9, #5, lsl #32"), "{ items[0] = .Circle(6) }", VerdictMismatch},
		{"another tag", store("  movz x9, #1", "  movk x9, #6, lsl #32"), "{ items[0] = .Circle(6) }", VerdictMismatch},
		{"the tag alone", "  bind x0, w1 = items\n  clobber x9, x10\n  cmp w1, #1\n  b.lo trap\n  mov w9, wzr\n  str w9, [x0]\n  ret\ntrap:\n  brk #1", "{ items[0] = .Circle(6) }", VerdictMismatch},
		{"the payload alone", "  bind x0, w1 = items\n  clobber x9, x10\n  cmp w1, #1\n  b.lo trap\n  movz w9, #6\n  str w9, [x0, #4]\n  ret\ntrap:\n  brk #1", "{ items[0] = .Circle(6) }", VerdictMismatch},
		// A variant without a payload leaves zero in the shared bytes: the
		// lane fills the value before it writes the tag. A body that
		// leaves what was there is another memory.
		{"empty over a payload", "  bind x0, w1 = items\n  clobber x9, x10\n  cmp w1, #1\n  b.lo trap\n  movz w9, #2\n  str w9, [x0]\n  ret\ntrap:\n  brk #1", "{ items[0] = .Empty }", VerdictMismatch},
		{"no store", "  bind x0, w1 = items\n  cmp w1, #1\n  b.lo trap\n  ret\ntrap:\n  brk #1", "{ items[0] = .Circle(6) }", VerdictMismatch},
	}
	for _, tc := range cases {
		if v := verify(t, decl, tc.asm, tc.oak); v.Kind != tc.want {
			t.Errorf("%s: want %s, got %s: %s", tc.name, tc.want, v.Kind, v.Message)
		} else {
			t.Logf("%s: %s: %s", tc.name, v.Kind, v.Message)
		}
	}
}
