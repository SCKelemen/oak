package asm

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// The checker's record in asm.Verify (Function.CheckedTypes;
// docs/spec/94-assembler.md, "The checker's types in the verifier"). The
// compiler attaches the record to a natively lowered body, whose Oak body
// is the program the checker typed. The forms the Oak side declines
// without it (TestVerifyConditionalTypedByItsContext) are decided with it:
// machine code computing the language's value is proven, and machine code
// computing the reading the Oak side used to guess is not.

// checkedFunction parses and checks one Oak function and returns it with
// the checker's record of it.
func checkedFunction(t *testing.T, name, params, result, body string) (*ast.FunctionStatement, *typechecker.TypeEnvironment) {
	t.Helper()
	source := name + ": (" + params + "): " + result + " = " + body + "\n"
	p := parser.New(layout.New(scanner.New(source)))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parse failed: %v\nsource:\n%s", errs, source)
	}
	tc := typechecker.New(object.NewEnvironment())
	tc.CheckProgram(program)
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("typecheck failed: %v\nsource:\n%s", errs, source)
	}
	fn, ok := program.Statements[0].(*ast.FunctionStatement)
	if !ok || fn.Body == nil {
		t.Fatalf("not a function with a body:\n%s", source)
	}
	return fn, tc.Env()
}

// checkedUnit parses and seam-checks the machine side.
func checkedUnit(t *testing.T, name, params, result, asmBody string) *Function {
	t.Helper()
	decl := name + ": (" + params + ") -> " + result
	unit, errs := ParseUnit("v.oakasm", decl+" = {\n"+asmBody+"\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	sig, err := parseSignature(decl)
	if err != nil {
		t.Fatal(err)
	}
	if findings := Check(unit.Functions[0], sig, nil); len(findings) != 0 {
		t.Fatalf("checker: %v", findings)
	}
	return unit.Functions[0]
}

type checkedTypesCase struct {
	name, params, result, body string
	// narrow computes the reading the Oak side guessed from the arms'
	// own type; wide computes the language's value.
	narrow, wide string
}

var checkedTypesCases = []checkedTypesCase{
	{
		name: "negation", params: "a: u8, b: Bool", result: "u16", body: "-(b ? a | a)",
		narrow: "  bind w0 = a\n  bind w1 = b\n  neg w0, w0\n  and w0, w0, #255\n  ret",
		wide:   "  bind w0 = a\n  bind w1 = b\n  and w0, w0, #255\n  neg w0, w0\n  and w0, w0, #65535\n  ret",
	},
	{
		name: "complement", params: "a: u8, b: Bool", result: "u32", body: "^(b ? a | a)",
		narrow: "  bind w0 = a\n  bind w1 = b\n  mvn w0, w0\n  and w0, w0, #255\n  ret",
		wide:   "  bind w0 = a\n  bind w1 = b\n  and w0, w0, #255\n  mvn w0, w0\n  ret",
	},
	{
		name: "left operand of a sum", params: "a: u32, d: u8, c: Bool", result: "u64", body: "(c ? d | d) + a",
		narrow: "  bind w0 = a\n  bind w1 = d\n  bind w2 = c\n  and w1, w1, #255\n  add w0, w1, w0\n  ret",
		wide:   "  bind w0 = a\n  bind w1 = d\n  bind w2 = c\n  and x1, x1, #255\n  mov w0, w0\n  add x0, x1, x0\n  ret",
	},
	{
		name: "left operand of a shift", params: "a: u8, c: Bool", result: "u64", body: "(c ? a | a) << 4",
		narrow: "  bind w0 = a\n  bind w1 = c\n  lsl w0, w0, #4\n  and w0, w0, #255\n  ret",
		wide:   "  bind w0 = a\n  bind w1 = c\n  and x0, x0, #255\n  lsl x0, x0, #4\n  ret",
	},
	{
		name: "literal arms", params: "c: Bool, x: u8", result: "u32", body: "(c ? 200 | 100) + x",
		narrow: "  bind w0 = c\n  bind w1 = x\n  clobber w9, w10\n  mov w9, #200\n  mov w10, #100\n  tst w0, #1\n  csel w9, w9, w10, ne\n  add w0, w9, w1\n  and w0, w0, #255\n  ret",
		wide:   "  bind w0 = c\n  bind w1 = x\n  clobber w9, w10\n  mov w9, #200\n  mov w10, #100\n  tst w0, #1\n  csel w9, w9, w10, ne\n  and w1, w1, #255\n  add w0, w9, w1\n  ret",
	},
	{
		// A conditional of float literals is typed by its context: beside
		// an f32 in an f64 result its arms are f64 and the difference is
		// taken at 64 bits. 0.1 is 0x3fb999999999999a at f64 and
		// 0x3dcccccd at f32.
		name: "float literal arms", params: "c: Bool, b: f32", result: "f64", body: "(c ? 0.1 | 2.5) - b",
		narrow: "  bind w0 = c\n  bind s0 = b\n  clobber w9, s1, s2\n  mov w9, #52429\n  movk w9, #15820, lsl #16\n  fmov s1, w9\n  fmov s2, #2.5\n  tst w0, #1\n  fcsel s1, s1, s2, ne\n  fsub s0, s1, s0\n  fcvt d0, s0\n  ret",
		wide:   "  bind w0 = c\n  bind s0 = b\n  clobber x9, d1, d2\n  mov x9, #39322\n  movk x9, #39321, lsl #16\n  movk x9, #39321, lsl #32\n  movk x9, #16313, lsl #48\n  fmov d1, x9\n  fmov d2, #2.5\n  tst w0, #1\n  fcsel d1, d1, d2, ne\n  fcvt d2, s0\n  fsub d0, d1, d2\n  ret",
	},
}

// With the record attached, the context-typed forms are decided: the
// language's value is proven, the guessed reading is not.
func TestVerifyCheckedTypesDecideContextTypedOperands(t *testing.T) {
	for _, c := range checkedTypesCases {
		t.Run(c.name, func(t *testing.T) {
			verify := func(machine string) Verdict {
				spec, types := checkedFunction(t, "f", c.params, c.result, c.body)
				fn := checkedUnit(t, "f", c.params, c.result, machine)
				fn.CheckedTypes = types
				return Verify(fn, spec, spec.Body)
			}
			if v := verify(c.wide); v.Kind != VerdictProven {
				t.Errorf("%s at the checked type, with the checker's record: want proven, got %s: %s", c.body, v.Kind, v.Message)
			}
			if v := verify(c.narrow); v.Kind == VerdictProven {
				t.Errorf("%s at the arms' own type, with the checker's record: must not be proven, got %s: %s", c.body, v.Kind, v.Message)
			}
		})
	}
}

// The record is keyed by node identity. A body the checker did not type —
// here the same text parsed a second time, as a copy, a rewritten body, or
// a realization is — has no entry under any of its nodes, and the Oak side
// reads it exactly as it reads a body with no record at all: the forms it
// cannot type without the checker stay declined. The record of another
// tree is never borrowed.
func TestVerifyCheckedTypesAreNotBorrowed(t *testing.T) {
	for _, c := range checkedTypesCases {
		t.Run(c.name, func(t *testing.T) {
			_, types := checkedFunction(t, "f", c.params, c.result, c.body)
			unchecked, err := parseSignatureWithBody("f: (" + c.params + ") -> " + c.result + " = " + c.body)
			if err != nil {
				t.Fatal(err)
			}
			if reading := CheckedTypeSpelling(types, unchecked.Body); reading != "" {
				t.Fatalf("the record answered %q for a node the checker did not type", reading)
			}
			for _, machine := range []string{c.wide, c.narrow} {
				bare := checkedUnit(t, "f", c.params, c.result, machine)
				without := Verify(bare, unchecked, unchecked.Body)
				fn := checkedUnit(t, "f", c.params, c.result, machine)
				fn.CheckedTypes = types
				with := Verify(fn, unchecked, unchecked.Body)
				if with.Kind != without.Kind || with.Message != without.Message {
					t.Errorf("%s: a record of other nodes changed the verdict:\n  without: %s: %s\n  with:    %s: %s", c.body, without.Kind, without.Message, with.Kind, with.Message)
				}
				if with.Kind == VerdictProven {
					t.Errorf("%s: proven on a body the checker did not type: %s", c.body, with.Message)
				}
			}
		})
	}
}

// What the verdict cache keys of the record is what the Oak side reads of
// it: the scalar the checker chose for the exact node, nothing for a node
// without an entry or a nil record.
func TestCheckedTypeSpelling(t *testing.T) {
	spec, types := checkedFunction(t, "f", "a: u8, b: Bool", "u16", "-(b ? a | a)")
	negation, ok := spec.Body.(*ast.PrefixExpression)
	if !ok {
		t.Fatalf("body is %T", spec.Body)
	}
	if got := CheckedTypeSpelling(types, negation.Right); got != "u16int" {
		t.Errorf("the conditional under the negation: want the context's u16, got %q", got)
	}
	if got := CheckedTypeSpelling(types, negation); got != "u16int" {
		t.Errorf("the negation: want u16, got %q", got)
	}
	if got := CheckedTypeSpelling(nil, negation); got != "" {
		t.Errorf("no record: want nothing, got %q", got)
	}
	signed, signedTypes := checkedFunction(t, "g", "a: i8", "i8", "a")
	if got := CheckedTypeSpelling(signedTypes, signed.Body); got != "s8int" {
		t.Errorf("an i8 parameter: got %q", got)
	}
	float, floatTypes := checkedFunction(t, "h", "x: f64", "f64", "x")
	if got := CheckedTypeSpelling(floatTypes, float.Body); got != "u64float" {
		t.Errorf("an f64 parameter: got %q", got)
	}
	if got := CheckedTypeSpelling(types, signed.Body); got != "" {
		t.Errorf("another program's record answered %q", got)
	}
}
