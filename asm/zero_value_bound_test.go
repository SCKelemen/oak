package asm

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// The lowering builds a zero value leaf by leaf, a sum with the payload of
// every variant, so a type decided how much it allocated: a theorem that
// made `Big.Not`, where Big has a variant of 2^64 bytes, held 22 GB after
// twelve seconds and did not finish. Past zeroValueLeaves the lowering
// declines the theorem with the type and the bound
// (docs/spec/125-verification.md section 4.3).

// zeroBoundFixture checks a program and returns what the decider is given:
// its functions and its record and sum declarations (prove.declarationsOf).
func zeroBoundFixture(t *testing.T, source string) (map[string]*ast.FunctionStatement, Declarations) {
	t.Helper()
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
	functions := map[string]*ast.FunctionStatement{}
	decls := Declarations{CheckedTypes: tc.Env(), Records: map[string]*ast.RecordLiteral{}, ADTs: map[string]*ast.ADTType{}}
	for _, stmt := range program.Statements {
		switch declaration := stmt.(type) {
		case *ast.FunctionStatement:
			if declaration.Name != nil {
				functions[declaration.Name.Value] = declaration
			}
		case *ast.ADTType:
			if declaration.Name == nil || len(declaration.TypeParams) != 0 || declaration.Refinement != nil {
				continue
			}
			if len(declaration.Variants) == 1 && declaration.Variants[0].Literal != nil {
				if literal, isRecord := declaration.Variants[0].Literal.(*ast.RecordLiteral); isRecord {
					decls.Records[declaration.Name.Value] = literal
					continue
				}
			}
			decls.ADTs[declaration.Name.Value] = declaration
		}
	}
	return functions, decls
}

// The lowering and the interpreter decline at one number, stated once.
func TestZeroValueBoundIsTheInterpreters(t *testing.T) {
	if zeroValueLeaves != evaluator.ZeroValueLeaves {
		t.Fatalf("the lowering builds %d leaves and the interpreter %d: docs/spec/125-verification.md section 4.3 gives one bound", uint64(zeroValueLeaves), uint64(evaluator.ZeroValueLeaves))
	}
}

func TestZeroLeavesCountsWhatZeroValueBuilds(t *testing.T) {
	u8 := &oakType{kind: oakScalar, width: 8}
	u32 := &oakType{kind: oakScalar, width: 32}
	row := &oakType{kind: oakArray, elem: u8, length: 256}
	record := &oakType{kind: oakRecord, name: "R", fields: []oakField{{name: "row", typ: row}, {name: "n", typ: u32}}}
	sum := &oakType{kind: oakADT, name: "S", variants: []oakVariant{{name: "Has", tag: 0, payload: row}, {name: "Not", tag: 1}, {name: "Rec", tag: 2, payload: record}}}
	// count is what zeroLeaves counts, read off a built value: its
	// scalars, and one for an element that has none.
	var count func(v *oakValue) uint64
	count = func(v *oakValue) uint64 {
		if v.scalar != nil {
			return 1
		}
		total := uint64(0)
		for _, field := range v.fields {
			total += count(field)
		}
		for _, element := range v.elems {
			total += max(1, count(element))
		}
		return total
	}
	for name, tt := range map[string]struct {
		typ  *oakType
		want uint64
	}{
		"a scalar":         {u8, 1},
		"an array":         {row, 256},
		"a nested array":   {&oakType{kind: oakArray, elem: row, length: 16}, 4096},
		"a record":         {record, 257},
		"a sum":            {sum, 1 + 256 + 257},
		"an array of sums": {&oakType{kind: oakArray, elem: sum, length: 3}, 3 * 514},
		"an array of none": {&oakType{kind: oakArray, elem: u8, length: 0}, 0},
		// An element with no leaf is still built, once for each index.
		"an array of a void": {&oakType{kind: oakArray, elem: &oakType{kind: oakRecord, name: "E"}, length: 9}, 9},
	} {
		if got := zeroLeaves(tt.typ); got != tt.want {
			t.Errorf("%s: zeroLeaves = %d, want %d", name, got, tt.want)
		}
		if built := count(zeroValue(tt.typ)); built != tt.want {
			t.Errorf("%s: zeroValue builds %d leaves, and zeroLeaves counts %d", name, built, tt.want)
		}
	}
	// The count saturates: 2^64 leaves are one more than the bound, not 0.
	huge := u8
	for range 4 {
		huge = &oakType{kind: oakArray, elem: huge, length: 65536}
	}
	if got := zeroLeaves(huge); got != zeroValueLeaves+1 {
		t.Fatalf("zeroLeaves of 2^64 leaves = %d, want one past the bound", got)
	}
	atBound := &oakType{kind: oakArray, elem: row, length: zeroValueLeaves / 256}
	if got := zeroLeaves(atBound); got != zeroValueLeaves {
		t.Fatalf("zeroLeaves at the bound = %d, want %d", got, uint64(zeroValueLeaves))
	}
	value, reason, ok := zeroValueWithin(huge)
	if ok || value != nil || reason != "a value of [65536][65536][65536][65536]u8 with more than 16777216 leaves" {
		t.Fatalf("zeroValueWithin(2^64 leaves) = (%v, %q, %v), want the decline with the type and the bound", value, reason, ok)
	}
	if value, reason, ok := zeroValueWithin(record); !ok || reason != "" || count(value) != 257 {
		t.Fatalf("zeroValueWithin(R) = (%v, %q, %v), want the value", value, reason, ok)
	}
}

// The decider declines a theorem whose lowering would build a value over
// the bound, and says why; it does not decide it. The same theorems with
// small values are proven.
func TestTheoremOverTheZeroValueBoundIsDeclined(t *testing.T) {
	const huge = "[65536][65536][65536][65536]u8"
	for name, tt := range map[string]struct {
		source string
		// reason is what the undecided theorem says of the huge type.
		reason string
	}{
		// The 22 GB theorem: the value of a sum carries every variant's
		// payload beside its tag.
		"a variant of a sum with a huge payload": {
			source: `
Big: type =
  | Has: SIZE
  | Not

empty: (b: Big): u8 = b ?
  | .Has(cells) => u8(0)
  | .Not => u8(1)

claim: theorem (x: u8) { empty(.Not) + x == x + u8(1) }
`,
			reason: "a value of Big with more than 16777216 leaves",
		},
		"a local without a value": {
			source: `
probe: (): u8 {
  a: SIZE
  a[0][0][0][0]
}

claim: theorem (x: u8) { probe() + x == x }
`,
			reason: "a value of " + huge + " with more than 16777216 leaves",
		},
	} {
		t.Run(name, func(t *testing.T) {
			functions, decls := zeroBoundFixture(t, strings.ReplaceAll(tt.source, "SIZE", huge))
			declined := DecideTheoremWith(functions["claim"], functions, nil, decls)
			if declined.Kind != DecisionUndecided || !strings.Contains(declined.Message, tt.reason) {
				t.Fatalf("over the bound: %v (%s), want undecided with %q", declined.Kind, declined.Message, tt.reason)
			}
			functions, decls = zeroBoundFixture(t, strings.ReplaceAll(tt.source, "SIZE", "[2][2][2][2]u8"))
			if small := DecideTheoremWith(functions["claim"], functions, nil, decls); small.Kind != DecisionProven {
				t.Fatalf("with a small value: %v (%s), want proven", small.Kind, small.Message)
			}
		})
	}
}

// A record that holds a large byte array in the result area is what the
// span model is for, and a theorem over one is proven, as it was before
// the bound.
func TestTheoremOverARecordWithALargeByteArrayIsProven(t *testing.T) {
	functions, decls := zeroBoundFixture(t, `
Frame: type = struct { data: [65536]u8, n: u32 }

fill: (seed: u8): Frame {
  out: Frame
  out.n = u32(seed)
  out
}

keeps: theorem (seed: u8) { fill(seed).n == u32(seed) }
`)
	if d := DecideTheoremWith(functions["keeps"], functions, nil, decls); d.Kind != DecisionProven {
		t.Fatalf("a record with a [65536]u8 field: %v (%s), want proven", d.Kind, d.Message)
	}
}

// A field the lowering models as a span memory is not built and not
// counted (declareSpanFields): the local in the result area takes a byte
// array of 2^25 elements, more leaves than the bound when each is counted,
// and the other fields are the leaves. A field that stays leaves is
// counted, and one over the bound declines the local.
func TestSpanFieldIsNotCountedAgainstTheZeroValueBound(t *testing.T) {
	resultSlot := func(t *testing.T, fields string) (*oakLowering, *ast.VariableDeclaration) {
		t.Helper()
		functions, decls := zeroBoundFixture(t, "Frame: type = struct { "+fields+" }\n\nfill: (seed: u8): Frame {\n  out: Frame\n  out.n = u32(seed)\n  out\n}\n")
		fill := functions["fill"]
		lo := newLowering(fill)
		lo.records, lo.adts = decls.Records, decls.ADTs
		lo.returnSlot = "out"
		return lo, fill.Body.(*ast.BlockExpression).Block.Statements[0].(*ast.VariableDeclaration)
	}
	t.Run("a span field of 2^25 bytes", func(t *testing.T) {
		lo, out := resultSlot(t, "data: [33554432]u8, n: u32")
		if reason, ok := lo.declareLocal(out); !ok {
			t.Fatalf("declareLocal declined the result area: %s", reason)
		}
		agg := lo.locals["out"].agg
		if data := agg.fields["data"]; data == nil || data.span != "out.data" || len(data.elems) != 0 {
			t.Fatalf("the byte array must be the span memory out.data, with no leaf built: %+v", data)
		}
		if n := agg.fields["n"]; n == nil || n.scalar == nil {
			t.Fatalf("the other field must be a leaf: %+v", n)
		}
	})
	t.Run("a field of leaves over the bound", func(t *testing.T) {
		lo, out := resultSlot(t, "data: [33554432]u8, grid: [65536][65536]u8, n: u32")
		reason, ok := lo.declareLocal(out)
		if ok || reason != "a value of Frame with more than 16777216 leaves" {
			t.Fatalf("declareLocal = (%q, %v), want the decline with the type and the bound", reason, ok)
		}
	})
}
