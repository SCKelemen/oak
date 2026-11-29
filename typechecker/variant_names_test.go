package typechecker

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// VariantNames reports the symbol the checker resolved a constructor to
// and, when that symbol is an instantiation of a generic sum type, the
// declaration it instantiates (docs/spec/30-adts-patterns.md section 1a).
// The interpreter holds the declaration, so the second name is the one it
// builds the value of (object.Environment.SetCheckedTypes).
//
// The cases are the ones a reading of the symbol's text gets wrong
// (docs/spec/20-types.md section 11.2): Label[A, B] and Label_A[B] share
// the spelling `Label_A_B`, the source declares a `Wrap_u8` of its own
// beside Wrap[u8], and Wrap[Wrap[u8]] nests an allocated symbol in its own.
func TestVariantNamesReportTheDeclarationOfAnInstantiation(t *testing.T) {
	source := `
A: type = First | Last
B: type = Early | Late
Label[P, Q]: type = Small: u8 | None
Label_A[T]: type = Large: u16 | Missing
Wrap[T]: type = Item: T | Empty
Wrap_u8: type = Local | Other

one: (): Label[A, B] = .Small(u8(4))
two: (): Label_A[B] = .Large(u16(6))
sum: (): Wrap[u8] = .Item(u8(5))
nested: (): Wrap[Wrap[u8]] = .Item(sum())
local: (): Wrap_u8 = .Local
`
	program := parseProgram(source)
	tc := setupTypeChecker(source)
	tc.CheckProgram(program)
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("check: %v", errs)
	}
	// Each function's body is one constructor. A constructor of a generic
	// sum type has a declaration, the template; `local` builds a value of
	// a plain sum type, whose symbol is its declaration and needs no other.
	declarations := map[string]string{"one": "Label", "two": "Label_A", "sum": "Wrap", "nested": "Wrap", "local": ""}
	symbols := map[string]string{}
	for _, stmt := range program.Statements {
		fn, isFn := stmt.(*ast.FunctionStatement)
		if !isFn || fn.Name == nil {
			continue
		}
		constructor, isConstructor := fn.Body.(*ast.VariantExpression)
		if !isConstructor {
			continue
		}
		want, expected := declarations[fn.Name.Value]
		if !expected {
			t.Fatalf("%s: a constructor the test does not expect", fn.Name.Value)
		}
		symbol, declaration, resolved := tc.VariantNames(constructor)
		if !resolved || declaration != want {
			t.Errorf("%s: VariantNames(.%s) = %q, %q, %v; want the declaration %q", fn.Name.Value, constructor.Variant.Value, symbol, declaration, resolved, want)
		}
		// The symbol is the one the backends are handed.
		if emitted, ok := tc.VariantResolution(constructor); !ok || emitted != symbol {
			t.Errorf("%s: VariantResolution(.%s) = %q, %v; VariantNames gave the symbol %q", fn.Name.Value, constructor.Variant.Value, emitted, ok, symbol)
		}
		symbols[fn.Name.Value] = symbol
	}
	if len(symbols) != len(declarations) {
		t.Fatalf("resolved %d constructors, want %d: %v", len(symbols), len(declarations), symbols)
	}
	// The fixture holds what it claims: the two tuples that share a
	// spelling have two symbols, Wrap[u8] did not take the name the source
	// declared, and the plain sum type kept it.
	if symbols["one"] == symbols["two"] {
		t.Errorf("Label[A, B] and Label_A[B] share the symbol %q", symbols["one"])
	}
	if symbols["sum"] == "Wrap_u8" {
		t.Errorf("Wrap[u8] took the name of the declared type Wrap_u8")
	}
	if symbols["local"] != "Wrap_u8" {
		t.Errorf("a constructor of the declared Wrap_u8 resolved to %q", symbols["local"])
	}
	// An expression the checker never typed has no names.
	unchecked := &ast.VariantExpression{Token: token.Token{Literal: ".", Line: 999, Column: 1}, Variant: &ast.Identifier{Value: "Item"}}
	if symbol, declaration, resolved := tc.VariantNames(unchecked); resolved || symbol != "" || declaration != "" {
		t.Errorf("an unchecked constructor reported %q, %q, %v", symbol, declaration, resolved)
	}
}
