package typechecker

import (
	"reflect"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// variantExpressionIn is the first variant expression under node, in
// source order.
func variantExpressionIn(node any) *ast.VariantExpression {
	var found *ast.VariantExpression
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		if found != nil {
			return
		}
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			if expr, ok := v.Interface().(*ast.VariantExpression); ok {
				found = expr
				return
			}
			walk(v.Elem())
		case reflect.Struct:
			if v.Type() == reflect.TypeOf(token.Token{}) {
				return
			}
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(node))
	return found
}

// VariantNames reports the declaration of every constructor the checker
// accepted (docs/spec/30-adts-patterns.md sections 1a and 2), with or
// without a symbol. Two constructors have no symbol: one of an
// instantiation whose argument nothing names, an anonymous shape
// (`Opt[{ a: u8 }]`), and a shorthand of a generic sum type that the
// checker resolved with no expected type, as the only sum type that has
// the variant, which is a value of the declaration with no argument given.
// Both used to report nothing, and the interpreter then looked the
// variant's name up among the sum types, where `Gate.Some` beside
// `Opt.Some` left it without an answer.
//
// A shorthand resolved with no expected type to a sum type without
// parameters has the symbol that type is, as it has under an expected
// type: the label finds the sum types of its own package
// (labelNamesSum), and a backend that searched the whole program for the
// variant's name found a second one in another package.
//
// An array, a view, a span and a function type have no name either, and an
// instantiation at one had no symbol until its argument was spelled
// (structural_atoms.go): `Opt[[2]u8]` is `Opt_arr_u8_2`.
func TestVariantNamesReportTheDeclarationWithoutASymbol(t *testing.T) {
	source := `
Opt[T]: type = Some: T | None
Gate: type = Some | Shut
One: type = Shared | Other
Two: type = Shared | Other
Color: type = Red | Green

named: (x: u8): Opt[u8] = .Some(x)
spelled: (x: u8): Opt[[2]u8] = .Some([2]u8{ x, x })
unnamed: (x: u8): Opt[{ a: u8 }] = .Some({ a: x })
gate: (): Gate = .Some
first: (): One = .Shared
second: (): Two = .Shared
inferred: (): Color {
  shade := .Green
  shade
}
bare: (x: u8): u8 {
  empty := .None
  x
}
`
	program := parseProgram(source)
	tc := setupTypeChecker(source)
	// The compiled lanes lay out no anonymous shape (docs/spec/90-backend.md
	// section 5b); the interpreter builds the value, and it is the
	// interpreter that reads a constructor's declaration.
	tc.SetCompiledLaneChecks(false)
	tc.CheckProgram(program)
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("check: %v", errs)
	}
	type names struct {
		symbol, declaration string
	}
	// The interpreter builds a value of the declaration when there is one,
	// and of the symbol otherwise (object.Environment.VariantResolution).
	want := map[string]names{
		"named":    {"Opt_u8", "Opt"},
		"spelled":  {"Opt_arr_u8_2", "Opt"},
		"unnamed":  {"", "Opt"},
		"gate":     {"Gate", ""},
		"first":    {"One", ""},
		"second":   {"Two", ""},
		"inferred": {"Color", ""},
		"bare":     {"", "Opt"},
	}
	seen := 0
	for _, stmt := range program.Statements {
		fn, isFn := stmt.(*ast.FunctionStatement)
		if !isFn || fn.Name == nil {
			continue
		}
		expected, listed := want[fn.Name.Value]
		if !listed {
			continue
		}
		expr := variantExpressionIn(fn.Body)
		if expr == nil {
			t.Fatalf("%s: no variant expression in the body", fn.Name.Value)
		}
		seen++
		symbol, declaration, ok := tc.VariantNames(expr)
		if !ok || symbol != expected.symbol || declaration != expected.declaration {
			t.Errorf("%s: VariantNames(.%s) = %q, %q, %v; want %q, %q, true",
				fn.Name.Value, expr.Variant.Value, symbol, declaration, ok, expected.symbol, expected.declaration)
		}
		// What the backends read is unchanged: a symbol or nothing, never
		// the name of a template (section 1a, "fail closed").
		resolved, hasSymbol := tc.VariantResolution(expr)
		if hasSymbol != (expected.symbol != "") || resolved != expected.symbol {
			t.Errorf("%s: VariantResolution(.%s) = %q, %v; want %q",
				fn.Name.Value, expr.Variant.Value, resolved, hasSymbol, expected.symbol)
		}
	}
	if seen != len(want) {
		t.Fatalf("checked %d of %d functions", seen, len(want))
	}
	// Syntax the checker never visited has no answer.
	unchecked := &ast.VariantExpression{Token: token.Token{Literal: ".", Line: 999, Column: 1}, Variant: &ast.Identifier{Value: "Shared"}}
	if symbol, declaration, ok := tc.VariantNames(unchecked); ok {
		t.Errorf("an unchecked constructor reported %q, %q", symbol, declaration)
	}
}
