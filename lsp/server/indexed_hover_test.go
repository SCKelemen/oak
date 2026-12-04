package server

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The hover of a sum type shows its declaration. For an indexed sum type
// that includes each constructor's result, which says which instances
// have the variant (docs/spec/30-adts-patterns.md section 9): without it
// the hover of Expr read as a sum type every instance of which is an Int,
// a Flag or an Id.
func TestHoverOfAnIndexedSumShowsTheResults(t *testing.T) {
	const source = `Expr[T]: type =
  | Int: i64   => Expr[i64]
  | Flag: Bool => Expr[Bool]
  | Id: T      => Expr[T]
  | Unit

Plain: type = Dot | Line: i32
`
	p := parser.New(layout.New(scanner.New(source)))
	program := p.ParseProgram()
	if errors := p.Errors(); len(errors) != 0 {
		t.Fatalf("parse: %v", errors)
	}
	want := map[string]string{
		"Expr":  "Expr[T]: type = Int: i64 => Expr[i64] | Flag: Bool => Expr[Bool] | Id: T => Expr[T] | Unit",
		"Plain": "Plain: type = Dot | Line: i32",
	}
	seen := 0
	for _, statement := range program.Statements {
		declaration, isADT := statement.(*ast.ADTType)
		if !isADT {
			continue
		}
		seen++
		if got := formatADTHeader(declaration); got != want[declaration.Name.Value] {
			t.Errorf("the hover of %s is %q, want %q", declaration.Name.Value, got, want[declaration.Name.Value])
		}
	}
	if seen != 2 {
		t.Fatalf("found %d sum types, want 2", seen)
	}
}
