package lean

import (
	"reflect"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// The extraction builds the declaration of an instance itself
// (specializeADT) and marks on it the variants the instance excludes, as
// the checker decided them (docs/spec/90-backend.md section 5c).
func TestInstanceOfAnIndexedSumSaysItsVariants(t *testing.T) {
	const source = `
Expr[T]: type =
  | Int: i64   => Expr[i64]
  | Flag: Bool => Expr[Bool]
  | Id: T      => Expr[T]

value: (e: Expr[i64]): i64 = e ?
  | .Int(n) => n
  | .Id(v) => v

main: (): i32 = 0
`
	p := parser.New(layout.New(scanner.New(source)))
	program := p.ParseProgram()
	if errors := p.Errors(); len(errors) != 0 {
		t.Fatalf("parse: %v", errors)
	}
	tc := typechecker.New(object.NewEnvironment())
	tc.CheckProgram(program)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("typecheck: %v", errors)
	}
	var template *ast.ADTType
	for _, statement := range program.Statements {
		if declaration, isADT := statement.(*ast.ADTType); isADT && declaration.Name.Value == "Expr" {
			template = declaration
		}
	}
	instances := tc.ADTInstantiations()
	if len(instances) != 1 || instances[0].MangledName() != "Expr_i64" {
		t.Fatalf("the checker recorded %v, want Expr_i64 alone", instances)
	}
	specialized, ok := specializeADT(tc, template, instances[0])
	if !ok {
		t.Fatal("the instance was not specialized")
	}
	var excluded, all []string
	for _, variant := range specialized.Variants {
		all = append(all, variant.Name.Value)
		if variant.Excluded {
			excluded = append(excluded, variant.Name.Value)
		}
	}
	if !reflect.DeepEqual(all, []string{"Int", "Flag", "Id"}) || !reflect.DeepEqual(excluded, []string{"Flag"}) {
		t.Errorf("Expr_i64 has the variants %v and marks %v; want every variant and Flag marked", all, excluded)
	}
}
