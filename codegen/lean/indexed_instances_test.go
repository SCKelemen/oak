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

// The extraction states, for each variant an instance has, the payload a
// construction and an arm are checked against: a result that names a
// parameter at another place than its own gives the payload the argument
// of that place (docs/spec/90-backend.md section 5c). It substituted the
// arguments in the declaration's order, which makes the payload of Swap
// in Rel[u8, i64] a u8.
func TestInstanceWhoseResultMovesAParameterIsExtractedAsItIsTyped(t *testing.T) {
	const source = `
Rel[A, B]: type =
  | Both: B => Rel[A, B]
  | Swap: A => Rel[B, A]

Tri[A, B, C]: type =
  | Keep: A  => Tri[A, B, C]
  | Left: A  => Tri[B, C, A]
  | Right: A => Tri[C, A, B]

use: (r: Rel[u8, i64], w: Rel[i64, u8], t: Tri[u8, u16, u32]): i32 = 0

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
	templates := map[string]*ast.ADTType{}
	for _, statement := range program.Statements {
		if declaration, isADT := statement.(*ast.ADTType); isADT {
			templates[declaration.Name.Value] = declaration
		}
	}
	want := map[string]map[string]string{
		"Rel_u8_i64":     {"Both": "i64", "Swap": "i64"},
		"Rel_i64_u8":     {"Both": "u8", "Swap": "u8"},
		"Tri_u8_u16_u32": {"Keep": "u8", "Left": "u32", "Right": "u16"},
	}
	seen := 0
	for _, instance := range tc.ADTInstantiations() {
		payloads := want[instance.MangledName()]
		if payloads == nil {
			continue
		}
		seen++
		specialized, ok := specializeADT(tc, templates[instance.ADT], instance)
		if !ok {
			t.Fatalf("%s was not specialized", instance.MangledName())
		}
		for _, variant := range specialized.Variants {
			stated := tc.SourceSpellingOfTypeExpression(variant.Payload)
			if stated != payloads[variant.Name.Value] {
				t.Errorf("%s.%s is extracted with a payload %s, want %s", instance.MangledName(), variant.Name.Value, stated, payloads[variant.Name.Value])
			}
			checked, has := tc.VariantPayload(instance.MangledName(), variant.Name.Value)
			if !has || tc.SourceSpelling(checked) != stated {
				t.Errorf("%s.%s: the checker types the payload %v and the extraction states %s", instance.MangledName(), variant.Name.Value, checked, stated)
			}
		}
	}
	if seen != len(want) {
		t.Errorf("the checker recorded %d of the %d instances", seen, len(want))
	}
}
