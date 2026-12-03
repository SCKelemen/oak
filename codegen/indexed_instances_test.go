package codegen

import (
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/lowering"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// The C backend builds the declaration of an instance itself
// (specializeADT), and marks on it the variants the instance excludes as
// the checker decided them (docs/spec/90-backend.md section 5c). It
// emits every variant all the same: the tags, the payload union and the
// constructors of an instance of an indexed sum type are those of every
// instance, so its layout does not depend on which variants it has.
func TestInstanceOfAnIndexedSumKeepsItsLayoutAndSaysItsVariants(t *testing.T) {
	const source = `
Expr[T]: type =
  | Int: i64   => Expr[i64]
  | Flag: Bool => Expr[Bool]
  | Id: T      => Expr[T]

Opt[U]: type =
  | Some: U
  | None

value: (e: Expr[i64]): i64 = e ?
  | .Int(n) => n
  | .Id(v) => v

flag: (e: Expr[Bool], o: Opt[i64]): i64 = e ?
  | .Flag(b) => 1
  | .Id(v) => 2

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
	cg := New("main", tc)
	output, err := cg.Generate(lowering.LowerProgram(program, tc), tc)
	if err != nil {
		t.Fatalf("code generation: %v", err)
	}

	for symbol, want := range map[string][]string{"Expr_i64": {"Flag"}, "Expr_Bool": {"Int"}, "Opt_i64": nil} {
		declaration := cg.adtTypes[symbol]
		if declaration == nil {
			t.Fatalf("the backend built no declaration of %s", symbol)
		}
		var excluded []string
		for _, variant := range declaration.Variants {
			if variant.Excluded {
				excluded = append(excluded, variant.Name.Value)
			}
			if variant.Result != nil {
				t.Errorf("%s.%s states a result", symbol, variant.Name.Value)
			}
		}
		if !reflect.DeepEqual(excluded, want) {
			t.Errorf("%s marks %v as excluded, want %v", symbol, excluded, want)
		}
	}

	// Every variant is emitted for each instance, excluded or not: its
	// tag in the declaration's order, its member of the union, and its
	// constructor.
	for _, instance := range []string{"oak_Expr_i64", "oak_Expr_Bool"} {
		opening := strings.Index(output, "typedef enum "+instance+"_tag {")
		closing := strings.Index(output, "} "+instance+"_tag;")
		if opening < 0 || closing < opening {
			t.Errorf("the emitted C has no tag enum for %s", instance)
			continue
		}
		enum := output[opening:closing]
		at := -1
		for _, variant := range []string{"Int", "Flag", "Id"} {
			next := strings.Index(enum, instance+"_tag_"+variant)
			if next <= at {
				t.Errorf("%s: the tag of %s is not in the declaration's place:\n%s", instance, variant, enum)
			}
			at = next
		}
	}
	for _, text := range []string{
		"oak_Expr_i64_Flag(",
		"oak_Expr_Bool_Int(",
		"sizeof(oak_Expr_i64) == 16u",
		"sizeof(oak_Expr_Bool) == 16u",
	} {
		if !strings.Contains(output, text) {
			t.Errorf("the emitted C lacks %q", text)
		}
	}
	for _, member := range []string{"i64 Int;", "Bool Flag;"} {
		if got := strings.Count(output, member); got != 2 {
			t.Errorf("the payload member %q is emitted %d times, want once in each instance", member, got)
		}
	}
}
