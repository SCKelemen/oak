package evaluator

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// checkedVariants stands in for the type checker: the sum type it resolved
// each contextual variant to, by variant name.
type checkedVariants map[string]string

func (checkedVariants) ArithmeticType(token.Token) (string, bool) { return "", false }

func (c checkedVariants) VariantResolution(expr *ast.VariantExpression) (string, bool) {
	name, ok := c[expr.Variant.Value]
	return name, ok
}

// A contextual variant is a value of the sum type the checker resolved it
// to (docs/spec/30-adts-patterns.md section 2), at the top level and in
// the scope of a call. Two sum types that own the name are not told apart
// by the order of a Go map: without the checker's answer the evaluation
// stops, on every run.
func TestContextualVariantTakesTheCheckedType(t *testing.T) {
	const declarations = "One: type = Shared | Other\nTwo: type = Shared | Other\n"
	for _, source := range []string{
		declarations + ".Shared",
		declarations + "pick := fn() { .Shared }\npick()",
	} {
		for _, want := range []string{"One", "Two"} {
			for run := 1; run <= 50; run++ {
				program := parser.New(scanner.New(source)).ParseProgram()
				env := object.NewEnvironment()
				env.SetCheckedTypes(checkedVariants{"Shared": want})
				result := Eval(program, env)
				if value, isADT := result.(*object.ADTValue); !isADT || value.TypeName != want || value.Variant != "Shared" {
					t.Fatalf("run %d of %q: got %v, want %s.Shared", run, source, result, want)
				}
			}
		}
		for run := 1; run <= 50; run++ {
			result := testEval(source)
			if refusal, failed := result.(*object.Error); !failed || !strings.Contains(refusal.Message, "cannot infer unique type for variant: .Shared") {
				t.Fatalf("run %d of %q without a checked type: got %v, want an error", run, source, result)
			}
		}
	}
	// A name with one owner needs no checker.
	result := testEval(declarations + "Color: type = Red | Green\n.Green")
	if value, isADT := result.(*object.ADTValue); !isADT || value.TypeName != "Color" || value.Variant != "Green" {
		t.Fatalf("a variant with one owner: got %v, want Color.Green", result)
	}
}
