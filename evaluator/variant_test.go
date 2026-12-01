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

// namedVariants stands in for a checker that also says which declaration a
// constructor belongs to (typechecker.TypeChecker.VariantNames): by variant
// name, the symbol it resolved the constructor to and the declaration.
type namedVariants map[string][2]string

func (namedVariants) ArithmeticType(token.Token) (string, bool) { return "", false }

func (n namedVariants) VariantResolution(expr *ast.VariantExpression) (string, bool) {
	names, ok := n[expr.Variant.Value]
	return names[0], ok && names[0] != ""
}

func (n namedVariants) VariantNames(expr *ast.VariantExpression) (symbol, declaration string, ok bool) {
	names, ok := n[expr.Variant.Value]
	return names[0], names[1], ok
}

// The interpreter holds declarations and no instantiations, so a
// constructor of a generic sum type is a value of the declaration the
// checker names (docs/spec/30-adts-patterns.md sections 1a and 2): the one
// behind the instantiation's symbol, and the one it reports with no symbol
// at all, as for `Opt[{ a: u8 }]`, whose argument nothing names. A second sum
// type owns the variant's name here, so a lookup by that name has no
// answer; a symbol that is itself a declared type is that type.
func TestContextualVariantTakesTheCheckedDeclaration(t *testing.T) {
	const declarations = "Opt[T]: type = Some: T | None\nGate: type = Some | Shut\n"
	for _, tc := range []struct {
		names        namedVariants
		source, want string
	}{
		{namedVariants{"Some": {"", "Opt"}}, ".Some(7)", "Opt.Some(7)"},
		{namedVariants{"Some": {"Opt_u8", "Opt"}}, ".Some(7)", "Opt.Some(7)"},
		{namedVariants{"Some": {"", "Opt"}}, "wrap := fn() { .Some(7) }\nwrap()", "Opt.Some(7)"},
		{namedVariants{"Some": {"Gate", ""}}, ".Some", "Gate.Some"},
		{namedVariants{"Some": {"", "Gate"}}, ".Some", "Gate.Some"},
	} {
		program := parser.New(scanner.New(declarations + tc.source)).ParseProgram()
		env := object.NewEnvironment()
		env.SetCheckedTypes(tc.names)
		if result := Eval(program, env); result == nil || result.Inspect() != tc.want {
			t.Errorf("%q with %v: got %v, want %s", tc.source, tc.names, result, tc.want)
		}
	}
	// Without the checker's answer the name alone decides nothing.
	result := testEval(declarations + ".Some(7)")
	if refusal, failed := result.(*object.Error); !failed || !strings.Contains(refusal.Message, "cannot infer unique type for variant: .Some") {
		t.Errorf("without a checked type: got %v, want an error", result)
	}
}
