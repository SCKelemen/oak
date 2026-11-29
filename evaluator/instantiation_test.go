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

// instantiationRecords stands in for a checker that monomorphizes: it
// resolves every contextual variant to one symbol, and it records which
// declaration each of its symbols instantiates.
type instantiationRecords struct {
	resolution string
	templates  map[string]string
}

func (instantiationRecords) ArithmeticType(token.Token) (string, bool) { return "", false }

func (r instantiationRecords) VariantResolution(*ast.VariantExpression) (string, bool) {
	return r.resolution, r.resolution != ""
}

func (r instantiationRecords) ADTInstantiationTemplate(symbol string) (string, bool) {
	template, recorded := r.templates[symbol]
	return template, recorded
}

// declaredResolutions is a checker with no record of instantiations: the
// two queries SetCheckedTypes requires and nothing more.
type declaredResolutions string

func (declaredResolutions) ArithmeticType(token.Token) (string, bool) { return "", false }

func (d declaredResolutions) VariantResolution(*ast.VariantExpression) (string, bool) {
	return string(d), d != ""
}

// A constructor the checker resolved to an instantiation of a generic sum
// type builds a value of the declaration the interpreter holds
// (docs/spec/30-adts-patterns.md section 1a), at the top level and in the
// scope of a call. The declaration comes from the checker's record of the
// symbol, never from the symbol's text: `Opt_u8` reads as Opt[u8] and as
// Opt_u[8], both declarations have a Some, and an allocated symbol reads
// as neither.
func TestInstantiationConstructsTheDeclaredSumType(t *testing.T) {
	const declarations = "Opt[T]: type = Some: T | None\nOpt_u[T]: type = Some: T | Nothing\n"
	checker := instantiationRecords{templates: map[string]string{
		"Opt_u8":                "Opt",
		"__oak_spec__Opt__u8__": "Opt",
		"Opt_u_8":               "Opt_u",
		"Lost_u8":               "Lost",
	}}
	for _, source := range []string{
		declarations + ".Some(7)",
		declarations + "pick := fn() { .Some(7) }\npick()",
	} {
		for symbol, want := range map[string]string{
			"Opt_u8":                "Opt.Some(7)",
			"__oak_spec__Opt__u8__": "Opt.Some(7)",
			"Opt_u_8":               "Opt_u.Some(7)",
		} {
			checker.resolution = symbol
			env := object.NewEnvironment()
			env.SetCheckedTypes(checker)
			result := Eval(parser.New(scanner.New(source)).ParseProgram(), env)
			if value, isADT := result.(*object.ADTValue); !isADT || value.Inspect() != want {
				t.Errorf("%q resolved to %s: got %v, want %s", source, symbol, result, want)
			}
		}
		// A symbol with no record, and a record of a declaration the
		// program does not have, stop the evaluation: no type is guessed
		// from the name.
		for _, symbol := range []string{"Opt_u16", "Lost_u8"} {
			checker.resolution = symbol
			env := object.NewEnvironment()
			env.SetCheckedTypes(checker)
			result, failed := Eval(parser.New(scanner.New(source)).ParseProgram(), env).(*object.Error)
			if !failed || !strings.Contains(result.Message, "unknown ADT type: "+symbol) {
				t.Errorf("%q resolved to %s: got %v, want an unknown type", source, symbol, result)
			}
		}
	}
}

// A checker that resolves constructors to declared types needs no record of
// instantiations, and one installed after a recording checker replaces it.
func TestCheckedTypesWithoutInstantiationRecords(t *testing.T) {
	const source = "Opt[T]: type = Some: T | None\n.Some(7)"
	env := object.NewEnvironment()
	env.SetCheckedTypes(declaredResolutions("Opt"))
	if value, isADT := Eval(parser.New(scanner.New(source)).ParseProgram(), env).(*object.ADTValue); !isADT || value.Inspect() != "Opt.Some(7)" {
		t.Fatalf("a declared resolution: got %v, want Opt.Some(7)", value)
	}
	env = object.NewEnvironment()
	env.SetCheckedTypes(instantiationRecords{templates: map[string]string{"Opt_u8": "Opt"}})
	env.SetCheckedTypes(declaredResolutions("Opt_u8"))
	if _, recorded := env.ADTInstantiationTemplate("Opt_u8"); recorded {
		t.Fatal("the replaced checker's record of Opt_u8 is still installed")
	}
	result, failed := Eval(parser.New(scanner.New(source)).ParseProgram(), env).(*object.Error)
	if !failed || !strings.Contains(result.Message, "unknown ADT type: Opt_u8") {
		t.Fatalf("an instantiation with no record: got %v, want an unknown type", result)
	}
}
