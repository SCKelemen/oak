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

// resolvedNames stands in for a checker that monomorphizes: it resolves
// every contextual variant to one symbol and reports the declaration that
// symbol instantiates, as TypeChecker.VariantNames does.
type resolvedNames struct{ symbol, declaration string }

func (resolvedNames) ArithmeticType(token.Token) (string, bool) { return "", false }

func (r resolvedNames) VariantResolution(*ast.VariantExpression) (string, bool) {
	return r.symbol, r.symbol != ""
}

func (r resolvedNames) VariantNames(*ast.VariantExpression) (string, string, bool) {
	return r.symbol, r.declaration, r.symbol != ""
}

// resolvedSymbol is a checker with the two queries SetCheckedTypes requires
// and nothing more: it resolves every contextual variant to one name.
type resolvedSymbol string

func (resolvedSymbol) ArithmeticType(token.Token) (string, bool) { return "", false }

func (s resolvedSymbol) VariantResolution(*ast.VariantExpression) (string, bool) {
	return string(s), s != ""
}

// checkedValue evaluates source with checker installed, in a new
// environment, and prints the result.
func checkedValue(source string, checker interface {
	ArithmeticType(token.Token) (string, bool)
	VariantResolution(*ast.VariantExpression) (string, bool)
}) string {
	env := object.NewEnvironment()
	env.SetCheckedTypes(checker)
	result := Eval(parser.New(scanner.New(source)).ParseProgram(), env)
	if result == nil {
		return "no value"
	}
	return result.Inspect()
}

// A constructor the checker resolved to an instantiation of a generic sum
// type builds a value of the declaration the interpreter holds
// (docs/spec/30-adts-patterns.md section 1a), at the top level and in the
// scope of a call. The declaration is the one the checker names beside the
// symbol, never one read from the symbol's text: `Opt_u8` reads as Opt[u8]
// and as Opt_u[8], both declarations have a Some, and an allocated symbol
// reads as neither.
func TestInstantiationConstructsTheDeclaredSumType(t *testing.T) {
	const declarations = "Opt[T]: type = Some: T | None\nOpt_u[T]: type = Some: T | Nothing\n"
	for _, source := range []string{
		declarations + ".Some(7)",
		declarations + "pick := fn() { .Some(7) }\npick()",
	} {
		for _, tc := range []struct {
			checker resolvedNames
			want    string
		}{
			{resolvedNames{"Opt_u8", "Opt"}, "Opt.Some(7)"},
			{resolvedNames{"__oak_spec__Opt__u8__", "Opt"}, "Opt.Some(7)"},
			{resolvedNames{"Opt_u_8", "Opt_u"}, "Opt_u.Some(7)"},
			// A declaration the program does not have, and a symbol with
			// no declaration at all, stop the evaluation: no type is
			// guessed from a name.
			{resolvedNames{"Lost_u8", "Lost"}, "ERROR: unknown ADT type: Lost"},
			{resolvedNames{"Opt_u16", ""}, "ERROR: unknown ADT type: Opt_u16"},
		} {
			if got := checkedValue(source, tc.checker); got != tc.want {
				t.Errorf("%q resolved to %+v: got %s, want %s", source, tc.checker, got, tc.want)
			}
		}
	}
}

// A checker that resolves constructors to declared types needs no second
// name: the symbol is the type. Handed a symbol alone for an instantiation,
// the interpreter has no type to build and says so.
func TestCheckedTypesWithoutDeclarations(t *testing.T) {
	const source = "Opt[T]: type = Some: T | None\n.Some(7)"
	if got := checkedValue(source, resolvedSymbol("Opt")); got != "Opt.Some(7)" {
		t.Errorf("a declared resolution: got %s, want Opt.Some(7)", got)
	}
	if got := checkedValue(source, resolvedSymbol("Opt_u8")); !strings.Contains(got, "unknown ADT type: Opt_u8") {
		t.Errorf("an instantiation's symbol alone: got %s, want an unknown type", got)
	}
}
