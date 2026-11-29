package compiler

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// checkedInterpreter is an interpreter environment for a checked program:
// arithmetic wraps in the widths the checker recorded, and a contextual
// variant is a value of the sum type the checker resolved it to
// (docs/spec/30-adts-patterns.md section 2).
//
// Without the checker's types the interpreter can only look a variant up by
// its name, and it refuses a name that two sum types own (`cannot infer
// unique type for variant`). A program that imports the standard library
// meets such names as a matter of course — several of the prelude's error
// types have a `DestinationTooSmall`, and the rings package's
// `IntrusivePop.Empty` sits beside the prelude's `CollectionError.Empty` —
// and so does a protocol whose step and state share a name. Every helper
// that interprets a checked program therefore builds its environment here.
func checkedInterpreter(model *SemanticModel) *object.Environment {
	env := object.NewEnvironment()
	env.SetCheckedTypes(declaredVariants{model.TypeChecker})
	return env
}

// declaredVariants is the type checker as the interpreter needs to hear it:
// the same arithmetic widths, and for a variant expression the declared sum
// type of the type the checker assigned to it (ExpressionTypeAt). For a
// constructor of a generic sum type that is the template — `Option` for a
// `.Some(x)` checked against `Option[u32]` — where the checker's own
// VariantResolution names the instantiation the backends emit
// (`Option_u32`, section 1a), a type the interpreter holds no declaration
// of: it keeps one declaration per sum type and names its values by it.
type declaredVariants struct {
	*typechecker.TypeChecker
}

func (d declaredVariants) VariantResolution(expr *ast.VariantExpression) (string, bool) {
	checked, ok := d.ExpressionTypeAt(expr.Token)
	if !ok {
		return "", false
	}
	switch typ := checked.(type) {
	case *typechecker.ADTType:
		return typ.Name, true
	case *typechecker.GenericType:
		return typ.Name, true
	case *typechecker.NarrowedADTVariantType:
		return typ.ADTName, true
	}
	return "", false
}

// The interpreter with the checker's types tells apart two sum types that
// share a variant name and builds a generic sum value of its template.
// Left to the variant's name it refuses `.Empty` here (`cannot infer unique
// type for variant`), and handed the checker's instantiation it has no
// type `Opt_u8` to build.
func TestCheckedInterpreterResolvesVariantsAsTheCheckerDid(t *testing.T) {
	const src = `
Opt[T]: type = Some: T | None
Tray: type = Empty | Loaded
Slot: type = Empty | Taken

first: (ok: Bool): Opt[u8] = ok ? .Some(u8(40)) | .None
tray: (): Tray = .Empty
slot: (): Slot = .Empty

main: (): i32 {
  t: Tray = tray()
  s: Slot = slot()
  a: i32 = t == .Empty ? 1 | 0
  b: i32 = s == .Empty ? 1 | 0
  first(true) ? | .Some(v) => i32(v) + a + b | .None => 0
}
`
	model, err := New().WithSource("variants.oak", src).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := checkedInterpreter(model)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		t.Fatalf("interpreter error evaluating program: %s", e.Message)
	}
	for call, want := range map[string]string{
		"main()":      "42",
		"tray()":      "Tray.Empty",
		"slot()":      "Slot.Empty",
		"first(true)": "Opt.Some(40)",
	} {
		got := "no value"
		if value := evaluator.Eval(parser.New(layout.New(scanner.New(call))).ParseProgram(), env); value != nil {
			got = value.Inspect()
		}
		if got != want {
			t.Errorf("%s = %s, want %s", call, got, want)
		}
	}
}
