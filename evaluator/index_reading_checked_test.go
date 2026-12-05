package evaluator_test

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// An index expression of a checked program is what the type checker read
// it as (evaluator/index_reading.go, library request D84).

// checkedIndex evaluates the functions of a checked program and then the
// expression ask, and prints the result.
func checkedIndex(t *testing.T, source, ask string) string {
	t.Helper()
	model, err := compiler.New().WithSource("index.oak", source).Check().Get()
	if err != nil {
		t.Fatalf("the program is not accepted: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		return "stopped: " + e.Message
	}
	result := evaluator.Eval(parser.New(scanner.New(ask)).ParseProgram(), env)
	if e, isErr := result.(*object.Error); isErr {
		return "stopped: " + e.Message
	}
	return result.Inspect()
}

// A name before a bracket is a binding of the scope, whatever type has
// its name: the checker read an element, and the interpreter reads one.
// On a compiler that asks its table of types first, each of these made a
// value of the type with the variant `i`, which a comparison for equality
// and a pattern with a wildcard do not stop on: every row gave 0.
func TestAnElementUnderATypesNameIsAnElement(t *testing.T) {
	const functions = `first: (zq: []u8, i: u32): u32 = (zq[i] == u8(3) ? 1 | 0)
matched: (zq: []u8, i: u32): u32 = (zq[i] ? | 3 => 1 | _ => 0)
local: (i: u32): u32 {
  zq: [4]u8 = [1, 2, 3, 4]
  (zq[i] == u8(3) ? 1 | 0)
}
Hold: type = Keep: [4]u8
bound: (h: Hold, i: u32): u32 = h ? | .Keep(zq) => (zq[i] == u8(3) ? 1 | 0)
ask: (): u32 {
  text: [4]u8 = [1, 2, 3, 4]
  first(view(&text), 2) + matched(view(&text), 2) + local(2) + bound(.Keep([1, 2, 3, 4]), 2)
}
`
	for _, declared := range []struct{ kind, declaration string }{
		{"a type that is another type", "zq: type = i64\n"},
		{"a sum type", "zq: type = ZqFirst | ZqSecond\n"},
		{"a generic type", "zq[E]: type = ZqFull: E | ZqEmpty\n"},
		{"an instance of a generic type", "ZqBox[E]: type = ZqFull: E | ZqEmpty\nzq: type = ZqBox[u8]\n"},
		{"no type", "zqown: type = i64\n"},
	} {
		if got := checkedIndex(t, declared.declaration+functions, "ask()"); got != "4" {
			t.Errorf("beside %s of the name, the four reads of an element give %s, want 4", declared.kind, got)
		}
	}
}

// A name in brackets is an expression, whatever it is spelled like: a
// local named `raw` is the index of an element. `raw` is the accessor of a
// sum value with literal tags in a tree no checker read, and the
// interpreter took every name of that spelling for it:
// `raw() only works on ADT values, got VIEW`.
func TestANameInBracketsIsAnIndex(t *testing.T) {
	const source = `parameter: (v: []u8, raw: u32): u32 = u32(v[raw])
local: (v: []u8): u32 {
  raw: u32 = 2
  u32(v[raw])
}
called: (fs: [](u8) -> u32, raw: u32): u32 = fs[raw](u8(7))
one: (b: u8): u32 = u32(b) + 1
two: (b: u8): u32 = u32(b) + 2
ask: (): u32 {
  text: [4]u8 = [10, 20, 30, 40]
  fs: [2](u8) -> u32 = [one, two]
  parameter(view(&text), 1) + local(view(&text)) + called(view(&fs), 1)
}
`
	if got := checkedIndex(t, source, "ask()"); got != "59" {
		t.Errorf("the reads by a name spelled raw give %s, want 59 (20 + 30 + 9)", got)
	}
}

// A dot after the name of a type declared in a body is the variant, as
// the checker reads it: the pass that rewrites the variants of the
// program's types (compiler/variants.go) knows the types of the package
// and leaves this one to the checker, whose reading the interpreter then
// asks. A parameter of the type's name changes nothing: after a dot the
// name is the type's.
func TestAVariantOfATypeDeclaredInABodyIsReadByTheRecord(t *testing.T) {
	const source = `pick: (zq: u8): u32 {
  Side: type = Left | Right
  s: Side = Side.Right
  (s ? | .Left => 1 | .Right => 2) + u32(zq)
}
`
	model, err := compiler.New().WithSource("index.oak", source).Check().Get()
	if err != nil {
		t.Fatalf("the program is not accepted: %v", err)
	}
	variants := 0
	eachIndex(model.Tree.Root, func(ie *ast.IndexExpression) {
		if ie.Read == ast.IndexVariant {
			variants++
		}
	})
	if variants != 1 {
		t.Errorf("the checker read %d variants of a type in the program, want the one `Side.Right`", variants)
	}
	if got := checkedIndex(t, source, "pick(5)"); got != "7" {
		t.Errorf("pick(5) gives %s, want 7", got)
	}
}

// eachIndex visits the index expressions of a function's body that stand
// as a value of a declaration, the last expression of a block or an
// operand: enough for the programs of this file.
func eachIndex(program *ast.Program, visit func(*ast.IndexExpression)) {
	var expression func(e ast.Expression)
	var statement func(s ast.Statement)
	expression = func(e ast.Expression) {
		switch e := e.(type) {
		case *ast.IndexExpression:
			visit(e)
			expression(e.Left)
			expression(e.Index)
		case *ast.InfixExpression:
			expression(e.Left)
			expression(e.Right)
		case *ast.BlockExpression:
			if e.Block != nil {
				for _, s := range e.Block.Statements {
					statement(s)
				}
			}
		case *ast.InvocationExpression:
			for _, argument := range e.Arguments {
				expression(argument)
			}
		case *ast.MatchExpression:
			expression(e.Scrutinee)
			for _, arm := range e.Arms {
				expression(arm.Body)
			}
		}
	}
	statement = func(s ast.Statement) {
		switch s := s.(type) {
		case *ast.FunctionStatement:
			expression(s.Body)
		case *ast.VariableDeclaration:
			expression(s.Value)
		case *ast.ExpressionStatement:
			expression(s.Expression)
		}
	}
	for _, s := range program.Statements {
		statement(s)
	}
}
