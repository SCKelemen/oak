package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

func TestPrimitiveNamedRefinementConstantGlobals(t *testing.T) {
	const src = `
stored := u8(257)
u8: type = u16 where value < 300
base: u16 = 257
computed := u8(u16(256) + u16(1))
from_base := u8(base)
copy := stored
nested: u16 = u16(u8(299))
ordinary: u8 = 17
construct: (n: u16): u16 = u8(n)
main: (): i32 {
	assert(stored == 257 && computed == 257 && from_base == 257)
	assert(copy == 257 && nested == 299 && ordinary == 17)
	assert(construct(298) == 298)
	42
}`
	checkOnEveryLane(t, "refinement_globals", func() Compilation {
		return New().WithSource("refinement_globals.oak", src)
	}, 42, false)
	// The same spelling in an explicit annotation still denotes the byte.
	_, err := New().WithSource("byte.oak", "u8: type = u16 where value < 300\nordinary: u8 = 257").Check().Get()
	if err == nil || !strings.Contains(err.Error(), "u8") {
		t.Fatalf("out-of-range builtin u8 literal: %v", err)
	}
}

func TestPrimitiveNamedRefinementFailures(t *testing.T) {
	for _, initializer := range []string{"u8(300)", "u8(base)", "u16(u8(base))"} {
		t.Run(initializer, func(t *testing.T) {
			src := "u8: type = u16 where value < 300\nbase: u16 = 300\nstored := " + initializer + "\nmain: (): i32 = 42"
			comp := New().WithSource("outside.oak", src)
			model, err := comp.Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			env := object.NewEnvironment()
			env.SetCheckedTypes(model.TypeChecker)
			failure, ok := evaluator.Eval(model.Tree.Root, env).(*object.Error)
			if !ok || !strings.Contains(failure.Message, "assertion failed") {
				t.Fatalf("checked global initialization should fail its predicate, got %v", failure)
			}
			if _, err := comp.EmitC().Get(); err == nil || !strings.Contains(err.Error(), "OAK-T0501") || !strings.Contains(err.Error(), "assertion failed") {
				t.Fatalf("compile-time predicate failure: %v", err)
			}
		})
	}
	const runtimePredicate = `
u8: type = u16 where (value < 300 ? true | false)
base: u16 = 257
stored := u8(base)
main: (): i32 = stored == 257 ? 42 | 17
`
	comp := New().WithSource("predicate.oak", runtimePredicate)
	if got := interpretCheckedCompilation(t, comp); got != 42 {
		t.Fatalf("runtime predicate: got %d", got)
	}
	if _, err := comp.EmitC().Get(); err == nil || !strings.Contains(err.Error(), "OAK-T0501") || !strings.Contains(err.Error(), "refinement u8") {
		t.Fatalf("static storage with runtime predicate: %v", err)
	}
}

func TestPrimitiveNamedRefinementDynamicInterpreter(t *testing.T) {
	const dynamic = `
u8: type = u16 where value < 300
construct: (n: u16): u16 = u8(n)
main: (): i32 = i32(construct(300))
`
	comp := New().WithSource("runtime.oak", dynamic)
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if failure, ok := evaluator.Eval(model.Tree.Root, env).(*object.Error); ok {
		t.Fatal(failure.Message)
	}
	call := parser.New(layout.New(scanner.New("main()"))).ParseProgram()
	failure, ok := evaluator.Eval(call, env).(*object.Error)
	if !ok || !strings.Contains(failure.Message, "assertion failed") {
		t.Fatalf("checked dynamic construction should fail its predicate, got %v", failure)
	}
}
