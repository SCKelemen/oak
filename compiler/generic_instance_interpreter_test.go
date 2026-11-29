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

// interpretWithCheckedTypes evaluates the type-checked program tree in the
// interpreter the way `oak prove` and the REPL set it up
// (prove/environment.go, repl/session.go): the checker is installed
// (object.Environment.SetCheckedTypes), so arithmetic wraps in the checked
// widths and a constructor is a value of the type the checker resolved it
// to. It then calls main().
func interpretWithCheckedTypes(t *testing.T, src string) int64 {
	t.Helper()
	model, err := New().WithSource("instances.oak", src).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		t.Fatalf("interpreter error evaluating program: %s", e.Message)
	}
	result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
	if e, isErr := result.(*object.Error); isErr {
		t.Fatalf("interpreter error in main(): %s", e.Message)
	}
	integer, ok := result.(*object.Integer)
	if !ok {
		t.Fatalf("main() returned %s", result.Inspect())
	}
	return integer.Value
}

// A function that returns an instance of a generic sum type gives one
// answer in every realization of the checked program: the interpreter as
// this package's tests run it (interpretChecked), the interpreter as
// `oak prove` and the REPL run it, and the compiled program. The checker
// resolves each constructor to an instantiation and names it by a symbol;
// the interpreter holds the declaration and finds it through the checker's
// record of the symbol (docs/spec/30-adts-patterns.md section 1a). Handed
// the symbol alone, the second realization stopped at the first constructor
// with `unknown ADT type: Option_u32`, which left the standard-library laws
// of spec/oak open while the other two realizations agreed.
//
// These are the programs of prove/generic_instances_test.go with a main.
func TestGenericSumInstancesAgreeAcrossRealizations(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		want         int64
	}{
		// The prelude's Option and Result, the latter over an error type
		// the package declares, a template of the package's own at two
		// argument types, and one instantiation built three ways: the
		// resolved shorthand, the qualified form, and the Result a checked
		// conversion returns.
		{"prelude and package templates", `
import(std)

ParseError: type = Blank | TooLong

Pair[T]: type = Both: T | Neither

find: (x: u8): Option[u32] = x < u8(128) ? .Some(u32(x)) | .None

parse: (x: u8): Result[u32, ParseError] = x == u8(0) ? .Err(.Blank) | .Ok(u32(x))

narrow: (x: u8): Pair[u8] = x == u8(0) ? .Neither | .Both(x)

wide: (x: u8): Pair[u32] = x == u8(0) ? .Neither | .Both(u32(x))

half: (x: u8): Result[u32, ParseError] {
  value: u32 = try parse(x)
  .Ok(value / u32(2))
}

qualified: (x: u8): Option[u32] = Option.Some(u32(x))

converted: (x: u8): Result[u8, Overflow] = u8_checked_u32(u32(x))

literal: (x: u8): Result[u8, Overflow] = .Ok(x)

main: (): i32 {
  a: i32 = find(u8(7)) ? | .Some(at) => i32_bits_u32(at) | .None => 100
  b: i32 = find(u8(200)) ? | .Some(at) => 100 | .None => 1
  c: i32 = parse(u8(9)) ? | .Ok(value) => i32_bits_u32(value) | .Err(reason) => 100
  d: i32 = parse(u8(0)) ? | .Ok(value) => 100 | .Err(reason) => (reason == .Blank ? 2 | 100)
  e: i32 = narrow(u8(3)) ? | .Both(value) => i32(value) | .Neither => 100
  f: i32 = wide(u8(4)) ? | .Both(value) => i32_bits_u32(value) | .Neither => 100
  g: i32 = half(u8(8)) ? | .Ok(value) => i32_bits_u32(value) | .Err(reason) => 100
  h: i32 = qualified(u8(5)) ? | .Some(at) => i32_bits_u32(at) | .None => 100
  i: i32 = converted(u8(6)) ? | .Ok(value) => i32(value) | .Err(reason) => 100
  j: i32 = literal(u8(1)) ? | .Ok(value) => i32(value) | .Err(reason) => 100
  a + b + c + d + e + f + g + h + i + j
}`, 42},
		// Symbols that cannot be read back as text (docs/spec/20-types.md
		// section 11.2): Label[A, B] and Label_A[B] share a spelling, and
		// the package's own Wrap_u8 owns the spelling of Wrap[u8].
		{"instantiations that share a spelling", `
A: type = First | Last
B: type = Early | Late

Label[P, Q]: type = Small: u8 | None
Label_A[T]: type = Large: u16 | Missing

Wrap[T]: type = Item: T | Empty
Wrap_u8: type = Local | Other

one: (x: u8): Label[A, B] = x == u8(0) ? .None | .Small(x)
two: (x: u8): Label_A[B] = x == u8(0) ? .Missing | .Large(u16(x))

sum: (x: u8): Wrap[u8] = x == u8(0) ? .Empty | .Item(x)
local: (x: u8): Wrap_u8 = x == u8(0) ? .Other | .Local

main: (): i32 {
  a: i32 = one(u8(4)) ? | .Small(n) => i32(n) | .None => 100
  b: i32 = two(u8(6)) ? | .Large(n) => i32(n) | .Missing => 100
  c: i32 = sum(u8(5)) ? | .Item(n) => i32(n) | .Empty => 100
  d: i32 = local(u8(1)) == .Local ? 3 | 100
  a + b + c + d
}`, 18},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := strings.TrimSpace(tc.source)
			if got := interpretChecked(t, src); got != tc.want {
				t.Errorf("interpreter: %d, want %d", got, tc.want)
			}
			if got := interpretWithCheckedTypes(t, src); got != tc.want {
				t.Errorf("interpreter with the checker's types: %d, want %d", got, tc.want)
			}
			if got := buildAndReturn(t, "generic_instances", src); got != tc.want {
				t.Errorf("C: %d, want %d", got, tc.want)
			}
		})
	}
}
