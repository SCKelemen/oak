package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/target"
)

// inferredBindingCase is a program around an inferred binding.
type inferredBindingCase struct {
	name string
	src  string
	// want is the result of main on every lane.
	want int
	// refused is the Oak diagnostic a build reports instead of emitting C.
	refused string
	// foreign marks a program that calls an extern binding: the
	// interpreter has no foreign code to call, so only the compiled lanes
	// run it.
	foreign bool
}

// inferredIntegerBindings are programs around a binding inferred from an
// integer literal with no context, whose checked type is `int`
// (docs/spec/25-type-inference.md section 3a).
var inferredIntegerBindings = []inferredBindingCase{
	{name: "match on a comparison", want: 0, src: `main: (): i32 {
  x := 5
  x > 3 ? 0 | 7
}`},
	{name: "arithmetic with an i32", want: 15, src: `main: (): i32 {
  x := 5
  y: i32 = 10
  x + y
}`},
	{name: "compared with a literal", want: 42, src: `main: (): i32 {
  x := 5
  x == 5 ? 42 | 1
}`},
	// A bare `double(x)` is a type error (OAK-T1101: expected i32, got int),
	// so the argument is converted.
	{name: "argument of an i32 parameter", want: 10, src: `double: (n: i32): i32 = n + n

main: (): i32 {
  x := 5
  double(i32(x))
}`},
	{name: "inside a while body", want: 12, src: `main: (): i32 {
  total: i32 = 0
  i: i32 = 0
  while i < 4 {
    step := 3
    total = total + step
    i = i + 1
  }
  total
}`},
	{name: "assigned in a loop", want: 12, src: `main: (): i32 {
  total: i32 = 0
  i := 0
  while i < 4 {
    total = total + 3
    i = i + 1
  }
  total
}`},
	// The shape of TestInferredMatchBindingsKeepInstanceRepresentation with
	// an integer binding in each instance: `answer` keeps the instance's
	// type beside it.
	{name: "generic function at two types", want: 42, src: `choose[T]: (x: T, flag: Bool): T {
  count := 2
  answer := flag ? { local := x; local } | x
  count > 1 ? answer | x
}
main: (): i32 {
  wide := choose(u64(4294967313), true)
  small := choose(u8(25), false)
  wide == u64(4294967313) && small == u8(25) ? 42 | 1
}`},
	{name: "negative literal", want: 42, src: `main: (): i32 {
  x := -5
  x < 0 ? 42 | 1
}`},
	// A literal that no context types is held to the range of int, as one
	// that a context types is held to its type's
	// (docs/spec/25-type-inference.md section 3a): the host's int has 32
	// bits. The binding was built, and every lane kept the low 32 bits of
	// the literal, the C lane with a warning of the C compiler. Which type
	// such a literal has stays an open decision
	// (docs/notes/v1-roadmap-2026-11.md section 6, Q4), and the range
	// follows it.
	{name: "literal above 2147483647", refused: "literal 3000000000 does not fit in type int", src: `main: (): i32 {
  x := 3000000000
  x != 0 ? 42 | 1
}`},
	{name: "the last int", want: 42, src: `main: (): i32 {
  x := 2147483647
  y := -2147483648
  x > 0 && y < 0 ? 42 | 1
}`},
	{name: "copied to an inferred binding", want: 42, src: `main: (): i32 {
  x := 5
  y := x
  y > 3 ? 42 | 1
}`},
	// Lowering splits both matches into a value-less declaration and
	// assignments in the arms.
	{name: "value of a match with a block arm", want: 42, src: `main: (): i32 {
  flag: Bool = true
  answer := flag ? { local := 5; local } | 7
  answer == 5 ? 42 | 1
}`},
	{name: "value of a match on a sum type", want: 42, src: `Opt: type = None | Some: u8

main: (): i32 {
  o: Opt = Opt.Some(u8(3))
  v := o ? | .Some(n) => 1 | .None => 0
  v == 1 ? 42 | 1
}`},
	// The C backend evaluates these operands into temporaries, in source
	// order (docs/spec/90-backend.md section 15): operands that can trap,
	// an operand beside a call, and the scrutinee of a scalar match.
	{name: "operands that can trap", want: 42, src: `main: (): i32 {
  x := 12
  y := 4
  z := 3
  q := x / y + x / z
  q == 7 ? 42 | 1
}`},
	{name: "operand that can trap beside a call", want: 42, src: `calls: i32 = 0

bump: (): i32 {
  calls = calls + 1
  calls
}

main: (): i32 {
  x := 12
  y := 4
  q := x / y + bump()
  q == 4 ? 42 | 1
}`},
	{name: "computed scrutinee of a scalar match", want: 42, src: `main: (): i32 {
  x := 5
  x + 1 ? | 6 => 42 | _ => 1
}`},
	// Finding 7 of docs/notes/v1-review-2026-11/c-backend.md (item CB-05):
	// every other inferred binding takes its type from the checker, so the
	// u64 sum is not truncated to a default.
	{name: "wider type from the checker", want: 0, src: `main: (): i32 {
  a: u64 = 1099511627776
  x := a + u64(3)
  x == u64(1099511627779) ? 0 | 1
}`},
	{name: "top level", refused: "global limit needs a type annotation for static storage", src: `limit := 5

main: (): i32 {
  limit > 3 ? 42 | 1
}`},
}

// The C backend has no spelling for `int`: an `int` annotation reaches the C
// compiler as the undeclared `oak_int`, and which C type the platform names
// lower to is undecided (docs/notes/v1-roadmap-2026-11.md section 6, Q4;
// item CB-07 of docs/notes/v1-review-2026-11/c-backend.md). Lowering carries
// the checked type into every other inferred declaration (item CB-05 of the
// same review) and leaves a binding of type `int` unannotated, so the C
// backend declares it by its own default; a temporary that holds an operand
// of that type takes the C type of the operand. A global of that type is
// refused by Oak, not by the C compiler.
//
// The programs are compiled as `oak build` compiles them, for a target: its
// data model gives `int` its width (docs/spec/90-backend.md section 2a).
// New takes the host's data model itself
// (TestDefaultCompilationMatchesHostDataModel), so the conversion `i32(x)` is
// accepted with or without WithTarget.
func TestInferredIntegerBindingsBuildOnEveryLane(t *testing.T) {
	runInferredBindings(t, inferredIntegerBindings)
}

// inferredAliasBindings are programs around a binding inferred from the
// value of an alias constructor, `byte(65)` or `rune(65)`. wide is a type
// wider than the alias's carrier, and big a value of the alias that a
// signed type of the carrier's width does not hold.
func inferredAliasBindings(alias, carrier, wide, big string) []inferredBindingCase {
	spell := strings.NewReplacer("ALIAS", alias, "CARRIER", carrier, "WIDE", wide, "BIG", big)
	cases := []inferredBindingCase{
		{name: "bound", want: 42, src: `main: (): i32 {
  x := ALIAS(65)
  x == ALIAS(65) ? 42 | 1
}`},
		{name: "copied to an inferred binding", want: 42, src: `main: (): i32 {
  x := ALIAS(65)
  y := x
  y == ALIAS(65) ? 42 | 1
}`},
		{name: "assigned again", want: 42, src: `main: (): i32 {
  x := ALIAS(64)
  x = ALIAS(65)
  x == ALIAS(65) ? 42 | 1
}`},
		{name: "value of a conditional", want: 42, src: `main: (): i32 {
  flag: Bool = true
  x := flag ? ALIAS(65) | ALIAS(66)
  x == ALIAS(65) ? 42 | 1
}`},
		// Lowering splits both matches into a value-less declaration and
		// assignments in the arms.
		{name: "value of a match with a block arm", want: 42, src: `main: (): i32 {
  flag: Bool = true
  x := flag ? { t := ALIAS(65); t } | ALIAS(66)
  x == ALIAS(65) ? 42 | 1
}`},
		{name: "value of a match on a sum type", want: 42, src: `Opt: type = None | Some: u8

main: (): i32 {
  o: Opt = Opt.Some(u8(3))
  x := o ? | .Some(n) => ALIAS(65) | .None => ALIAS(66)
  x == ALIAS(65) ? 42 | 1
}`},
		{name: "argument of a carrier parameter", want: 42, src: `same: (v: CARRIER): Bool = v == CARRIER(65)

main: (): i32 {
  x := ALIAS(65)
  same(x) ? 42 | 1
}`},
		{name: "inside a while body", want: 42, src: `main: (): i32 {
  n: i32 = 0
  hit: Bool = false
  while n < 3 {
    s := ALIAS(65)
    hit = s == ALIAS(65)
    n = n + 1
  }
  hit ? 42 | 1
}`},
		// The C backend evaluates the scrutinee into a temporary
		// (docs/spec/90-backend.md section 15).
		{name: "computed scrutinee of a scalar match", want: 42, src: `main: (): i32 {
  flag: Bool = true
  (flag ? ALIAS(65) | ALIAS(66)) ? | 65 => 42 | _ => 1
}`},
		// Declared `i32`, the C backend's default for a binding it cannot
		// type, a rune above 2^31 is negative and widens to another value.
		{name: "widened", want: 42, src: `main: (): i32 {
  x := ALIAS(BIG)
  WIDE(x) == WIDE(BIG) ? 42 | 1
}`},
		{name: "top level", want: 42, src: `g := ALIAS(65)

main: (): i32 {
  g == ALIAS(65) ? 42 | 1
}`},
	}
	for i := range cases {
		cases[i].name = alias + " " + cases[i].name
		cases[i].src = spell.Replace(cases[i].src)
	}
	return cases
}

// The value of an alias constructor keeps the alias in its checked type:
// `byte(65)` is a `byte` and `rune(65)` a `rune`. They are `u8` and `u32`
// (docs/spec/90-backend.md section 3a), and that is how a binding inferred
// from one is declared and how a temporary that holds one is typed. The C
// backend has no spelling for the alias names, so `b := byte(65)` reached
// the C compiler as `oak_byte b`.
func TestInferredAliasBindingsTakeTheirCarrier(t *testing.T) {
	runInferredBindings(t, inferredAliasBindings("byte", "u8", "u32", "200"))
	runInferredBindings(t, inferredAliasBindings("rune", "u32", "u64", "4000000000"))
}

// runInferredBindings compiles each program as `oak build` does, as an
// executable for a target, and holds the C lane, the native lane and the
// interpreter to its result. In an executable the native backend lowers
// the bodies main reaches, so a program that imports std does not lower
// and verify the library.
func runInferredBindings(t *testing.T, cases []inferredBindingCase) {
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			comp := New().WithSource("inferred_int.oak", tc.src).WithTarget(target.Host()).WithEntryReachable()
			native := comp.WithNativeBodies().WithNativeAsm()
			if tc.refused != "" {
				_, cErr := comp.EmitC().Get()
				_, nativeErr := native.EmitNative(HostObjectFormat()).Get()
				for _, err := range []error{cErr, nativeErr} {
					if err == nil || !strings.Contains(err.Error(), tc.refused) {
						t.Errorf("want the build refused with %q, got %v", tc.refused, err)
					}
				}
				return
			}
			t.Run("c", func(t *testing.T) {
				if _, got, abnormal := buildAndRunFrom(t, "inferred_int", comp); abnormal || got != tc.want {
					t.Fatalf("exit = (%d, abnormal=%v), want %d", got, abnormal, tc.want)
				}
			})
			t.Run("native", func(t *testing.T) {
				requireArm64Host(t)
				// buildAndRunFrom links the companion object. A program
				// with no natively lowered body has none: it is the C
				// lane's alone.
				if emitted, err := native.EmitNative(HostObjectFormat()).Get(); err == nil && len(emitted.Object) == 0 {
					t.Skip("the native backend lowers no body of this program")
				}
				if _, got, abnormal := buildAndRunFrom(t, "inferred_int", native); abnormal || got != tc.want {
					t.Fatalf("exit = (%d, abnormal=%v), want %d", got, abnormal, tc.want)
				}
			})
			t.Run("interpreter", func(t *testing.T) {
				if tc.foreign {
					t.Skip("the program calls an extern binding")
				}
				if got := interpretCompilation(t, comp); got != int64(tc.want) {
					t.Fatalf("main() = %d, want %d", got, tc.want)
				}
			})
		})
	}
}

// interpretCompilation is interpretChecked for a configured compilation: it
// evaluates the checked tree in the interpreter, then calls main().
func interpretCompilation(t *testing.T, comp Compilation) int64 {
	t.Helper()
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		t.Fatalf("interpreter error evaluating program: %s", e.Message)
	}
	call := parser.New(layout.New(scanner.New("main()"))).ParseProgram()
	result := evaluator.Eval(call, env)
	if e, isErr := result.(*object.Error); isErr {
		t.Fatalf("interpreter error in main(): %s", e.Message)
	}
	integer, ok := result.(*object.Integer)
	if !ok {
		t.Fatalf("main() returned %s", result.Inspect())
	}
	return integer.Value
}
