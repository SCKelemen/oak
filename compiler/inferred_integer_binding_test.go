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

// inferredIntegerBindings are programs around a binding inferred from an
// integer literal with no context, whose checked type is `int`
// (docs/spec/25-type-inference.md section 3a).
var inferredIntegerBindings = []struct {
	name string
	src  string
	// want is the result of main on every lane.
	want int
	// refused is the Oak diagnostic a build reports instead of emitting C.
	refused string
}{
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
	// The comparison holds at 32 and at 64 bits. How wide the binding is
	// stays an open decision (docs/notes/v1-roadmap-2026-11.md section 6,
	// Q4) and is not pinned here.
	{name: "literal above 2147483647", want: 42, src: `main: (): i32 {
  x := 3000000000
  x != 0 ? 42 | 1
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
// New takes the host's data model itself (TestNewTakesTheHostDataModel), so
// the conversion `i32(x)` is accepted with or without WithTarget.
func TestInferredIntegerBindingsBuildOnEveryLane(t *testing.T) {
	for _, tc := range inferredIntegerBindings {
		t.Run(tc.name, func(t *testing.T) {
			comp := New().WithSource("inferred_int.oak", tc.src).WithTarget(target.Host())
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
	env.SetArithmeticWidths(model.TypeChecker.ArithmeticType)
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
