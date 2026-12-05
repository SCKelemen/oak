package compiler

import (
	"strings"
	"testing"
)

// The forms of the `c` library that carry a bracket, `c.borrow[T](p, n)`,
// `c.borrow_mut[T](p, n)` and `c.own[T](p, n)`, are written like a call
// through an element of a field of something named `c`, and `c.disown(b)`
// like a method of it. Which a call is, is what the type checker marked
// (ast.CallLibrary): the C emitter and the borrow checker ask the mark
// where they read the spelling.

// A call of two arguments through an element of a field named like a form,
// under a local named `c`, is a call of that element: the program builds
// and gives what it gives under any other name. Read by its spelling, the
// call was emitted as the form, a view over foreign memory, and the C
// compiler refused a program `oak vet` had accepted.
func TestACallThroughAnElementOfAFieldNamedLikeACFormBuilds(t *testing.T) {
	const program = `
Table: type = struct { FIELD: [2](u32, u32) -> u32, n: u32 }

add: (x: u32, y: u32): u32 = x + y

mul: (x: u32, y: u32): u32 = x * y

f: (x: u32): u32 {
  NAME: Table = Table { FIELD: [add, mul], n: u32(2) }
  NAME.FIELD[0](x, u32(1))
}

main: (): i32 = f(u32(41)) == u32(42) ? 42 | 1
`
	for _, field := range []string{"borrow", "borrow_mut", "own"} {
		for _, name := range []string{"t", "c"} {
			source := strings.NewReplacer("FIELD", field, "NAME", name).Replace(program)
			if code, abnormal := buildAndRun(t, "field_"+name+"_"+field, source); abnormal || code != 42 {
				t.Errorf("%s.%s[0](x, u32(1)): exit=(%d,%v), want 42", name, field, code, abnormal)
			}
		}
	}
}

// A method named `disown` of a local named `c` hands no buffer back: its
// argument is used after the call, as after any call. Read by its
// spelling, the call moved its argument, and the next use of it was
// refused (OAK-B0111).
func TestAMethodNamedLikeDisownMovesNothing(t *testing.T) {
	const program = `
Abi: type = | Sys | User

fn (a: Abi) disown(b: u32) -> u32 { b + u32(1) }

f: (x: u32): u32 {
  NAME: Abi = Abi.Sys
  y: u32 = NAME.disown(x)
  y + x - x
}

main: (): i32 = f(u32(41)) == u32(42) ? 42 | 1
`
	for _, name := range []string{"t", "c"} {
		source := strings.ReplaceAll(program, "NAME", name)
		if _, err := New().WithSource("disown.oak", source).WithCodegenChecks().Check().Get(); err != nil {
			t.Errorf("%s.disown(x): %v", name, err)
			continue
		}
		if code, abnormal := buildAndRun(t, "disown_"+name, source); abnormal || code != 42 {
			t.Errorf("%s.disown(x): exit=(%d,%v), want 42", name, code, abnormal)
		}
	}
}

// The element called through a field is evaluated before the argument of
// the call, whatever the field and the binding are named: the emitted C
// holds it in a temporary, since C leaves the order of a callee and its
// arguments open (codegen/sequence.go). Under the local `c`,
// `c.own[i()](a())` was read by its spelling as the form `c.own[T]`, whose
// name is no operand, so the element was left in the call and the order of
// `i()` and `a()` was the C compiler's to choose.
func TestTheElementOfAFieldNamedLikeACFormIsEvaluatedFirst(t *testing.T) {
	const program = `
tick: (log: [*]u32, mark: u32): u32 {
  log[0] = log[0] * u32(10) + mark
  mark
}

one: (x: u32): u32 = x + u32(1)

two: (x: u32): u32 = x + u32(2)

Table: type = struct { own: [2](u32) -> u32, n: u32 }

main: (): i32 {
  log: [1]u32
  NAME: Table = Table { own: [one, two], n: u32(2) }
  got: u32 = NAME.own[tick(span(&log), u32(1)) - u32(1)](tick(span(&log), u32(2)))
  got != u32(3) ? 2 | (log[0] == u32(12) ? 42 | 3)
}
`
	for _, name := range []string{"t", "c"} {
		source := strings.ReplaceAll(program, "NAME", name)
		emitted, err := New().WithSource("order.oak", source).EmitC().Get()
		if err != nil {
			t.Errorf("%s.own[i()](a()): %v", name, err)
			continue
		}
		if element := "(*oak__seq_0)(u32) = " + name + ".own.v["; !strings.Contains(emitted, element) || !strings.Contains(emitted, "(oak__seq_0)( oak__seq_1 )") {
			t.Errorf("%s.own[i()](a()): the element is not held in a temporary before the argument is evaluated; the lines of the emitted C that name the field:\n%s", name, emittedLinesWith(emitted, name+".own"))
		}
		if code, abnormal := buildAndRun(t, "order_"+name, source); abnormal || code != 42 {
			t.Errorf("%s.own[i()](a()): exit=(%d,%v), want 42", name, code, abnormal)
		}
	}
}

// emittedLinesWith are the lines of an emitted text that hold a word, for a
// failure's message.
func emittedLinesWith(text, word string) string {
	var lines []string
	for _, line := range strings.Split(text, "\n") {
		if strings.Contains(line, word) {
			lines = append(lines, strings.TrimSpace(line))
		}
	}
	return strings.Join(lines, "\n")
}
