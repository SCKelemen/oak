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
