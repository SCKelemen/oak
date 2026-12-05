package compiler

import (
	"context"
	"os/exec"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

// The tail lowering knows a function's own call, and a call of a member of
// its trampoline group, by what the checker resolved the call to
// (discipline/callee.go, docs/spec/85-discipline.md §2), not by the name
// alone.
//
// A package function and a method of each receiver type may share one name,
// and an unqualified call uses the package function
// (docs/spec/83-modules.md §2). Read by the name, a method that ended in a
// call of the package function of its name was compiled as a loop over
// itself and never returned, where the interpreter ran the function. A
// method is not lowered.
//
// Each program returns 42, compiled and interpreted. The compiled one runs
// under a time limit, so a loop that never leaves fails the test.
var methodFunctionNamePrograms = []struct{ name, source string }{
	{"method_calls_the_function_of_its_name", `
Counter: type = Low | High

// a loop keeps this function out of the inliner
down: (k: u32): u32 {
  total: u32 = k
  i: u32 = 0
  while i < u32(40) {
    total = total + u32(1)
    i = i + 1
  }
  total
}

fn (c: Counter) down(k: u32): u32 = down(k)

main: (): i32 {
  c: Counter = .Low
  i32_bits_u32(c.down(u32(2)))
}
`},
	{"method_declared_before_the_function", `
Counter: type = Low | High

fn (c: Counter) down(k: u32): u32 = down(k)

down: (k: u32): u32 {
  total: u32 = k
  i: u32 = 0
  while i < u32(40) {
    total = total + u32(1)
    i = i + 1
  }
  total
}

main: (): i32 {
  c: Counter = .High
  i32_bits_u32(c.down(u32(2)))
}
`},
	{"function_calls_the_method_of_its_name", `
Counter: type = Low | High

fn (c: Counter) down(k: u32): u32 = c ? | .Low => k + u32(40) | .High => k

down: (c: Counter, k: u32): u32 = c.down(k)

main: (): i32 {
  i32_bits_u32(down(Counter.Low, u32(2)))
}
`},
	{"two_receivers_and_a_function_of_one_name", `
First: type = A | B
Second: type = C | D

step: (k: u32): u32 {
  total: u32 = k
  i: u32 = 0
  while i < u32(20) {
    total = total + u32(1)
    i = i + 1
  }
  total
}

fn (s: First) step(k: u32): u32 = step(k)
fn (s: Second) step(k: u32): u32 = step(k + u32(1))

main: (): i32 {
  a: First = .A
  b: Second = .D
  // 0 + 20, and 1 + 1 + 20
  i32_bits_u32(a.step(u32(0)) + b.step(u32(1)))
}
`},
	{"function_recursion_beside_a_method_of_its_name", `
Counter: type = Low | High

// the function's own tail recursion is still a loop
count: (n: u32, acc: u32): u32 {
  n == u32(0) ? acc | count(n - u32(1), acc + u32(2))
}

fn (c: Counter) count(n: u32, acc: u32): u32 = count(n, acc + u32(2))

main: (): i32 {
  c: Counter = .Low
  // 2 + 2 * 20
  i32_bits_u32(c.count(u32(20), u32(0)))
}
`},
	{"method_recursing_through_its_receiver", `
Counter: type = Low | High

// the method's own call is the dotted one, and it stays a call
fn (c: Counter) count(n: u32, acc: u32): u32 = n == u32(0) ? acc | c.count(n - u32(1), acc + u32(2))

main: (): i32 {
  c: Counter = .Low
  i32_bits_u32(c.count(u32(21), u32(0)))
}
`},
}

func TestE2EMethodAndFunctionOfOneName(t *testing.T) {
	for _, program := range methodFunctionNamePrograms {
		t.Run(program.name, func(t *testing.T) {
			comp := New().WithSource(program.name+".oak", program.source)
			binary := buildE2EBinary(t, program.name, comp)
			ctx, cancel := context.WithTimeout(context.Background(), runDeadline)
			defer cancel()
			err := exec.CommandContext(ctx, binary).Run()
			if ctx.Err() == context.DeadlineExceeded {
				t.Fatalf("the compiled program did not finish within %s: a call of another declaration was lowered as a loop over this one", runDeadline)
			}
			exit, exited := err.(*exec.ExitError)
			if !exited || exit.ExitCode() != 42 {
				t.Fatalf("compiled: %v, want exit status 42", err)
			}
			if got := interpretChecked(t, program.source); got != 42 {
				t.Fatalf("interpreted: %d, want 42", got)
			}
			emitted, err := comp.EmitC().Get()
			if err != nil {
				t.Fatalf("compilation failed: %v", err)
			}
			// No method is a loop: its own call is the dotted form.
			for _, method := range []string{"Counter::down", "First::step", "Second::step", "Counter::count"} {
				if looped, found := compilesToLoop(emitted, method); found && looped {
					t.Fatalf("method %s was lowered to a loop:\n%s", method, emitted)
				}
			}
		})
	}
	// The function of the fifth program is still a loop beside the method.
	emitted, err := New().WithSource("count.oak", methodFunctionNamePrograms[4].source).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	if looped, found := compilesToLoop(emitted, "count"); !found || !looped {
		t.Fatalf("the function count must still compile to a loop (found=%v, loop=%v):\n%s", found, looped, emitted)
	}
}

// A method of the same name does not hide a mutual tail cycle of package
// functions from the analyzer: the cycle is still one trampoline.
func TestTrampolineBesideAMethodOfAMemberName(t *testing.T) {
	const source = `
Counter: type = Low | High

ping: (n: u32, acc: u32): u32 {
  n == u32(0) ? acc | pong(n - u32(1), acc + u32(1))
}

pong: (n: u32, acc: u32): u32 {
  n == u32(0) ? acc | ping(n - u32(1), acc + u32(2))
}

fn (c: Counter) ping(n: u32, acc: u32): u32 = pong(n, acc)
fn (c: Counter) pong(n: u32, acc: u32): u32 = acc + n

main: (): i32 {
  c: Counter = .Low
  // 14 steps from ping, then 14 steps from pong: 21 + 21
  i32_bits_u32(ping(u32(14), u32(0)) + c.ping(u32(14), u32(0)))
}
`
	emitted, err := New().WithSource("trampoline.oak", source).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	if !strings.Contains(emitted, "trampoline for mutual tail recursion: ping, pong") {
		t.Fatalf("the functions ping and pong must share an engine beside the methods of their names:\n%s", emitted)
	}
	if code, abnormal := buildAndRun(t, "trampoline", source); abnormal || code != 42 {
		t.Fatalf("compiled: exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreted: %d, want 42", got)
	}
}

// Inside a method its own name is no binding: an unqualified call there is
// checked as the call of the package function it runs as. The checker used
// to bind the name to the method's signature, so it accepted a call the
// function's signature refuses, and a call of a function that does not
// exist.
func TestMethodNameIsNoBindingInItsBody(t *testing.T) {
	const counter = "Counter: type = Low | High\n"
	const main = "\nmain: (): i32 {\n  c: Counter = .Low\n  i32_bits_u32(c.down(u32(2)))\n}\n"
	for _, refused := range []struct {
		name, declarations string
		code               string
	}{
		{"no function of that name", "fn (c: Counter) down(k: u32): u32 = k == u32(0) ? u32(42) | down(k - u32(1))", typechecker.CodeUndefinedName},
		{"function with another arity", "down: (k: u32, extra: u32): u32 = k + extra\nfn (c: Counter) down(k: u32): u32 = down(k)", typechecker.CodeArgumentCount},
		{"function with another parameter type", "down: (on: Bool): u32 = on ? u32(42) | u32(0)\nfn (c: Counter) down(k: u32): u32 = down(k)", typechecker.CodeTypeMismatch},
	} {
		t.Run(refused.name, func(t *testing.T) {
			_, err := New().WithSource("method.oak", counter+refused.declarations+main).Check().Get()
			expectCode(t, refused.name, err, refused.code)
		})
	}
	// The function's signature is the one the call is held to.
	const wider = counter + "down: (k: u64): u64 = k + u64(40)\nfn (c: Counter) down(k: u32): u32 = u32_trunc_u64(down(u64(k)))" + main
	if code, abnormal := buildAndRun(t, "method_wider", wider); abnormal || code != 42 {
		t.Fatalf("compiled: exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	if got := interpretChecked(t, wider); got != 42 {
		t.Fatalf("interpreted: %d, want 42", got)
	}
}

// The parameter of a function literal may be named like the function around
// it. A call through it is a call of a value, so it is not one of that
// function's own calls: the function is still a loop when its real calls are
// tail calls, and the literal, which is lifted to a function of its own
// (docs/spec/10-syntax.md §3c), ends in a call through its parameter. Read by
// the name, the literal's call counted as a call of the function outside
// tail position, and the function was not lowered.
func TestE2EFunctionLiteralParameterNamedLikeItsFunction(t *testing.T) {
	const source = `
double: (k: u32): u32 = k * u32(2)

apply: (g: ((u32) -> u32) -> u32, f: (u32) -> u32): u32 {
  total: u32 = 0
  i: u32 = 0
  while i < u32(1) {
    total = total + g(f)
    i = i + 1
  }
  total
}

walk: (n: u32, acc: u32): u32 {
  n == u32(0) ? acc + apply(fn(walk: (u32) -> u32): u32 = walk(u32(1)), double) | walk(n - u32(1), acc + u32(2))
}

main: (): i32 {
  // 20 * 2, and double(1) through the literal's parameter
  i32_bits_u32(walk(u32(20), u32(0)))
}
`
	emitted, err := New().WithSource("literal_parameter.oak", source).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	if looped, found := compilesToLoop(emitted, "walk"); !found || !looped {
		t.Fatalf("walk must compile to a loop (found=%v, loop=%v):\n%s", found, looped, emitted)
	}
	at := strings.Index(emitted, "// @identifier: 0lit_0\n")
	if at < 0 {
		t.Fatalf("the lifted literal 0lit_0 is not in the emitted C:\n%s", emitted)
	}
	literal := emitted[at:]
	if end := strings.Index(literal, "\n}\n"); end >= 0 {
		literal = literal[:end]
	}
	if strings.Contains(literal, "continue;") || strings.Contains(literal, "__oak_tail_") || !strings.Contains(literal, "return (walk)( ") {
		t.Fatalf("the literal must end in a call through its parameter, not in the next turn of a loop it is not in:\n%s", literal)
	}
	if code, abnormal := buildAndRun(t, "literal_parameter", source); abnormal || code != 42 {
		t.Fatalf("compiled: exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreted: %d, want 42", got)
	}
}
