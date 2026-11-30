package evaluator

import (
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// controlled evaluates source under control, as a session evaluates an
// input (object.Control; docs/spec/115-tooling.md section 1, "The
// session").
func controlled(source string, control *object.Control) object.Object {
	program := parser.New(scanner.New(source)).ParseProgram()
	env := object.NewEnvironment()
	env.SetControl(control)
	return Eval(program, env)
}

// A Control bounds the calls in progress: the calls that have not returned
// and were not made in tail position, each of which holds a frame of the
// interpreter's stack. A call in tail position runs in place of the body
// that made it (docs/spec/85-discipline.md section 2) and is not counted,
// however long the chain, through one function or two, and wherever the
// chain starts.
//
// The programs here run without the discipline gate, which admits no
// recursion outside tail position (OAK-D0101): a session, which runs every
// input through that gate, has no way to write the first two.
func TestControlBoundsTheCallsThatHoldAFrame(t *testing.T) {
	const (
		sum    = "sum: (n: u32): u32 = n == u32(0) ? u32(0) | n + sum(n - u32(1))\n"
		count  = "count: (n: u32, acc: u32): u32 = n == u32(0) ? acc | count(n - u32(1), acc + u32(1))\n"
		parity = "is_even: (n: u32): Bool = n == u32(0) ? true | is_odd(n - u32(1))\n" +
			"is_odd: (m: u32): Bool = m == u32(0) ? false | is_even(m - u32(1))\n"
	)
	for name, program := range map[string]struct {
		source string
		depth  int
		want   string
	}{
		// sum(99) is a hundred calls in progress when the last one runs.
		"a recursion outside tail position, at the bound": {sum + "sum(u32(99))", 100, "4950"},
		"a recursion outside tail position, one call deeper": {sum + "sum(u32(100))", 100,
			"ERROR: recursion is more than 100 calls deep"},
		"a recursion outside tail position, without an end": {
			"deeper: (n: u32): u32 = u32(1) + deeper(n + u32(1))\ndeeper(u32(0))", 100,
			"ERROR: recursion is more than 100 calls deep"},
		"a million calls in tail position":    {count + "count(u32(1000000), u32(0))", 1, "1000000"},
		"three million through two functions": {parity + "is_even(u32(3000000))", 1, "true"},
		"a chain of tail calls that starts in a call that is not one": {
			count + "after: (n: u32): u32 = u32(1) + count(n, u32(0))\nafter(u32(1000000))", 2, "1000001"},
		"the same chain, one frame short": {
			count + "after: (n: u32): u32 = u32(1) + count(n, u32(0))\nafter(u32(1000000))", 1,
			"ERROR: recursion is more than 1 calls deep"},
	} {
		t.Run(name, func(t *testing.T) {
			control := &object.Control{MaxDepth: program.depth}
			got := controlled(program.source, control)
			if got == nil || !strings.HasPrefix(got.Inspect(), program.want) {
				t.Fatalf("got %v, want %s", got, program.want)
			}
			// Every call that was admitted has returned, an evaluation the
			// bound ended included: the same Control admits as many again.
			if again := controlled(program.source, control); again == nil || again.Inspect() != got.Inspect() {
				t.Errorf("a second evaluation under the same Control: %v, want %v", again, got)
			}
		})
	}
}

// An evaluation without a Control is not bounded: `oak prove`, the model
// checker and the test runner install none, and nothing here stops what
// they evaluate. The recursion is deeper than a session admits
// (repl.maxCallDepth).
func TestNoControlIsNoBound(t *testing.T) {
	got := testEval("sum: (n: u32): u32 = n == u32(0) ? u32(0) | n + sum(n - u32(1))\nsum(u32(12000))")
	if got == nil || got.Inspect() != "72006000" {
		t.Fatalf("got %v, want 72006000", got)
	}
}

// A tail recursion without an end takes no stack, so nothing but the
// Control ends it: each body the chain runs asks whether the evaluation has
// been asked to stop, as each iteration of a loop does.
func TestControlStopsATailRecursionWithoutAnEnd(t *testing.T) {
	for name, source := range map[string]string{
		"one function":  "forever: (n: u32): u32 = forever(n + u32(1))\nforever(u32(0))",
		"two functions": "ping: (n: u32): u32 = pong(n + u32(1))\npong: (m: u32): u32 = ping(m + u32(1))\nping(u32(0))",
		"a loop":        "spin: (): u32 {\n  i: u32 = u32(0)\n  while i < u32(10) { i = u32(0) }\n  i\n}\nspin()",
	} {
		t.Run(name, func(t *testing.T) {
			control := &object.Control{}
			done := make(chan object.Object, 1)
			go func() { done <- controlled(source, control) }()
			time.Sleep(50 * time.Millisecond)
			control.Interrupt()
			select {
			case got := <-done:
				if failure, isError := got.(*object.Error); !isError || failure.Message != interruptedMessage {
					t.Fatalf("got %v, want the evaluation interrupted", got)
				}
			case <-time.After(time.Minute):
				t.Fatal("the evaluation did not stop")
			}
		})
	}
}
