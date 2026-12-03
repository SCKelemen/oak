package compiler

import (
	"fmt"
	"strings"
	"testing"
)

const returnExpressionPrelude = returnTracePrelude + `
Maybe: type = None | Some: i32
first: (x: i32): i32 = x + 10
second: (x: i32): i32 = x + 20
expression_body: (): i32 = true ? { return 6 } | 3
`

func TestSourceReturnControlFlow(t *testing.T) {
	var defs, main strings.Builder
	defs.WriteString(returnExpressionPrelude)
	main.WriteString("main: (): i32 {\n")
	for i, test := range []struct {
		name, body   string
		value, trace int
	}{
		{"initializer", `v: i32 = true ? { return mark(3) } | mark(4)
  mark(5) + v`, 3, 3},
		{"operand sequencing", `v: i32 = sum(mark(1), true ? { return mark(2) } | mark(3), mark(4))
  v + mark(5)`, 2, 12},
		{"quantifier body", `_ = forall (b: Bool) { b ? { return mark(3) } | true }
  mark(5)`, 3, 3},
		{"return operand", `return mark(1) + (true ? { return mark(2) } | mark(3))`, 2, 12},
		{"untaken short circuit", `_ = false && (true ? { return mark(2) } | true)
  mark(5)`, 5, 5},
		{"continuing call operands", `v := sum(mark(1), false ? { return mark(2) } | mark(3), mark(4))
  v + mark(5)`, 13, 1345},
		// The block's `x` ends with the block, and the function's `x` is
		// declared after it: two bindings whose scopes are apart, which
		// the lowering spells apart when it moves what follows the block
		// into it. The case declared the function's `x` first, so that the
		// block's shadowed it, which is OAK-T1003 without the return and
		// was accepted with it (redeclared_after_return_test.go).
		{"local of a block and a later local", `true ? { x: i32 = 3; false ? { return x }; _ = mark(x) }
  x: i32 = 5
  mark(x)`, 5, 35},
		{"pattern shadow", `m: Maybe = .Some(3)
  x: i32 = 5
  m ? .None => { return mark(8) } | .Some(x) => { _ = mark(x) }
  mark(x)`, 5, 35},
		{"quantified early false", `_ = exists (b: Bool) { b ? false | { return mark(4) } }
  mark(5)`, 4, 4},
		{"return before later registration", `defer _ = mark(1)
  true ? { return mark(2) }
  defer _ = mark(9)
  mark(5)`, 2, 21},
		{"inner normal cleanup precedes call", `v := sum(mark(1), true ? { defer _ = mark(4); false ? { return mark(8) }; mark(3) } | 0, mark(5))
  v`, 9, 1345},
		{"inner returning cleanup precedes outer", `defer _ = mark(1)
  v := sum(mark(2), true ? { defer _ = mark(4); true ? { return mark(3) }; mark(8) } | 0, mark(5))
  v`, 3, 2341},
		{"normal branch closes before suffix", `true ? { defer _ = mark(3); _ = mark(2) } | { return mark(8) }
  mark(5)`, 5, 235},
		{"computed callable snapshot", `action: (i32) -> i32 = first
  v := action(false ? { return mark(8) } | { action = second; mark(3) })
  v`, 13, 3},
		{"expression body", `mark(expression_body())`, 6, 6},
	} {
		t.Run(test.name, func(t *testing.T) {
			source := returnExpressionPrelude + fmt.Sprintf("run: (): i32 { %s\n}\nmain: (): i32 { value := run(); (value == %d && trace == %d) ? 42 | 1 }", test.body, test.value, test.trace)
			if got := interpretChecked(t, source); got != 42 {
				t.Fatalf("result or trace differs (expected %d and %d)", test.value, test.trace)
			}
		})
		fmt.Fprintf(&defs, "\ncase_%d: (): i32 { %s\n}\n", i, test.body)
		fmt.Fprintf(&main, " trace = 0\n assert(case_%d() == %d && trace == %d)\n", i, test.value, test.trace)
	}
	main.WriteString("42\n}")
	source := defs.String() + main.String()
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if got := buildAndReturn(t, "return_expressions", source); got != 42 {
		t.Fatalf("C returned %d", got)
	}
}
