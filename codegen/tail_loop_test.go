package codegen

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/lowering"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

func generateC(t *testing.T, input string) string {
	t.Helper()
	l := scanner.New(input)
	p := parser.New(l)
	program := p.ParseProgram()
	if len(p.Errors()) > 0 {
		t.Fatalf("parser errors: %v", p.Errors())
	}
	env := object.NewEnvironment()
	tc := typechecker.New(env)
	tc.CheckProgram(program)
	lowered := lowering.LowerProgram(program, tc)
	cg := New("main", tc)
	output, err := cg.Generate(lowered, tc)
	if err != nil {
		t.Fatalf("code generation error: %v", err)
	}
	return output
}

// Self tail recursion compiles to a loop (docs/spec/85-discipline.md): the
// frame is reused, so stack depth stays constant regardless of iteration
// count.
func TestSelfTailRecursionCompilesToLoop(t *testing.T) {
	output := generateC(t, `
package main

fn countdown( n: i32, acc: i32 ) -> i32 {
  countdown(n - 1, acc + n)
}
`)
	if !strings.Contains(output, "while (1)") {
		t.Fatalf("loop-lowered function must emit a loop, got:\n%s", output)
	}
	if !strings.Contains(output, "continue;") {
		t.Fatalf("tail self-call must continue the loop, got:\n%s", output)
	}
	if strings.Contains(output, "return oak_countdown") {
		t.Fatalf("tail self-call must not be emitted as a recursive call, got:\n%s", output)
	}
	if !strings.Contains(output, "__oak_tail_0") || !strings.Contains(output, "__oak_tail_1") {
		t.Fatalf("parameter rebinding must go through temporaries, got:\n%s", output)
	}
}

// Mutual tail recursion with matching signatures compiles to one trampoline
// engine: state switches inside a single frame, wrappers preserve identity.
func TestMutualTailRecursionCompilesToTrampoline(t *testing.T) {
	output := generateC(t, `
package main

fn ping( n: i32 ) -> i32 {
  x: i32 = n + 1
  pong(x)
}

fn pong( n: i32 ) -> i32 {
  y: i32 = n * 2
  ping(y)
}
`)
	for _, wanted := range []string{
		"typedef enum",
		"oak_tramp_ping_pong_ping",
		"oak_tramp_ping_pong_pong",
		"switch (__oak_state)",
		"__oak_state = oak_tramp_ping_pong_pong;",
		"continue;",
		"i32 oak_ping( i32 n )",
		"i32 oak_pong( i32 n )",
	} {
		if !strings.Contains(output, wanted) {
			t.Fatalf("trampoline output missing %q:\n%s", wanted, output)
		}
	}
	if strings.Contains(output, "return oak_pong( ") || strings.Contains(output, "return oak_ping( x") {
		t.Fatalf("member tail calls must not be emitted as recursive calls:\n%s", output)
	}
}

// A computed Boolean is evaluated once at a return-position conditional.
func TestBooleanConditionProducesTailTrampoline(t *testing.T) {
	output := generateC(t, `
even(n: u32): Bool = n == u32(0) ? true | odd(n - u32(1))
odd(n: u32): Bool = n == u32(0) ? false | even(n - u32(1))
`)
	if !strings.Contains(output, "switch (__oak_state)") ||
		strings.Contains(output, "return oak_even(") || strings.Contains(output, "return oak_odd(") {
		t.Fatalf("expected both recursive edges to stay in the trampoline:\n%s", output)
	}
}

// Non-recursive functions keep the plain return shape.
func TestNonRecursiveFunctionKeepsPlainReturn(t *testing.T) {
	output := generateC(t, `
package main

fn add( a: i32, b: i32 ) -> i32
  a + b
`)
	if strings.Contains(output, "while (1)") {
		t.Fatalf("non-recursive function must not be loop-wrapped, got:\n%s", output)
	}
}

// Terminating recursion: a lowerable-shape match gives the base case a
// guarded return while the recursive arm continues the loop.
func TestFactorialCompilesToLoopWithBaseCase(t *testing.T) {
	output := generateC(t, `
package main

fn fact( n: i32, acc: i32 ) -> i32 {
  n ?
    | 0 -> acc
    | _ -> fact(n - 1, acc * n)
}
`)
	for _, wanted := range []string{
		"while (1)",
		"if ( n == 0 ) {",
		"return acc",
		"continue;",
	} {
		if !strings.Contains(output, wanted) {
			t.Fatalf("factorial output missing %q:\n%s", wanted, output)
		}
	}
	if strings.Contains(output, "return oak_fact") {
		t.Fatalf("recursive arm must not emit a call:\n%s", output)
	}
}

// Variadic calls materialize a caller-owned stack array and pass a view:
// explicit cost, no hidden allocation.
func TestVariadicCallLowersToStackViewBundle(t *testing.T) {
	output := generateC(t, `
package main

fn total( base: i32, rest: ...i32 ) -> i32 {
  base
}

fn caller() -> i32 {
  total(1, 2, 3)
}

fn empty_caller() -> i32 {
  total(7)
}
`)
	for _, wanted := range []string{
		"oak_view_i32 rest",
		"(oak_view_i32){ (i32[]){ 2, 3 }, 2 }",
		"(oak_view_i32){ 0, 0 }",
	} {
		if !strings.Contains(output, wanted) {
			t.Fatalf("variadic lowering missing %q:\n%s", wanted, output)
		}
	}
}

// Element access is bounds-checked in the C backend: views index through a
// trapping helper, owned arrays through a static-length guard, and len
// lowers to constants or the len field.
func TestElementAccessLowersBoundsChecked(t *testing.T) {
	output := generateC(t, `
package main

fn sum(buf: [8]u8) -> u32 {
  v: []u8 = buf[0:8]
  n: u32 = u32(buf[1])
  total: u32 = 0
  i: u32 = 0
  while i < n {
    total = total + u32(v[i])
    i = i + 1
  }
  total + u32(buf[0]) + len(buf) + len(v)
}
`)
	// The bound n is data, not a binding of len(v) or a quotient of it
	// (those shapes are proven, Oak.Extents.bound_through_upper and the
	// quotient bound), so v[i] stays checked.
	for _, wanted := range []string{
		"oak_view_index_u8( v, (u64)( i ) )",
		"if (i >= (u64)v.len) { __builtin_trap(); }",
		"((u32)( v ).len)",
		// A constant index below an owned array's static extent is proven
		// (typechecker/extents.go, Oak.Extents.static_extent): direct access.
		"buf.v[ 0 ]",
		"((u32)( ",
	} {
		if !strings.Contains(output, wanted) {
			t.Fatalf("bounds-checked access missing %q:\n%s", wanted, output)
		}
	}
	if strings.Contains(output, "OAK_UNSUPPORTED") {
		t.Fatalf("unexpected fail-closed marker:\n%s", output)
	}
	if strings.Contains(output, "len( buf )") || strings.Contains(output, "core_index") {
		t.Fatalf("unlowered builtin survived:\n%s", output)
	}
}

// Statement conditions carry the statement's parentheses only: a top-level
// comparison is `if ( a == b )`, not `if ( ( a == b ) )`, which clang
// reports as -Wparentheses-equality on every such line of a build.
func TestConditionsDropRedundantParentheses(t *testing.T) {
	output := generateC(t, `
package main

fn classify(code: u32, n: u32) -> u32 {
  total: u32 = 0
  i: u32 = 0
  while i < n {
    code == 1 ? { total = total + 1 } | { total = total + 2 }
    i = i + 1
  }
  code == 7 && n > 0 ? total | 0
}
`)
	// The emitter pads statements; compare on single spaces.
	spaced := strings.Join(strings.Fields(output), " ")
	for _, wanted := range []string{"while ( i < n ) {", "if ( code == 1 ) {", "if ( ( code == 7 ) && ( n > 0 ) ) {"} {
		if !strings.Contains(spaced, wanted) {
			t.Fatalf("missing %q in:\n%s", wanted, output)
		}
	}
	for _, unwanted := range []string{"if ( ( code == 1 ) )", "while ( ( i < n ) )"} {
		if strings.Contains(spaced, unwanted) {
			t.Fatalf("redundant parentheses %q in:\n%s", unwanted, output)
		}
	}
}
