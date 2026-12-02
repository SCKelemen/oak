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

// Members that name their parameters differently share the engine all the
// same (docs/spec/85-discipline.md section 2): the engine keeps one slot for
// each position, each member's state declares that member's parameters from
// the slots, and a tail call rebinds the slots. Here the two members
// exchange the names, so rebinding either member's variables by name would
// hand the next state its arguments the wrong way round.
func TestMutualTailRecursionWithOwnParameterNamesUsesSlots(t *testing.T) {
	output := generateC(t, `
left(n: u32, m: u32): u32 = n == u32(0) ? m | right(n - u32(1), m + u32(2))
right(m: u32, n: u32): u32 = m == u32(0) ? n | left(m - u32(1), n + u32(1))
`)
	for _, wanted := range []string{
		"/* trampoline for mutual tail recursion: left, right */",
		"oak_tramp_left_right_state __oak_state, u32 __oak_slot_0, u32 __oak_slot_1 ) {",
		"case oak_tramp_left_right_left: {\n  u32 n = __oak_slot_0;\n  u32 m = __oak_slot_1;\n",
		"case oak_tramp_left_right_right: {\n  u32 m = __oak_slot_0;\n  u32 n = __oak_slot_1;\n",
		"__oak_slot_0 = __oak_tail_0;\n",
		"__oak_slot_1 = __oak_tail_1;\n",
		"__oak_state = oak_tramp_left_right_right;",
		"__oak_state = oak_tramp_left_right_left;",
		"u32 oak_left( u32 n, u32 m ) {\n  return oak_tramp_left_right( oak_tramp_left_right_left, n, m );",
		"u32 oak_right( u32 m, u32 n ) {\n  return oak_tramp_left_right( oak_tramp_left_right_right, m, n );",
	} {
		if !strings.Contains(output, wanted) {
			t.Fatalf("engine with slots missing %q:\n%s", wanted, output)
		}
	}
	for _, unwanted := range []string{" n = __oak_tail_", " m = __oak_tail_", "__oak_tail_param_", "return oak_left(", "return oak_right("} {
		if strings.Contains(output, unwanted) {
			t.Fatalf("engine with slots must not contain %q:\n%s", unwanted, output)
		}
	}
}

// Members that agree on the names keep them as the engine's parameters: a
// tail call rebinds the parameters themselves, and there are no slots.
func TestMutualTailRecursionWithSharedParameterNamesKeepsThem(t *testing.T) {
	output := generateC(t, `
even(n: u32): Bool = n == u32(0) ? true | odd(n - u32(1))
odd(n: u32): Bool = n == u32(0) ? false | even(n - u32(1))
`)
	for _, wanted := range []string{
		"oak_tramp_even_odd_state __oak_state, u32 n ) {",
		" n = __oak_tail_0;\n",
	} {
		if !strings.Contains(output, wanted) {
			t.Fatalf("engine with shared names missing %q:\n%s", wanted, output)
		}
	}
	if strings.Contains(output, "__oak_slot_") {
		t.Fatalf("members that share their parameter names need no slots:\n%s", output)
	}
}

// Joining the members of a tail cycle with `_` is not injective, and a
// state is named after its member: two cycles that join to one name, and a
// member spelled like the suffix of the state type, defined one C name
// twice. The first cycle to take a name keeps the spelling it always had;
// a later one takes its names behind a `0`, and a state type whose name a
// state has takes `state` behind one (docs/spec/90-backend.md, "C
// identifier mangling").
func TestTrampolineNamesAreNotShared(t *testing.T) {
	taken := map[string]bool{}
	for _, c := range []struct {
		members        []string
		engine, states string
	}{
		{[]string{"ping", "pong"}, "oak_tramp_ping_pong", "oak_tramp_ping_pong_state"},
		{[]string{"a_b", "c"}, "oak_tramp_a_b_c", "oak_tramp_a_b_c_state"},
		// The same join as the cycle before.
		{[]string{"a", "b_c"}, "oak_tramp_0a_b_c", "oak_tramp_0a_b_c_state"},
		// A member whose state would be the type of the states.
		{[]string{"state", "other"}, "oak_tramp_state_other", "oak_tramp_state_other_0state"},
		{[]string{"state", "0state"}, "oak_tramp_state_0state", "oak_tramp_state_0state_00state"},
		// A state of this cycle, `oak_tramp_x_y_state`, is the type of the
		// states of the cycle after it.
		{[]string{"x_y", "state"}, "oak_tramp_x_y_state", "oak_tramp_x_y_state_0state"},
		{[]string{"x", "y"}, "oak_tramp_0x_y", "oak_tramp_0x_y_state"},
	} {
		engine, states := trampolineNames(c.members, taken)
		if engine != c.engine || states != c.states {
			t.Errorf("the cycle %v is named %s with the states %s, want %s and %s", c.members, engine, states, c.engine, c.states)
		}
	}
	// What the cycles define, each name once.
	defined := map[string][]string{}
	taken = map[string]bool{}
	for _, members := range [][]string{{"a_b", "c"}, {"a", "b_c"}, {"a", "b", "c"}, {"state", "x"}, {"x_state", "y"}, {"x", "state_y"}} {
		engine, states := trampolineNames(members, taken)
		names := []string{engine, states}
		for _, member := range members {
			names = append(names, engine+"_"+member)
		}
		for _, name := range names {
			defined[name] = append(defined[name], strings.Join(members, ","))
		}
	}
	for name, cycles := range defined {
		if len(cycles) != 1 {
			t.Errorf("%s is defined %d times, by the cycles %v", name, len(cycles), cycles)
		}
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

// The temporary a tail call stages an argument in is declared as the
// parameter it rebinds is: a function-typed parameter is a C function
// pointer, whose declarator carries the name inside it. The type name alone
// spelled it `void`, which is not an object type.
func TestTailCallTemporariesTakeTheParameterDeclarator(t *testing.T) {
	loop := generateC(t, `
sum_to: (f: (u32) -> u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc | sum_to(f, n - u32(1), acc + f(n))
}
`)
	for _, wanted := range []string{
		"while (1)",
		"u32 (*__oak_tail_0)(u32) = f;",
		"u32 __oak_tail_1 = ",
		"f = __oak_tail_0;",
	} {
		if !strings.Contains(loop, wanted) {
			t.Fatalf("self tail loop missing %q:\n%s", wanted, loop)
		}
	}
	trampoline := generateC(t, `
ping: (f: (u32) -> u32, g: (u32) -> u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc | pong(g, f, n - u32(1), f(acc))
}
pong: (f: (u32) -> u32, g: (u32) -> u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc | ping(g, f, n - u32(1), f(acc))
}
`)
	for _, wanted := range []string{
		"switch (__oak_state)",
		"u32 (*__oak_tail_0)(u32) = g;",
		"u32 (*__oak_tail_1)(u32) = f;",
	} {
		if !strings.Contains(trampoline, wanted) {
			t.Fatalf("trampoline missing %q:\n%s", wanted, trampoline)
		}
	}
	for name, output := range map[string]string{"self tail loop": loop, "trampoline": trampoline} {
		if strings.Contains(output, "void __oak_tail_") {
			t.Fatalf("%s declares a temporary of type void:\n%s", name, output)
		}
	}
}

// A variadic parameter is a view of a stack array of the calling frame
// (docs/spec/10-syntax.md §3), so a tail call to a variadic function is not
// lowered (docs/spec/85-discipline.md §2): it stays a call, which bundles
// its trailing arguments as any call does. Lowered, the loop kept the
// previous bundle when the call passed none, and assigned the first trailing
// argument to the view when it passed some.
func TestVariadicTailCallStaysACall(t *testing.T) {
	self := generateC(t, `
count: (n: u32, acc: u32, rest: ...u32): u32 {
  n == u32(0) ? acc + len(rest) | count(n - u32(1), acc + len(rest))
}
spread: (n: u32, acc: u32, rest: ...u32): u32 {
  n == u32(0) ? acc + len(rest) | spread(n - u32(1), acc + len(rest), n, n)
}
`)
	for _, wanted := range []string{
		"u32 oak_count( u32 n, u32 acc, oak_view_u32 rest ) {",
		"return oak_count( ",
		"(oak_view_u32){ 0, 0 } )",
		"return oak_spread( ",
		"(oak_view_u32){ (u32[]){ n, n }, 2 } )",
	} {
		if !strings.Contains(self, wanted) {
			t.Fatalf("variadic self tail call missing %q:\n%s", wanted, self)
		}
	}
	mutual := generateC(t, `
even: (n: u32, acc: u32, rest: ...u32): u32 {
  n == u32(0) ? acc + len(rest) | odd(n - u32(1), acc + len(rest), n)
}
odd: (n: u32, acc: u32, rest: ...u32): u32 {
  n == u32(0) ? acc + len(rest) | even(n - u32(1), acc + len(rest))
}
`)
	for _, wanted := range []string{
		"u32 oak_even( u32 n, u32 acc, oak_view_u32 rest ) {",
		"return oak_odd( ",
		"(oak_view_u32){ (u32[]){ n }, 1 } )",
		"return oak_even( ",
	} {
		if !strings.Contains(mutual, wanted) {
			t.Fatalf("variadic mutual tail call missing %q:\n%s", wanted, mutual)
		}
	}
	for name, output := range map[string]string{"self": self, "mutual": mutual} {
		for _, unwanted := range []string{"while (1)", "__oak_tail_", "__oak_state"} {
			if strings.Contains(output, unwanted) {
				t.Fatalf("variadic %s tail call was lowered (%q):\n%s", name, unwanted, output)
			}
		}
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

func TestTailLoopShadowedParameterUsesPointerAlias(t *testing.T) {
	output := generateC(t, `
Step: type = | Done | More: u32
step: (n: u32): Step = n == u32(0) ? .Done | .More(n - u32(1))
count: (n: u32, acc: u32): u32 = step(n) ?
  | .Done => acc
  | .More(n) => count(n, acc + u32(1))
`)
	for _, wanted := range []string{
		"u32 *__oak_tail_param_0 = &n;",
		"while (1)",
		"*__oak_tail_param_0 = __oak_tail_0;",
		"acc = __oak_tail_1;",
		"continue;",
	} {
		if !strings.Contains(output, wanted) {
			t.Fatalf("shadowed tail-loop output missing %q:\n%s", wanted, output)
		}
	}
	if strings.Contains(output, "return oak_count") {
		t.Fatalf("tail call must not remain recursive:\n%s", output)
	}
}

func TestBracedTailCallInMatchArmLowersToContinue(t *testing.T) {
	output := generateC(t, `
count: (n: u32, acc: u32): u32 = n ?
  | 0 => acc
  | _ => { count(n - u32(1), acc + u32(1)) }
`)
	for _, wanted := range []string{"while (1)", "__oak_tail_0", "continue;"} {
		if !strings.Contains(output, wanted) {
			t.Fatalf("braced tail call missing %q:\n%s", wanted, output)
		}
	}
	if strings.Count(output, "oak_count(") != 2 {
		t.Fatalf("braced tail call stayed recursive (expected only prototype + definition):\n%s", output)
	}
}

func TestVoidTailLoopExitsOnBaseCase(t *testing.T) {
	output := generateC(t, `
fill: (n: u32, out: [*]u32): () = n == u32(0) ? { out[0] = out[0] + u32(1) } | fill(n - u32(1), out)
`)
	if !strings.Contains(output, "while (1)") || !strings.Contains(output, "continue;") || !strings.Contains(output, "return;") {
		t.Fatalf("void tail loop must emit loop, continue, and trailing return:\n%s", output)
	}
}

func TestStringLiteralPatternsInternedWhenOnlyInPatterns(t *testing.T) {
	output := generateC(t, `
f: (s: string): i32 = s ? | "alpha" => 1 | "beta" => 2 | _ => 42
main: (): i32 = f("gamma")
`)
	for _, wanted := range []string{
		"static const u8 str_lit_0[6] =",
		"static const u8 str_lit_1[5] =",
		"static const u8 str_lit_2[6] =",
		"oak_eq_string(",
	} {
		if !strings.Contains(output, wanted) {
			t.Fatalf("pattern string literal missing %q:\n%s", wanted, output)
		}
	}
}

func TestShadowedADTPayloadAndCatchAllBindingUsesADTType(t *testing.T) {
	output := generateC(t, `
E: type = | Val: u32 | B | C
helper: (e: E): u32 = e ? | .Val(v) => v | .B => u32(2) | .C => u32(42)
idx: (e: E): u32 = e ? | .Val(e) => e | other => helper(other)
`)
	if !strings.Contains(output, "oak_E other = oak__scrutinee_0;") {
		t.Fatalf("expected catch-all binding to declare oak_E:\n%s", output)
	}
}
