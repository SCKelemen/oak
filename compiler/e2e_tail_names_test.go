package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/discipline"
)

// Functions that tail-call each other share one loop when they take the same
// parameter types in the same order and return the same type
// (docs/spec/85-discipline.md §2). What each calls its parameters is its
// own. The review found the choice made by name (optimizer F5): `is_even(n)`
// and `is_odd(m)` stayed calls, three million of them overflowed the stack
// at `--opt 0`, and the build said nothing, while the same two functions
// with one name between them ran in one frame.
//
// The programs with an engine are deep enough to overflow the stack as
// calls. Each runs compiled with a C compiler that eliminates no call
// (-O0), so the engine alone keeps the stack flat, and interpreted, and both
// give 42. The other programs are the cycles beside the rule, which stay
// calls: each is recorded as OAK-D0102, once, and runs to 42 at a depth
// calls can reach.
var tailNamePrograms = []struct {
	name, source string
	group        string // the members of the cycle, as the engine's comment lists them
	engine       bool   // whether the cycle is one engine; otherwise it is recorded
}{
	{name: "own_names", group: "is_even, is_odd", engine: true, source: `
is_even: (n: u32): Bool = n == u32(0) ? true | is_odd(n - u32(1))
is_odd: (m: u32): Bool = m == u32(0) ? false | is_even(m - u32(1))

main: (): i32 {
  is_even(u32(3000000)) ? 42 | 1
}
`},
	{name: "names_exchanged", group: "left, right", engine: true, source: `
// each calls its first parameter what the other calls its second
left: (n: u32, m: u32): u32 = n == u32(0) ? m | right(n - u32(1), m + u32(2))
right: (m: u32, n: u32): u32 = m == u32(0) ? n | left(m - u32(1), n + u32(1))

main: (): i32 {
  // a million steps add 2 and a million add 1
  i32_bits_u32(left(u32(2000000), u32(0)) - u32(2999958))
}
`},
	{name: "three_functions", group: "first, second, third", engine: true, source: `
first: (n: u32, acc: u32): u32 = n == u32(0) ? acc | second(n - u32(1), acc + u32(1))
second: (count: u32, sum: u32): u32 = count == u32(0) ? sum | third(count - u32(1), sum + u32(2))
third: (k: u32, total: u32): u32 = k == u32(0) ? total | first(k - u32(1), total + u32(3))

main: (): i32 {
  i32_bits_u32(first(u32(3000000), u32(0)) - u32(5999958))
}
`},
	{name: "binder_named_like_the_parameter", group: "ping, pong", engine: true, source: `
Step: type = | Done | More: u32
step: (n: u32): Step = n == u32(0) ? .Done | .More(n - u32(1))

// the arm's binder hides the parameter it is named after
ping: (n: u32, acc: u32): u32 = step(n) ?
  | .Done => acc
  | .More(n) => pong(n, acc + u32(1))
pong: (m: u32, sum: u32): u32 = step(m) ?
  | .Done => sum
  | .More(m) => ping(m, sum + u32(1))

main: (): i32 {
  i32_bits_u32(ping(u32(1000000), u32(0)) - u32(999958))
}
`},
	{name: "assigned_parameter", group: "gather, spread", engine: true, source: `
// a parameter is the function's own variable
gather: (n: u32, acc: u32): u32 {
  acc = acc + u32(2)
  n == u32(0) ? acc | spread(n - u32(1), acc)
}
spread: (m: u32, total: u32): u32 {
  total = total + u32(1)
  m == u32(0) ? total | gather(m - u32(1), total)
}

main: (): i32 {
  // gather runs 500001 times and spread 500000
  i32_bits_u32(gather(u32(1000000), u32(0)) - u32(1499960))
}
`},
	{name: "view_passed_on", group: "back, front", engine: true, source: `
// each passes its caller's view on under its own name
front: (v: []u32, n: u32, acc: u32): u32 = n == u32(0) ? acc + v[u32(0)] | back(v, n - u32(1), acc + v[u32(1)])
back: (data: []u32, k: u32, sum: u32): u32 = k == u32(0) ? sum + data[u32(1)] | front(data, k - u32(1), sum + data[u32(0)])

main: (): i32 {
  cells: [2]u32 = [2]u32{ u32(1), u32(2) }
  i32_bits_u32(front(view(&cells), u32(1000000), u32(0)) - u32(1499959))
}
`},
	{name: "record_by_value", group: "lower, raise", engine: true, source: `
Pair: type = struct { lo: u32, hi: u32 }

raise: (p: Pair, n: u32): u32 = n == u32(0) ? p.lo + p.hi | lower(Pair { lo: p.lo + u32(1), hi: p.hi }, n - u32(1))
lower: (q: Pair, k: u32): u32 = k == u32(0) ? q.lo + q.hi | raise(Pair { lo: q.lo, hi: q.hi + u32(2) }, k - u32(1))

main: (): i32 {
  i32_bits_u32(raise(Pair { lo: 0, hi: 0 }, u32(1000000)) - u32(1499958))
}
`},
	{name: "function_parameter", group: "drain, feed", engine: true, source: `
bump: (x: u32): u32 = x + u32(1)

feed: (f: (u32) -> u32, n: u32, acc: u32): u32 = n == u32(0) ? acc | drain(f, n - u32(1), f(acc))
drain: (g: (u32) -> u32, k: u32, sum: u32): u32 = k == u32(0) ? sum | feed(g, k - u32(1), g(sum))

main: (): i32 {
  i32_bits_u32(feed(bump, u32(1000000), u32(0)) - u32(999958))
}
`},
	{name: "unit_result", group: "tick, tock", engine: true, source: `
tick: (out: [*]u32, n: u32): () = n == u32(0) ? { out[u32(0)] = out[u32(0)] + u32(1) } | tock(out, n - u32(1))
tock: (cells: [*]u32, k: u32): () = k == u32(0) ? { cells[u32(0)] = cells[u32(0)] + u32(2) } | tick(cells, k - u32(1))

main: (): i32 {
  slot: [1]u32 = [1]u32{ u32(41) }
  tick(span(&slot), u32(1000000))
  i32_bits_u32(slot[u32(0)])
}
`},
	{name: "member_that_also_calls_itself", group: "hop, skip", engine: true, source: `
skip: (n: u32, acc: u32): u32 {
  n == u32(0) ? acc | {
    n % u32(3) == u32(0) ? hop(n - u32(1), acc + u32(1)) | skip(n - u32(1), acc + u32(2))
  }
}
hop: (k: u32, sum: u32): u32 = k == u32(0) ? sum | skip(k - u32(1), sum + u32(3))

main: (): i32 {
  i32_bits_u32(skip(u32(1000000), u32(0)) - u32(1999958))
}
`},
	{name: "generic_instances", group: "ping_u32, pong_u32", engine: true, source: `
// the instances are functions like any other
ping[T]: (x: T, n: u32): T = n == u32(0) ? x | pong[T](x, n - u32(1))
pong[T]: (y: T, k: u32): T = k == u32(0) ? y | ping[T](y, k - u32(1))

main: (): i32 {
  i32_bits_u32(ping[u32](u32(42), u32(3000000)))
}
`},
	{name: "names_of_layout_queries", group: "align_of, size_of", engine: true, source: `
// functions with bodies under the names of layout queries: each is known
// to the compiler under an internal name, and the engine is named as the
// functions are named in C, by the names the program gave them
size_of: (n: u32, acc: u32): u32 = n == u32(0) ? acc | align_of(n - u32(1), acc + u32(1))
align_of: (m: u32, sum: u32): u32 = m == u32(0) ? sum | size_of(m - u32(1), sum + u32(1))

main: (): i32 {
  i32_bits_u32(size_of(u32(3000000), u32(42)) - u32(3000000))
}
`},
	{name: "a_layout_query_beside_a_plain_name", group: "advance, size_of", engine: true, source: `
// one member under a layout query's name and one under a plain name: the
// compiler has the first under an internal name, which would come before
// every other, and the members are listed in the order of the names the
// program gave them all the same
advance: (n: u32, acc: u32): u32 = n == u32(0) ? acc | size_of(n - u32(1), acc + u32(1))
size_of: (m: u32, sum: u32): u32 = m == u32(0) ? sum | advance(m - u32(1), sum + u32(1))

main: (): i32 {
  i32_bits_u32(advance(u32(3000000), u32(42)) - u32(3000000))
}
`},
	{name: "an_instance_beside_a_plain_name", group: "apple, ping_u32", engine: true, source: `
// an instance of a generic function and a function of the package: the
// instance has an internal name too, and is listed by its spelling
ping[T]: (x: T, n: u32): u32 = n == u32(0) ? u32(42) | apple(n - u32(1), n - u32(1))
apple: (y: u32, k: u32): u32 = k == u32(0) ? u32(42) | ping[u32](y, k - u32(1))

main: (): i32 {
  i32_bits_u32(apple(u32(7), u32(3000000)))
}
`},
	{name: "parameter_counts_differ", group: "narrow, wide", source: `
wide: (n: u32, acc: u32): u32 = n == u32(0) ? acc | narrow(n - u32(1))
narrow: (m: u32): u32 = m == u32(0) ? u32(7) | wide(m - u32(1), m + u32(41))

main: (): i32 {
  i32_bits_u32(wide(u32(10), u32(0)))
}
`},
	{name: "parameter_types_differ", group: "large, small", source: `
small: (n: u32, acc: u32): u32 = n == u32(0) ? acc | large(u64(n) - u64(1), acc + u32(4))
large: (m: u64, sum: u32): u32 = m == u64(0) ? sum | small(u32_trunc_u64(m) - u32(1), sum + u32(4))

main: (): i32 {
  i32_bits_u32(small(u32(10), u32(2)))
}
`},
	{name: "through_a_method", group: "Dev::step, walk", source: `
Dev: type = A | B
fn (d: Dev) step(n: u32, acc: u32): u32 = n == u32(0) ? acc | walk(d, n - u32(1), acc + u32(1))
walk: (dev: Dev, k: u32, sum: u32): u32 = k == u32(0) ? sum | dev.step(k - u32(1), sum + u32(1))

main: (): i32 {
  i32_bits_u32(walk(Dev.A, u32(10), u32(32)))
}
`},
	{name: "argument_borrows_the_frame", group: "fill, pass", source: `
// the next step reads the view after it has made its own array, so the
// call that hands it over keeps its frame, whatever the parameters are named
fill: (v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + v[u32(0)] | {
    next: [1]u32 = [1]u32{ n * u32(10) }
    seen: u32 = v[u32(0)]
    pass(view(&next), n - u32(1), acc + seen)
  }
}
pass: (data: []u32, k: u32, sum: u32): u32 = fill(data, k, sum)

main: (): i32 {
  start: [1]u32 = [1]u32{ u32(2) }
  // seen is 2, 30, 20; the last step adds 10
  i32_bits_u32(fill(view(&start), u32(3), u32(0)) - u32(20))
}
`},
}

func TestE2EMutualTailCallsShareALoopByPositionAndType(t *testing.T) {
	for _, program := range tailNamePrograms {
		t.Run(program.name, func(t *testing.T) {
			recorded := 0
			comp := New().WithSource(program.name+".oak", program.source).WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d != nil && d.Code == string(discipline.CodeTailRecursionObligation) {
					recorded++
				}
			})
			emitted, err := comp.EmitC().Get()
			if err != nil {
				t.Fatalf("compilation failed: %v", err)
			}
			engine := strings.Contains(emitted, "/* trampoline for mutual tail recursion: "+program.group+" */")
			if engine != program.engine {
				t.Fatalf("engine for %s: emitted=%v, want %v:\n%s", program.group, engine, program.engine, emitted)
			}
			// The engine is named by the members as the comment lists them:
			// by the names their C symbols are made from, in that order,
			// whatever names the compiler has for them.
			if name := "oak_tramp_" + strings.ReplaceAll(program.group, ", ", "_"); engine && !strings.Contains(program.group, "::") && !strings.Contains(emitted, " "+name+"(") {
				t.Fatalf("no engine named %s:\n%s", name, emitted)
			}
			// What the build lowers it does not record, and what it records
			// it has not lowered: the record is the build saying that these
			// calls stay calls.
			if want := map[bool]int{true: 0, false: 1}[program.engine]; recorded != want {
				t.Fatalf("recorded %s %d time(s), want %d", discipline.CodeTailRecursionObligation, recorded, want)
			}
			if _, code, abnormal := buildAndRunOutput(t, "names_"+program.name, program.source, "-O0"); abnormal || code != 42 {
				t.Fatalf("compiled at -O0: exit = (%d, abnormal=%v), want 42", code, abnormal)
			}
			if got := interpretChecked(t, program.source); got != 42 {
				t.Fatalf("interpreted: %d, want 42", got)
			}
		})
	}
}

// The review's program on every lane: each level of the C compiler's
// optimizer, the sanitizers, the native backend and the interpreter, and
// under the strict profile, which accepts it because nothing is recorded.
func TestE2EMutualTailCallsWithOwnParameterNamesOnEveryLane(t *testing.T) {
	source := tailNamePrograms[0].source
	if _, err := New().WithProfile("strict").WithSource("own_names.oak", source).Check().Get(); err != nil {
		t.Fatalf("the strict profile must accept a cycle the build lowers: %v", err)
	}
	for _, level := range []string{"-O0", "-O1", "-O2", "-O3"} {
		t.Run("cc"+level, func(t *testing.T) {
			if _, code, abnormal := buildAndRunOutput(t, "own_names_"+level[1:], source, level); abnormal || code != 42 {
				t.Fatalf("%s: exit = (%d, abnormal=%v), want 42", level, code, abnormal)
			}
		})
	}
	t.Run("sanitizers", func(t *testing.T) {
		if code, abnormal := runWithSanitizers(t, "own_names_san", source, "-O0"); abnormal || code != 42 {
			t.Fatalf("address and undefined-behavior sanitizers at -O0: exit = (%d, abnormal=%v), want 42", code, abnormal)
		}
	})
	t.Run("native", func(t *testing.T) {
		if code, abnormal := buildNativeAndRun(t, "own_names_native", New().WithSource("own_names.oak", source)); abnormal || code != 42 {
			t.Fatalf("native: exit = (%d, abnormal=%v), want 42", code, abnormal)
		}
	})
	t.Run("interpreter", func(t *testing.T) {
		if got := interpretChecked(t, source); got != 42 {
			t.Fatalf("interpreted: %d, want 42", got)
		}
	})
}

// A native body that would reach its peer with an ordinary call is left to
// the C engine when the cycle has one (nativegen checkSiblingCalls). Nine
// parameters do not fit the argument registers, so these two are such
// bodies; with one set of names the engine took them, and with two the
// native bodies were kept and called each other a million times.
func TestE2ENativeStackArgumentTailCycleWithOwnNamesUsesTrampoline(t *testing.T) {
	requireArm64Host(t)
	const source = `
one(n,a,b,c,d,e,f,g,h: u32): u32 = n == u32(0) ? a | two(n-u32(1),h,a,b,c,d,e,f,g)
two(m,p,q,r,s,t,u,v,w: u32): u32 = one(m,p,q,r,s,t,u,v,w)
main(): i32 = i32_bits_u32(one(u32(1000001),u32(1),u32(2),u32(3),u32(4),u32(5),u32(6),u32(7),u32(42)))`
	comp := New().WithSource("stack_group_names.oak", source).WithNativeBodies().WithNativeAsm()
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, member := range []string{"one", "two"} {
		if !strings.Contains(model.NativeFallbacks[member], "trampoline") {
			t.Fatalf("%s missing bounded-stack fallback: %v", member, model.NativeFallbacks)
		}
	}
	if _, code, abnormal := buildAndRunFrom(t, "stack_group_names", comp, "-O0"); abnormal || code != 42 {
		t.Fatalf("exit=%d abnormal=%v", code, abnormal)
	}
}

// The backend lowers exactly the cycles the analysis accepted without a
// record, because the compile pipeline hands it the analysis's answer
// (SemanticModel.TailGroups). It used to ask again on the lowered tree and
// without the checker's types, and a call through a function value then
// reached every function of the right arity that the program uses as a
// value. Here apply calls a `(u32) -> u32`, and check, a `(u32) -> Bool`
// that the program hands to pick, calls into the cycle. With the types the
// cycle is is_even and is_odd alone. Without them it grew by apply and
// check and a call outside tail position, so the backend left it as calls:
// nothing was recorded, and three million calls overflowed the stack at
// -O0. The second program makes the same call through a callee that is
// itself an expression, which lowering copies and so leaves without the
// type the checker recorded for it.
func TestE2ETailCycleBesideACallThroughAFunctionValueIsLowered(t *testing.T) {
	for name, apply := range map[string]string{
		"callee is a parameter":   "apply: (f: (u32) -> u32, g: (u32) -> u32, x: u32): u32 = f(x)",
		"callee is an expression": "apply: (f: (u32) -> u32, g: (u32) -> u32, x: u32): u32 = (x == u32(0) ? f | g)(x)",
	} {
		t.Run(name, func(t *testing.T) {
			source := `
dec: (x: u32): u32 = x - u32(1)
` + apply + `
check: (n: u32): Bool = is_even(n)
pick: (f: (u32) -> Bool, n: u32): Bool = f(n)

is_even: (n: u32): Bool = n == u32(0) ? true | is_odd(apply(dec, dec, n))
is_odd: (n: u32): Bool = n == u32(0) ? false | is_even(apply(dec, dec, n))

main: (): i32 {
  pick(check, u32(10)) ? (is_even(u32(3000000)) ? 42 | 1) | 2
}
`
			recorded := 0
			comp := New().WithSource("beside.oak", source).WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d != nil && d.Code == string(discipline.CodeTailRecursionObligation) {
					recorded++
				}
			})
			emitted, err := comp.EmitC().Get()
			if err != nil {
				t.Fatalf("compilation failed: %v", err)
			}
			if recorded != 0 {
				t.Fatalf("recorded %s %d time(s), want none", discipline.CodeTailRecursionObligation, recorded)
			}
			if !strings.Contains(emitted, "/* trampoline for mutual tail recursion: is_even, is_odd */") {
				t.Fatalf("a cycle the analysis does not record must be one engine:\n%s", emitted)
			}
			if _, code, abnormal := buildAndRunOutput(t, "beside", source, "-O0"); abnormal || code != 42 {
				t.Fatalf("compiled at -O0: exit = (%d, abnormal=%v), want 42", code, abnormal)
			}
			if got := interpretChecked(t, source); got != 42 {
				t.Fatalf("interpreted: %d, want 42", got)
			}
		})
	}
}

// A cycle with a call outside tail position is refused whatever its
// parameters are named: that call needs its frame after the callee returns.
func TestMutualCycleWithACallOutsideTailPositionIsRefused(t *testing.T) {
	const source = `
is_even: (n: u32): Bool = n == u32(0) ? true | is_odd(n - u32(1))
is_odd: (m: u32): Bool = m == u32(0) ? false | !is_even(m - u32(1))

main: (): i32 {
  is_even(u32(10)) ? 42 | 1
}
`
	_, err := New().WithSource("refused.oak", source).EmitC().Get()
	if err == nil || !strings.Contains(err.Error(), string(discipline.CodeStackRecursion)) {
		t.Fatalf("want %s, got %v", discipline.CodeStackRecursion, err)
	}
}

// The interpreter makes no call for a tail call, so the cycles the C
// backend leaves as calls run in it at any depth: a million steps through
// two parameter lists, through a method, and with a view of the caller's
// local in hand, which an interpreted view keeps alive by itself.
func TestInterpreterRunsRecordedTailCyclesInOneFrame(t *testing.T) {
	for name, source := range map[string]string{
		"parameter counts differ": `
wide: (n: u32, acc: u32): u32 = n == u32(0) ? acc | narrow(n - u32(1))
narrow: (m: u32): u32 = m == u32(0) ? u32(7) | wide(m - u32(1), m + u32(41))

main: (): i32 {
  i32_bits_u32(wide(u32(1000000), u32(0)))
}
`,
		"through a method": `
Dev: type = A | B
fn (d: Dev) step(n: u32, acc: u32): u32 = n == u32(0) ? acc | walk(d, n - u32(1), acc + u32(1))
walk: (dev: Dev, k: u32, sum: u32): u32 = k == u32(0) ? sum | dev.step(k - u32(1), sum + u32(1))

main: (): i32 {
  i32_bits_u32(walk(Dev.A, u32(1000000), u32(0)) - u32(999958))
}
`,
		"argument borrows the frame": `
fill: (v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + v[u32(0)] | {
    next: [1]u32 = [1]u32{ n % u32(7) }
    seen: u32 = v[u32(0)]
    pass(view(&next), n - u32(1), acc + seen)
  }
}
pass: (data: []u32, k: u32, sum: u32): u32 = fill(data, k, sum)

main: (): i32 {
  start: [1]u32 = [1]u32{ u32(2) }
  // 142857 rounds of 0..6 and one more 1, after the 2
  i32_bits_u32(fill(view(&start), u32(1000000), u32(0)) - u32(2999958))
}
`,
	} {
		t.Run(name, func(t *testing.T) {
			if got := interpretChecked(t, source); got != 42 {
				t.Fatalf("interpreted: %d, want 42", got)
			}
		})
	}
}
