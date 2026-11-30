package compiler

import (
	"strings"
	"testing"
)

// A lowered tail call runs in its caller's frame: the loop of a self tail
// call and the engine of a trampoline group keep one frame for every step
// (docs/spec/85-discipline.md §2). A view or span of that frame's storage,
// passed to the call, would point at memory the next step uses for its own
// locals, so such a call stays a call. Lowered, the first programs here gave
// wrong results with no diagnostic: the callee read, through the borrow it
// was handed, the local it had just made itself.
//
// What an argument borrows is the borrow checker's answer, by the storage
// each loan traces to (borrowchecker/frame_borrow.go), not the argument's
// spelling: two of the programs pass the borrow as a field of a local record
// and as a pattern's binder, where nothing in the argument names the local,
// and one of the functions that must stay a loop slices the caller's storage
// through a record parameter.
//
// Each program runs compiled and interpreted and the two must agree. The
// emitted C is read as well: `kept` names the functions whose tail call must
// stay a call, `looped` the functions that must still compile to a loop,
// because what they pass outlives the step.
var tailFramePrograms = []struct {
	name, source string
	kept, looped []string
	group        string // the members of a mutual tail cycle, as the engine's comment lists them
	trampoline   bool   // whether that cycle must be one engine
}{
	{name: "span_of_a_local", kept: []string{"walk"}, source: `
walk: (s: [*]u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + s[u32(0)] * u32(10) + s[u32(1)] | {
    next: [2]u32 = [2]u32{ s[u32(1)], s[u32(0)] + u32(1) }
    s[u32(0)] = u32(99)
    walk(span(&next), n - u32(1), acc)
  }
}

main: (): i32 {
  start: [2]u32 = [2]u32{ u32(1), u32(2) }
  // (1,2) -> (2,2) -> (2,3) -> (3,3): 9 + 30 + 3
  i32_bits_u32(walk(span(&start), u32(3), u32(9)))
}
`},
	{name: "view_of_a_local", kept: []string{"walk"}, source: `
// the next step reads the view after it has made its own array
walk: (v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + v[u32(0)] | {
    next: [1]u32 = [1]u32{ n * u32(10) }
    seen: u32 = v[u32(0)]
    walk(view(&next), n - u32(1), acc + seen)
  }
}

main: (): i32 {
  start: [1]u32 = [1]u32{ u32(2) }
  // seen is 2, 30, 20; the last step adds 10
  i32_bits_u32(walk(view(&start), u32(3), u32(0)) - u32(20))
}
`},
	{name: "slice_of_a_local", kept: []string{"walk"}, source: `
walk: (v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + v[u32(0)] | {
    next: [2]u32 = [2]u32{ n * u32(10), u32(0) }
    seen: u32 = v[u32(0)]
    walk(next[0:1], n - u32(1), acc + seen)
  }
}

main: (): i32 {
  start: [1]u32 = [1]u32{ u32(2) }
  i32_bits_u32(walk(view(&start), u32(3), u32(0)) - u32(20))
}
`},
	{name: "local_view_of_a_local", kept: []string{"walk"}, source: `
walk: (v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + v[u32(0)] | {
    next: [1]u32 = [1]u32{ n * u32(10) }
    mine: []u32 = view(&next)
    seen: u32 = v[u32(0)]
    walk(mine, n - u32(1), acc + seen)
  }
}

main: (): i32 {
  start: [1]u32 = [1]u32{ u32(2) }
  i32_bits_u32(walk(view(&start), u32(3), u32(0)) - u32(20))
}
`},
	{name: "array_literal_behind_a_view", kept: []string{"walk"}, source: `
// the view is of the unnamed array the literal makes in this step
walk: (v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + v[u32(0)] | {
    mine: []u32 = [n * u32(10)]
    seen: u32 = v[u32(0)]
    walk(mine, n - u32(1), acc + seen)
  }
}

main: (): i32 {
  start: [1]u32 = [1]u32{ u32(2) }
  i32_bits_u32(walk(view(&start), u32(3), u32(0)) - u32(20))
}
`},
	{name: "view_of_a_parameter_passed_by_value", kept: []string{"walk"}, source: `
// the callee gets a new array and a view of the caller's copy of the old one
walk: (a: [1]u32, v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + v[u32(0)] | walk([1]u32{ a[0] + u32(10) }, view(&a), n - u32(1), acc + v[u32(0)])
}

main: (): i32 {
  first: [1]u32 = [1]u32{ u32(1) }
  seed: [1]u32 = [1]u32{ u32(5) }
  // v reads 5, 1, 11, 21
  i32_bits_u32(walk(first, view(&seed), u32(3), u32(4)))
}
`},
	{name: "result_of_a_call_given_a_local", kept: []string{"walk"}, source: `
rest[R]: (buf: View[u32, R], from: u32): View[u32, R] = subslice(buf, from, len(buf) - from)

walk: (v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + v[u32(0)] | {
    next: [2]u32 = [2]u32{ u32(0), n * u32(10) }
    whole: []u32 = view(&next)
    tail: []u32 = rest(whole, u32(1))
    seen: u32 = v[u32(0)]
    walk(tail, n - u32(1), acc + seen)
  }
}

main: (): i32 {
  start: [1]u32 = [1]u32{ u32(2) }
  i32_bits_u32(walk(view(&start), u32(3), u32(0)) - u32(20))
}
`},
	{name: "record_carrying_a_view_of_a_local", kept: []string{"walk"}, source: `
Cursor[R]: type = struct { data: View[u32, R], pos: u32 }

open[R]: (buf: View[u32, R]): Cursor[R] = Cursor { data: buf, pos: 0 }

walk[R]: (c: Cursor[R], n: u32, acc: u32): u32 {
  n == u32(0) ? acc + c.data[u32(0)] | {
    next: [1]u32 = [1]u32{ n * u32(10) }
    seen: u32 = c.data[u32(0)]
    walk(open(view(&next)), n - u32(1), acc + seen)
  }
}

main: (): i32 {
  start: [1]u32 = [1]u32{ u32(2) }
  // seen is 2, 30, 20; the last step adds 10
  i32_bits_u32(walk(open(view(&start)), u32(3), u32(0)) - u32(20))
}
`},
	{name: "local_record_carrying_a_view_of_a_local", kept: []string{"walk"}, source: `
Cursor[R]: type = struct { data: View[u32, R], pos: u32 }

open[R]: (buf: View[u32, R]): Cursor[R] = Cursor { data: buf, pos: 0 }

walk[R]: (c: Cursor[R], n: u32, acc: u32): u32 {
  n == u32(0) ? acc + c.data[u32(0)] | {
    next: [1]u32 = [1]u32{ n * u32(10) }
    seen: u32 = c.data[u32(0)]
    mine: Cursor = open(view(&next))
    walk(mine, n - u32(1), acc + seen)
  }
}

main: (): i32 {
  start: [1]u32 = [1]u32{ u32(2) }
  i32_bits_u32(walk(open(view(&start)), u32(3), u32(0)) - u32(20))
}
`},
	{name: "field_of_a_local_record", kept: []string{"walk"}, source: `
Cursor[R]: type = struct { data: View[u32, R], pos: u32 }

open[R]: (buf: View[u32, R]): Cursor[R] = Cursor { data: buf, pos: 0 }

// the argument is spelled as a field: the storage it borrows is not in it
walk: (v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + v[u32(0)] | {
    next: [1]u32 = [1]u32{ n * u32(10) }
    c: Cursor = open(view(&next))
    seen: u32 = v[u32(0)]
    walk(c.data, n - u32(1), acc + seen)
  }
}

main: (): i32 {
  start: [1]u32 = [1]u32{ u32(2) }
  i32_bits_u32(walk(view(&start), u32(3), u32(0)) - u32(20))
}
`},
	{name: "binder_over_a_local_view", kept: []string{"walk"}, source: `
// the argument is a pattern's binder over a view of this step's local
walk: (v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + v[u32(0)] | {
    next: [1]u32 = [1]u32{ n * u32(10) }
    w: []u32 = view(&next)
    seen: u32 = v[u32(0)]
    w ? | m => walk(m, n - u32(1), acc + seen)
  }
}

main: (): i32 {
  start: [1]u32 = [1]u32{ u32(2) }
  i32_bits_u32(walk(view(&start), u32(3), u32(0)) - u32(20))
}
`},
	{name: "reborrow_of_a_local_span_bound_by_a_pattern", kept: []string{"walk"}, source: `
// view(s) lends the span's window for reading (docs/spec/50-borrowing.md
// §2): the reader borrows what the span does, this step's local
walk: (v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + v[u32(0)] | {
    next: [1]u32 = [1]u32{ n * u32(10) }
    s: [*]u32 = span(&next)
    seen: u32 = v[u32(0)]
    view(s) ? | m => walk(m, n - u32(1), acc + seen)
  }
}

main: (): i32 {
  start: [1]u32 = [1]u32{ u32(2) }
  i32_bits_u32(walk(view(&start), u32(3), u32(0)) - u32(20))
}
`},
	{name: "reborrow_of_a_local_span_in_the_argument", kept: []string{"walk"}, source: `
walk: (v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + v[u32(0)] | {
    next: [1]u32 = [1]u32{ n * u32(10) }
    s: [*]u32 = span(&next)
    seen: u32 = v[u32(0)]
    walk(view(s), n - u32(1), acc + seen)
  }
}

main: (): i32 {
  start: [1]u32 = [1]u32{ u32(2) }
  i32_bits_u32(walk(view(&start), u32(3), u32(0)) - u32(20))
}
`},
	{name: "reborrow_of_a_span_parameter", looped: []string{"sum"}, source: `
// The reader of a span parameter is the caller's storage, and the loop it
// is handed to passes it along. The call that hands it over cannot be a
// function's own tail call today: the span is lent for that call, and
// nothing else the function may pass in the span's place outlives its
// frame (a part of the parameter has no known region, OAK-B0108; a span of
// a top-level array meets the function's own use of that array, OAK-B0102).
// borrowchecker/frame_borrow_test.go pins what is recorded on such a call.
sum: (v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc | sum(v, n - u32(1), acc + v[u32(0)])
}

enter: (s: [*]u32, n: u32): u32 {
  s[u32(0)] = s[u32(0)] + u32(1)
  view(s) ? | m => sum(m, n, u32(0))
}

main: (): i32 {
  cells: [1]u32 = [1]u32{ u32(5) }
  // 6, seven times
  i32_bits_u32(enter(span(&cells), u32(7)))
}
`},
	{name: "instance_of_a_generic_function", kept: []string{"walk_u32"}, looped: []string{"keep_u32"}, source: `
// one instance passes a span of its local, the other its span parameter
walk[T]: (seed: T, s: [*]u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + s[u32(0)] * u32(10) + s[u32(1)] | {
    next: [2]u32 = [2]u32{ s[u32(1)], s[u32(0)] + u32(1) }
    s[u32(0)] = u32(99)
    walk(seed, span(&next), n - u32(1), acc)
  }
}

keep[T]: (seed: T, s: [*]u32, n: u32): u32 {
  n == u32(0) ? s[u32(0)] - u32(99) | keep(seed, s, n - u32(1))
}

main: (): i32 {
  start: [2]u32 = [2]u32{ u32(1), u32(2) }
  i32_bits_u32(walk(u32(0), span(&start), u32(3), u32(9)) + keep(u32(0), span(&start), u32(3)))
}
`},
	{name: "mutual_spans_of_locals", group: "ping, pong", source: `
// ping hands a span of its local to itself on even steps, to pong on odd
ping: (s: [*]u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + s[u32(0)] | {
    mine: [1]u32 = [1]u32{ n * u32(10) }
    seen: u32 = s[u32(0)]
    n % u32(2) == u32(0) ? ping(span(&mine), n - u32(1), acc + seen) | pong(span(&mine), n - u32(1), acc + seen)
  }
}

pong: (s: [*]u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + s[u32(0)] | {
    mine: [1]u32 = [1]u32{ n * u32(10) + u32(1) }
    seen: u32 = s[u32(0)]
    ping(span(&mine), n - u32(1), acc + seen)
  }
}

main: (): i32 {
  start: [1]u32 = [1]u32{ u32(2) }
  // seen is 2, 40, 30, 21; the last step adds 10
  i32_bits_u32(ping(span(&start), u32(4), u32(0)) - u32(61))
}
`},
	{name: "borrows_that_outlive_the_step", looped: []string{"sum", "sum_rest", "fill", "lookup", "count", "drain", "step"}, group: "even, odd", trampoline: true, source: `
table: [4]u32 = [4]u32{ 4, 3, 2, 1 }

Cursor[R]: type = struct { data: View[u32, R], pos: u32 }

open[R]: (buf: View[u32, R]): Cursor[R] = Cursor { data: buf, pos: 0 }

// a view parameter passed along
sum: (v: []u32, i: u32, acc: u32): u32 {
  i == len(v) ? acc | sum(v, i + u32(1), acc + v[i])
}

// a local bound from the view parameter
sum_rest: (v: []u32, acc: u32): u32 {
  len(v) == u32(0) ? acc | {
    rest: []u32 = subslice(v, u32(1), len(v) - u32(1))
    sum_rest(rest, acc + v[u32(0)])
  }
}

// a span parameter passed along and written through
fill: (s: [*]u32, i: u32, acc: u32): u32 {
  i == len(s) ? acc | {
    s[i] = i + u32(1)
    fill(s, i + u32(1), acc + s[i])
  }
}

// a view of a top-level array
lookup: (v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc | lookup(view(&table), n - u32(1), acc + v[n - u32(1)])
}

// a record parameter that carries a view, passed along
count[R]: (c: Cursor[R], n: u32, acc: u32): u32 {
  n == u32(0) ? acc | count(c, n - u32(1), acc + c.data[u32(0)])
}

// a record made from the view inside the record parameter
drain[R]: (c: Cursor[R], n: u32, acc: u32): u32 {
  n == u32(0) ? acc | drain(open(c.data), n - u32(1), acc + c.data[u32(0)])
}

// a slice of the view inside the record parameter
step[R]: (c: Cursor[R], v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc | step(c, c.data[0:1], n - u32(1), acc + v[u32(0)])
}

// members of a group that pass their span parameter along
even: (s: [*]u32, n: u32): u32 {
  n == u32(0) ? s[u32(0)] | {
    s[u32(0)] = s[u32(0)] + u32(1)
    odd(s, n - u32(1))
  }
}

odd: (s: [*]u32, n: u32): u32 {
  n == u32(0) ? s[u32(0)] | even(s, n - u32(1))
}

main: (): i32 {
  data: [4]u32 = [4]u32{ u32(1), u32(2), u32(3), u32(4) }
  assert(sum(view(&data), u32(0), u32(0)) == u32(10))
  assert(sum_rest(view(&data), u32(0)) == u32(10))
  cells: [4]u32
  assert(fill(span(&cells), u32(0), u32(0)) == u32(10))
  // the first step reads data, the others the table: 4 + 2 + 3 + 4
  assert(lookup(view(&data), u32(4), u32(0)) == u32(13))
  steps: [1]u32
  // the even member adds one on three of six steps
  assert(even(span(&steps), u32(6)) == u32(3))
  assert(count(open(view(&data)), u32(5), u32(0)) == u32(5))
  assert(drain(open(view(&data)), u32(5), u32(0)) == u32(5))
  assert(step(open(view(&data)), view(&data), u32(5), u32(0)) == u32(5))
  42
}
`},
}

func TestE2ETailCallBorrowingTheFrame(t *testing.T) {
	for _, program := range tailFramePrograms {
		t.Run(program.name, func(t *testing.T) {
			emitted, err := New().WithSource("tail_"+program.name+".oak", program.source).EmitC().Get()
			if err != nil {
				t.Fatalf("compilation failed: %v", err)
			}
			for _, name := range program.kept {
				if looped, found := compilesToLoop(emitted, name); !found || looped {
					t.Fatalf("%s must keep its tail call (found=%v, loop=%v):\n%s", name, found, looped, emitted)
				}
			}
			for _, name := range program.looped {
				if looped, found := compilesToLoop(emitted, name); !found || !looped {
					t.Fatalf("%s passes nothing of its frame and must still be a loop (found=%v, loop=%v):\n%s", name, found, looped, emitted)
				}
			}
			if program.group != "" {
				if engine := strings.Contains(emitted, "trampoline for mutual tail recursion: "+program.group); engine != program.trampoline {
					t.Fatalf("trampoline for %s: emitted=%v, want %v:\n%s", program.group, engine, program.trampoline, emitted)
				}
			}
			code, abnormal := buildAndRun(t, "tail_"+program.name, program.source)
			if abnormal || code != 42 {
				t.Fatalf("compiled: exit = (%d, abnormal=%v), want 42", code, abnormal)
			}
			if got := interpretChecked(t, program.source); got != 42 {
				t.Fatalf("interpreted: %d, want 42", got)
			}
		})
	}
}

// compilesToLoop finds the C definition of an Oak function and reports
// whether its body is the loop a lowered self tail call makes.
func compilesToLoop(emitted, name string) (looped, found bool) {
	at := strings.Index(emitted, "// @identifier: "+name+"\n")
	if at < 0 {
		return false, false
	}
	definition := emitted[at:]
	open := strings.Index(definition, ") {\n")
	if open < 0 {
		return false, false
	}
	body := strings.TrimLeft(definition[open+len(") {\n"):], " \t")
	return strings.HasPrefix(body, "while (1) {"), true
}

// The shapes beside the rule. A deferred statement runs after the block's
// value (docs/spec/10-syntax.md §4b), so a call before it is not the last
// thing the function does, and a call inside an unsafe block is a statement
// of that block: neither is a tail call, and recursion through either is
// refused. A function literal that captures a local travels as arguments to
// a clone of its callee (docs/spec/60-effects-allocation.md §11), and the
// clone's signature differs from the caller's, so the two are never one
// trampoline; passed to the function's own tail call it is refused. A record
// crosses a call with a view only under a region
// (docs/spec/50-borrowing.md §8c), which a function gives it: written as a
// literal in the argument it is refused, and so is a sum type that carries a
// view as a parameter, so neither reaches a tail call.
func TestTailCallSiblingsAreRefusedOrStayCalls(t *testing.T) {
	for _, refused := range []struct{ name, source, code string }{
		{"deferred statement after the call", `
note: (log: [*]u32, at: u32, value: u32): () { log[at] = value }
walk: (log: [*]u32, n: u32): u32 {
  defer note(log, n, n + u32(10))
  n == u32(0) ? u32(42) | walk(log, n - u32(1))
}
main: (): i32 {
  slots: [4]u32
  i32_bits_u32(walk(span(&slots), u32(3)))
}
`, "OAK-D0101"},
		{"call inside an unsafe block", `
total: u32 = 0
drain: (n: u32): () {
  unsafe {
    total = total + n
    n == u32(0) ? { } | { drain(n - u32(1)) }
  }
}
main: (): i32 {
  drain(u32(8))
  i32_bits_u32(total + u32(6))
}
`, "OAK-D0101"},
		{"capturing literal passed to the function's own tail call", `
walk: (f: (u32) -> u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc | {
    cells: [2]u32 = [2]u32{ n, n * u32(2) }
    v: []u32 = view(&cells)
    walk(fn(i: u32): u32 = v[i % u32(2)], n - u32(1), acc + f(n))
  }
}
inc: (x: u32): u32 = x + u32(1)
main: (): i32 = i32_bits_u32(walk(inc, u32(3), u32(0)))
`, "OAK-T0401"},
		{"record literal carrying a view of a local as the argument", `
Cursor[R]: type = struct { data: View[u32, R], pos: u32 }
walk[R]: (c: Cursor[R], n: u32, acc: u32): u32 {
  n == u32(0) ? acc + c.data[u32(0)] | {
    next: [1]u32 = [1]u32{ n * u32(10) }
    walk(Cursor { data: view(&next), pos: 0 }, n - u32(1), acc + c.data[u32(0)])
  }
}
main: (): i32 = 0
`, "OAK-B0109"},
		{"sum type carrying a view as a parameter", `
Slot: type = Full: []u32 | Empty
first: (s: Slot): u32 = s ? | .Full(v) => v[u32(0)] | .Empty => u32(0)
walk: (s: Slot, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + first(s) | {
    next: [1]u32 = [1]u32{ n * u32(10) }
    walk(.Full(view(&next)), n - u32(1), acc + first(s))
  }
}
main: (): i32 = 0
`, "OAK-B0109"},
	} {
		t.Run(refused.name, func(t *testing.T) {
			_, err := New().WithSource("refused.oak", refused.source).EmitC().Get()
			if err == nil || !strings.Contains(err.Error(), refused.code) {
				t.Fatalf("want %s, got %v", refused.code, err)
			}
		})
	}
	const capturing = `
pong: (f: (u32) -> u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc | ping(n - u32(1), acc + f(n))
}

// the tail call passes a literal that captures a view of a local
ping: (n: u32, acc: u32): u32 {
  n == u32(0) ? acc | {
    cells: [2]u32 = [2]u32{ n, n * u32(2) }
    v: []u32 = view(&cells)
    pong(fn(i: u32): u32 = v[i % u32(2)], n - u32(1), acc)
  }
}

main: (): i32 {
  // 12 + 8 + 4, and 18 more
  i32_bits_u32(ping(u32(6), u32(18)))
}
`
	emitted, err := New().WithSource("capturing.oak", capturing).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	if strings.Contains(emitted, "trampoline for mutual tail recursion") {
		t.Fatalf("a caller and the clone made for its literal must not share an engine:\n%s", emitted)
	}
	if looped, found := compilesToLoop(emitted, "ping"); !found || looped {
		t.Fatalf("ping must keep its tail call (found=%v, loop=%v)", found, looped)
	}
	if code, abnormal := buildAndRun(t, "capturing", capturing); abnormal || code != 42 {
		t.Fatalf("compiled: exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	if got := interpretChecked(t, capturing); got != 42 {
		t.Fatalf("interpreted: %d, want 42", got)
	}
}

// A local may have the name of another package's top-level array. The view
// passed to the tail call is still a view of the local, and the call stays a
// call: a binding in scope hides the top-level owner of its name, so the
// name of the owner alone does not decide.
func TestE2ETailCallBorrowingALocalNamedLikeATopLevelArray(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": helloManifest,
		"lib/lib.oak": `package lib

pub walk: (v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + v[u32(0)] | {
    table: [1]u32 = [1]u32{ n * u32(10) }
    seen: u32 = v[u32(0)]
    walk(view(&table), n - u32(1), acc + seen)
  }
}
`,
		"main.oak": `package main

import("example.com/hello/lib")

table: [1]u32 = [1]u32{ 2 }

main: (): i32 {
  // seen is 2, 30, 20; the last step adds 10
  i32_bits_u32(lib.walk(view(&table), u32(3), u32(0)) - u32(20))
}
`,
	})
	if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || code != 42 {
		t.Fatalf("compiled: exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	if got := interpretModule(t, root); got != 42 {
		t.Fatalf("interpreted: %d, want 42", got)
	}
}
