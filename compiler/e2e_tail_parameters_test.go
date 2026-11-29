package compiler

import "testing"

// A tail call the C backend lowers to a loop or a trampoline
// (docs/spec/85-discipline.md §2) copies each argument into a temporary and
// then rebinds the parameters in the frame it reuses. The temporary has to be
// declared as the parameter is, and what it holds has to outlive the step
// that made it. Each program here runs compiled and interpreted, and the two
// must agree.
//
// A variadic parameter is a view of a stack array of the calling frame
// (docs/spec/10-syntax.md §3), which a temporary cannot keep, so a tail call
// to a variadic function stays a call. Lowered, the first three programs
// failed: a tail call that passed no trailing argument left the previous
// bundle in place (87 instead of 42, with no diagnostic), one that passed
// some assigned the first of them to the view, and a trampoline declared the
// parameter with its element type, neither of which compiled.
//
// The other two hold the kinds the lowering does copy. A function-typed
// parameter is a C function pointer, whose temporary was once declared
// `void`; TestE2ECapturingClosureShapesCompiled and
// TestMutualTailCallSwapsFunctions cover the clone of a capturing literal
// and the trampoline, and the program here runs the loop itself through the
// pointer. TestE2ELeanFunctionArguments runs that loop too, but its name
// puts it among the Lean-backed tests, and a run that skips those never
// builds its C. The last program has every kind that was always copied
// correctly, so a change to how a temporary is declared meets them too.
var tailParameterPrograms = []struct{ name, source string }{
	{"variadic_no_trailing_argument", `
count: (n: u32, acc: u32, rest: ...u32): u32 {
  n == u32(0) ? acc + len(rest) | count(n - u32(1), acc + len(rest) * u32(14))
}

main: (): i32 {
  // three trailing arguments on entry, none after: 42 + 0 + 0
  i32_bits_u32(count(u32(2), u32(0), u32(7), u32(8), u32(9)))
}
`},
	{"variadic_trailing_arguments", `
count: (n: u32, acc: u32, rest: ...u32): u32 {
  n == u32(0) ? acc + rest[u32(0)] * u32(12) + rest[u32(1)] | count(n - u32(1), acc + len(rest) * u32(5), n, acc)
}

main: (): i32 {
  // rest is empty, then (3, 0), (2, 0), (1, 10); acc is 0, 0, 10, 20: 20 + 12 + 10
  i32_bits_u32(count(u32(3), u32(0)))
}
`},
	{"variadic_mutual", `
even: (n: u32, acc: u32, rest: ...u32): u32 {
  n == u32(0) ? acc + len(rest) | odd(n - u32(1), acc + len(rest) * u32(14))
}

odd: (n: u32, acc: u32, rest: ...u32): u32 {
  n == u32(0) ? acc + len(rest) | even(n - u32(1), acc + len(rest) * u32(14))
}

tick: (n: u32, acc: u32, rest: ...u32): u32 {
  n == u32(0) ? acc + rest[u32(0)] * u32(12) + rest[u32(1)] | tock(n - u32(1), acc + len(rest) * u32(5), n, acc)
}

tock: (n: u32, acc: u32, rest: ...u32): u32 {
  n == u32(0) ? acc + rest[u32(0)] * u32(12) + rest[u32(1)] | tick(n - u32(1), acc + len(rest) * u32(5), n, acc)
}

main: (): i32 {
  // three trailing arguments on entry, none after: 42 + 0 + 0
  assert(even(u32(2), u32(0), u32(7), u32(8), u32(9)) == u32(42))
  // rest is empty, then (3, 0), (2, 0), (1, 10); acc is 0, 0, 10, 20: 20 + 12 + 10
  assert(tick(u32(3), u32(0)) == u32(42))
  42
}
`},
	{"function_values", `
inc: (x: u32): u32 = x + u32(1)
dbl: (x: u32): u32 = x * u32(2)

// the function parameter is passed along unchanged
sum_to: (f: (u32) -> u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc | sum_to(f, n - u32(1), acc + f(n))
}

// two function parameters trade places on every step
alt: (f: (u32) -> u32, g: (u32) -> u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc | alt(g, f, n - u32(1), f(acc))
}

// the tail call passes a function literal that captures nothing
after: (f: (u32) -> u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc | after(fn(x: u32): u32 = x + u32(2), n - u32(1), f(acc))
}

main: (): i32 {
  // inc(3) + inc(2) + inc(1)
  assert(sum_to(inc, u32(3), u32(0)) == u32(9))
  // inc, dbl, inc, dbl, inc over 4: 5, 10, 11, 22, 23
  assert(alt(inc, dbl, u32(5), u32(4)) == u32(23))
  // inc once, then + 2 three times over 3: 4, 6, 8, 10
  assert(after(inc, u32(4), u32(3)) == u32(10))
  42
}
`},
	{"other_parameter_kinds", `
Pair: type = struct { x: u32, y: u32 }
Mode: type = Plain | Offset: u32
Option[T]: type = None | Some: T
Slot: type = u16 where value < u16(8)

TABLE: [8]u8 = [8]u8{ 1, 2, 3, 4, 5, 6, 7, 14 }
cells: [4]Atomic[u32]

// a view: each step passes the rest of the view it was given
sum_rest: (v: []u32, acc: u32): u32 {
  len(v) == u32(0) ? acc | {
    rest: []u32 = subslice(v, u32(1), len(v) - u32(1))
    sum_rest(rest, acc + v[u32(0)])
  }
}

// a view with a region: the same, returning the view
skip[R]: (buf: View[u8, R], n: u32): View[u8, R] {
  n == u32(0) ? buf | {
    rest: View[u8, R] = subslice(buf, u32(1), len(buf) - u32(1))
    skip(rest, n - u32(1))
  }
}

// a span: each step writes through the span it was given
fill: (s: [*]u32, i: u32, acc: u32): u32 {
  i == len(s) ? acc | {
    s[i] = i * u32(7)
    fill(s, i + u32(1), acc + s[i])
  }
}

// a record by value: each step builds the next from both fields
fib: (p: Pair, n: u32): u32 {
  n == u32(0) ? p.x + p.y | fib(Pair { x: p.y, y: p.x + p.y }, n - u32(1))
}

// two records trade places
swap: (a: Pair, b: Pair, n: u32): u32 {
  n == u32(0) ? a.x * u32(10) + b.y | swap(b, a, n - u32(1))
}

// a tagged union: the next value is built from the payload of this one
step: (m: Mode, n: u32, acc: u32): u32 {
  n == u32(0) ? acc | {
    m ? | .Plain => step(.Offset(n), n - u32(1), acc + u32(1)) | .Offset(o) => step(.Plain, n - u32(1), acc + o)
  }
}

// an instance of a generic sum type
flip: (o: Option[u32], n: u32, acc: u32): u32 {
  n == u32(0) ? acc | {
    o ? | .None => flip(.Some(n), n - u32(1), acc + u32(1)) | .Some(v) => flip(.None, n - u32(1), acc + v)
  }
}

// an array by value: each step passes a rotated copy
rot: (a: [4]u32, n: u32): u32 {
  n == u32(0) ? a[0] * u32(8) + a[1] * u32(4) + a[2] * u32(2) + a[3] | rot([4]u32{ a[1], a[2], a[3], a[0] }, n - u32(1))
}

// an array by value: the callee stores into its own copy and passes it on
bump: (a: [4]u32, i: u32): u32 {
  i == u32(4) ? a[0] + a[1] + a[2] + a[3] | {
    a[i] = a[i] + i
    bump(a, i + u32(1))
  }
}

// a refined scalar: each step constructs the next index
walk: (i: Slot, acc: u32): u32 {
  i == u16(7) ? acc + u32(TABLE[i]) | walk(Slot(i + u16(1)), acc + u32(TABLE[i]))
}

// atomic cells through a span
drain: (c: [*]Atomic[u32], i: u32, acc: u32): u32 {
  i == len(c) ? acc | drain(c, i + u32(1), acc + atomic_fetch_add_relaxed(c[i], i + u32(1)) + atomic_load_relaxed(c[i]))
}

// two strings trade places
pick: (s: string, t: string, n: u32): u32 {
  n == u32(0) ? len(s) * u32(10) + len(t) | pick(t, s, n - u32(1))
}

// scalars of several widths
mix: (x: f64, on: Bool, wide: u128, n: u32): u32 {
  n == u32(0) ? {
    low: u32 = u32_trunc_u64(u64_trunc_u128(wide))
    on && x == 2.0 ? low + u32(2) | u32(0)
  } | mix(x + 0.5, !on, wide + u128(1), n - u32(1))
}

// an instance of a generic function
keep[T]: (x: T, n: u32): T {
  n == u32(0) ? x | keep(x, n - u32(1))
}

main: (): i32 {
  data: [4]u32 = [4]u32{ u32(9), u32(10), u32(11), u32(12) }
  assert(sum_rest(view(&data), u32(0)) == u32(42))
  bytes: [4]u8 = [4]u8{ 1, 2, 42, 4 }
  skipped: []u8 = skip(view(&bytes), u32(2))
  assert(skipped[u32(0)] == u8(42))
  filled: [4]u32
  // 0 + 7 + 14 + 21
  assert(fill(span(&filled), u32(0), u32(0)) == u32(42))
  assert(filled[u32(3)] == u32(21))
  // (0,1) (1,1) (1,2) (2,3) (3,5) (5,8)
  assert(fib(Pair { x: u32(0), y: u32(1) }, u32(5)) == u32(13))
  // three swaps leave a = (3,4), b = (1,2)
  assert(swap(Pair { x: u32(1), y: u32(2) }, Pair { x: u32(3), y: u32(4) }, u32(3)) == u32(32))
  // Plain,4 -> Offset(4),3,1 -> Plain,2,5 -> Offset(2),1,6 -> Plain,0,8
  assert(step(.Plain, u32(4), u32(0)) == u32(8))
  assert(flip(.None, u32(4), u32(0)) == u32(8))
  start: [4]u32 = [4]u32{ u32(1), u32(2), u32(3), u32(0) }
  // one rotation: 2, 3, 0, 1
  assert(rot(start, u32(1)) == u32(29))
  // 6 + (0 + 1 + 2 + 3); the caller's array is untouched
  assert(bump(start, u32(0)) == u32(12))
  assert(start[u32(3)] == u32(0))
  assert(walk(Slot(u16(0)), u32(0)) == u32(42))
  lent: [*]Atomic[u32] = span(&cells)
  // each cell is 0 before and i + 1 after: 1 + 2 + 3 + 4
  assert(drain(lent, u32(0), u32(0)) == u32(10))
  // three swaps: s = "abcd", t = "ab"
  assert(pick("ab", "abcd", u32(3)) == u32(42))
  // four steps: x = 2.0, on = true, wide = 40
  assert(mix(0.0, true, u128(36), u32(4)) == u32(42))
  kept: Pair = keep(Pair { x: u32(30), y: u32(5) }, u32(3))
  assert(keep(u32(7), u32(3)) + kept.x + kept.y == u32(42))
  42
}
`},
}

func TestE2ETailCallParameterKinds(t *testing.T) {
	for _, program := range tailParameterPrograms {
		t.Run(program.name, func(t *testing.T) {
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
