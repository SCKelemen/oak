package evaluator

import "testing"

// A tail call costs no frame (docs/spec/85-discipline.md section 2). The
// interpreter runs the callee in place of the body whose last action was the
// call, whatever the call reaches: the function itself, another function
// with another parameter list, a method, or a function held in a parameter.
//
// Each program makes a million tail calls. Made as ordinary calls they ended
// the Go runtime ("goroutine stack exceeds 1000000000-byte limit"), which a
// test cannot recover from, somewhere past a hundred thousand.
func TestTailCallsRunInTheCallersFrame(t *testing.T) {
	for name, program := range map[string]struct{ source, want string }{
		"the function itself, through a conditional": {`
count: (n: u32, acc: u32): u32 = n == u32(0) ? acc | count(n - u32(1), acc + u32(1))
count(u32(1000000), u32(0))`, "1000000"},
		"two functions with their own parameter names": {`
is_even: (n: u32): Bool = n == u32(0) ? true | is_odd(n - u32(1))
is_odd: (m: u32): Bool = m == u32(0) ? false | is_even(m - u32(1))
is_even(u32(1000001))`, "false"},
		"two functions with different parameter lists": {`
wide: (n: u32, acc: u32): u32 = n == u32(0) ? acc | narrow(n - u32(1))
narrow: (m: u32): u32 = m == u32(0) ? u32(7) | wide(m - u32(1), m + u32(41))
wide(u32(1000000), u32(0))`, "42"},
		"a block and a match arm that binds": {`
Step: type = | Done | More: u32
step: (n: u32): Step = n == u32(0) ? .Done | .More(n - u32(1))
walk: (n: u32, acc: u32): u32 {
  next: u32 = acc + u32(1)
  step(n) ?
    | .Done => acc
    | .More(rest) => { walk(rest, next) }
}
walk(u32(1000000), u32(0))`, "1000000"},
		"a method": {`
Dev: type = A | B
fn (d: Dev) step(n: u32, acc: u32): u32 = n == u32(0) ? acc | d.step(n - u32(1), acc + u32(1))
Dev.A.step(u32(1000000), u32(0))`, "1000000"},
		"a function held in a parameter": {`
hand: (f: (u32, u32) -> u32, n: u32, acc: u32): u32 = n == u32(0) ? acc | f(n - u32(1), acc + u32(1))
spin: (n: u32, acc: u32): u32 = hand(spin, n, acc)
spin(u32(1000000), u32(0))`, "1000000"},
		"a view of the caller's local": {`
fill: (v: []u32, n: u32, acc: u32): u32 {
  n == u32(0) ? acc + v[u32(0)] | {
    next: [1]u32 = [1]u32{ n % u32(7) }
    seen: u32 = v[u32(0)]
    fill(view(&next), n - u32(1), acc + seen)
  }
}
start: [1]u32 = [1]u32{ u32(2) }
fill(view(&start), u32(1000000), u32(0))`, "3000000"},
	} {
		t.Run(name, func(t *testing.T) {
			got := testEval(program.source)
			if got == nil || got.Inspect() != program.want {
				t.Fatalf("got %v, want %s", got, program.want)
			}
		})
	}
}

// Only the last action of a body is a tail call. A call whose value the body
// still uses, a call a later statement follows, and a call that is the last
// statement of a loop or a conditional statement are ordinary calls, and
// their results are what the body goes on with.
func TestOnlyTheLastActionIsATailCall(t *testing.T) {
	for name, program := range map[string]struct{ source, want string }{
		"the value is still used": {`
twice: (n: u32): u32 = n + n
after: (n: u32): u32 = twice(n) + u32(2)
after(u32(20))`, "42"},
		"a statement follows": {`
twice: (n: u32): u32 = n + n
after: (n: u32): u32 {
  got: u32 = twice(n)
  twice(got)
  got + u32(2)
}
after(u32(20))`, "42"},
		"a call in a loop's body": {`
bump: (cells: [*]u32): () { cells[u32(0)] = cells[u32(0)] + u32(1) }
fill: (cells: [*]u32, n: u32): u32 {
  i: u32 = u32(0)
  while i < n {
    bump(cells)
    i = i + u32(1)
  }
  cells[u32(0)]
}
slot: [1]u32 = [1]u32{ u32(2) }
fill(span(&slot), u32(40))`, "42"},
		"a call whose result is discarded last": {`
bump: (cells: [*]u32): u32 {
  cells[u32(0)] = cells[u32(0)] + u32(1)
  cells[u32(0)]
}
poke: (cells: [*]u32): () {
  _ = bump(cells)
}
slot: [1]u32 = [1]u32{ u32(41) }
poke(span(&slot))
slot[u32(0)]`, "42"},
	} {
		t.Run(name, func(t *testing.T) {
			got := testEval(program.source)
			if got == nil || got.Inspect() != program.want {
				t.Fatalf("got %v, want %s", got, program.want)
			}
		})
	}
}
