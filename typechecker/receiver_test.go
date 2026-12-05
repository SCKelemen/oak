package typechecker

import (
	"strings"
	"testing"
)

// The receiver of a uniform call that is itself a call is checked once
// (receiver.go; docs/spec/10-syntax.md section 13). The tests hold the
// checks of a line of calls to its length, and hold every other receiver
// to the check it had: one that is typed by the parameter it is given to
// is checked again against it.

// callLine is a function whose body is x.inc().inc()..., n calls.
func callLine(n int) string {
	return "inc: (v: u32): u32 = v + u32(1)\nf: (x: u32): u32 = x" + strings.Repeat(".inc()", n) + "\n"
}

// TestReceiverOfAUniformCallIsCheckedOnce counts the calls checked
// (internal/stats: call-checks) for a line of uniform calls and for one
// four times as long: at most four and a half times as many, and three for
// each call (the form as written, the call it is rewritten into, and the
// conversion in the callee's body is not one of the line). Checked again
// as an argument, each receiver was checked once for every call after it:
// 5,000 calls in a row took half a minute.
func TestReceiverOfAUniformCallIsCheckedOnce(t *testing.T) {
	const small, large = 250, 1000
	checks := func(n int) uint64 {
		source := callLine(n)
		before := callChecks.Load()
		tc := setupTypeChecker(source)
		tc.CheckProgram(parseProgram(source))
		if errs := tc.Errors(); len(errs) != 0 {
			t.Fatalf("a line of %d calls is refused: %v", n, errs)
		}
		return callChecks.Load() - before
	}
	few, many := checks(small), checks(large)
	if few == 0 || 10*many > 45*few {
		t.Errorf("%d calls checked for a line of %d and %d for a line of %d: more than 4.5 times as many for four times the line", few, small, many, large)
	}
	if many > 3*large {
		t.Errorf("%d calls checked for a line of %d: more than three for each", many, large)
	}
}

// TestUniformCallReceiversAreTypedAsBefore: a receiver that is a call
// keeps the type its check gave it, and a receiver of any other form is
// checked against the parameter it becomes the argument of. Each program
// is accepted or refused as it was.
func TestUniformCallReceiversAreTypedAsBefore(t *testing.T) {
	const helpers = "inc: (v: u32): u32 = v + u32(1)\nwide: (v: u32): u64 = u64(v)\nnext: (v: u64): u64 = v + u64(1)\nflag: (v: Bool): Bool = v\nsame[T]: (v: T): T = v\n"
	tests := []struct {
		name, source, refused string
	}{
		{"a call, then a call of another type", helpers + "f: (x: u32): u64 = x.inc().wide().next()\n", ""},
		{"a call with arguments", helpers + "add: (v: u32, w: u32): u32 = v + w\nf: (x: u32): u32 = x.add(u32(1)).add(x.inc()).inc()\n", ""},
		{"a generic call as the receiver", helpers + "f: (x: u32): u32 = same(x).inc().inc()\n", ""},
		{"a uniform call of a generic function", helpers + "f: (x: u32): u32 = x.inc().same().inc()\n", ""},
		{"a literal as the receiver", helpers + "f: (): u64 = 5.next()\n", ""},
		{"a conditional as the receiver", helpers + "f: (c: Bool): u64 = (c ? 1 | 2).next()\n", ""},
		{"a receiver that widens", helpers + "f: (x: u32): u64 = x.inc().next()\n", ""},
		{"a receiver of the wrong type", helpers + "f: (x: u32): Bool = x.inc().flag()\n", "argument 1: expected Bool, got u32"},
		{"a call that is refused as the receiver", helpers + "f: (x: u32): u32 = x.missing().inc()\n", "missing"},
		{"an index under a bound in the receiver", helpers + "f: (v: []u32, i: u32): u32 = i < len(v) ? v[i].inc().inc() | u32(0)\n", ""},
		{"a call holding an index under a bound", helpers + "f: (v: []u32, i: u32): u32 = i < len(v) ? inc(v[i]).inc() | u32(0)\n", ""},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			tc := setupTypeChecker(test.source)
			tc.CheckProgram(parseProgram(test.source))
			errs := strings.Join(tc.Errors(), "\n")
			switch {
			case test.refused == "" && errs != "":
				t.Fatalf("refused: %s\n%s", errs, test.source)
			case test.refused != "" && !strings.Contains(errs, test.refused):
				t.Fatalf("want a refusal that mentions %q, got: %s\n%s", test.refused, errs, test.source)
			}
			if tc.receiver.node != nil {
				t.Errorf("a receiver is still held when the check is done")
			}
			if strings.Contains(test.name, "index") && tc.ProvenIndexCount() != 1 {
				t.Errorf("%d accesses proven, want the one under the bound", tc.ProvenIndexCount())
			}
		})
	}
}

// TestStagedBindingsAreCounted: monomorphicStaged is the number of
// bindings in the open transactions (binder_state.go). When a check is
// done there is no transaction open and nothing staged, for a program that
// stages bindings as for one that is refused in the middle of a call.
func TestStagedBindingsAreCounted(t *testing.T) {
	for _, source := range []string{
		"same[T]: (v: T): T = v\nf: (x: u32): u32 = same(same(x))\n",
		"pair[T]: (a: T, b: T): T = a\nf: (x: u32, y: u64): u32 = pair(x, y)\n",
		"f: (x: u32): u32 {\n  g := fn(v) { v }\n  g(x) + g(u32(1))\n}\n",
		"f: (x: u32): u32 {\n  g := fn(v) { v }\n  h := g\n  h(x) + g(missing)\n}\n",
		callLine(20),
	} {
		tc := setupTypeChecker(source)
		tc.CheckProgram(parseProgram(source))
		staged := 0
		for _, transaction := range tc.monomorphicTransactions {
			staged += len(transaction)
		}
		if tc.monomorphicStaged != staged || len(tc.monomorphicTransactions) != 0 {
			t.Errorf("%d bindings counted as staged, %d staged in %d open transactions:\n%s", tc.monomorphicStaged, staged, len(tc.monomorphicTransactions), source)
		}
	}
}

// TestEnclosedScopeHoldsTheBorrowRecord: every scope holds the record the
// checker keeps for the borrow checker, so finding it is not a walk to the
// root (NewEnclosedTypeEnvironment).
func TestEnclosedScopeHoldsTheBorrowRecord(t *testing.T) {
	tc := setupTypeChecker("")
	root := tc.env
	if root.borrowInfo == nil {
		t.Fatal("the checker's root scope has no borrow record")
	}
	scope := root
	for depth := 0; depth < 64; depth++ {
		scope = NewEnclosedTypeEnvironment(scope)
		if scope.borrowInfo != root.borrowInfo || scope.borrowMetadata() != root.borrowInfo {
			t.Fatalf("a scope %d below the root does not hold the root's borrow record", depth+1)
		}
	}
	if bare := NewEnclosedTypeEnvironment(NewTypeEnvironment()); bare.borrowMetadata() != nil {
		t.Error("a scope under a root without a borrow record has one")
	}
}
