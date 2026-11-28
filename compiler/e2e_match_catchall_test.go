package compiler

import (
	"errors"
	"strings"
	"testing"
)

// TestE2EMatchCatchAllBinding checks a catch-all arm that names its
// scrutinee (`| other => other + 1`, docs/spec/30-adts-patterns.md) in
// every position the C backend lowers a match: before, the arm read an
// undeclared C identifier and the C compiler rejected the program. Each
// program exits 42.
func TestE2EMatchCatchAllBinding(t *testing.T) {
	cases := map[string]string{
		// Return position: the guarded-return form declares the binding.
		"return": "classify: (n: i32): i32 = n ? 0 => 10 | other => other + 1\n\nmain: (): i32 = classify(41)\n",
		// A declaration's and an assignment's value: hoisted into
		// statement form by the lowering.
		"declaration": "main: (): i32 {\n  n: i32 = 21\n  v: i32 = n ? 0 => 10 | k => k * 2\n  w: i32 = 0\n  w = n ? 1 => 5 | m => m + v - 21\n  w\n}\n",
		// Inside a larger expression: the name reads the scrutinee.
		"nested": "main: (): i32 {\n  n: i32 = 20\n  x: i32 = (n ? 0 => 1 | k => k * 2) + 2\n  x\n}\n",
		"field":  "P: type = struct { v: i32 }\n\nmain: (): i32 {\n  p: P = P { v: 20 }\n  x: i32 = (p.v ? 0 => 1 | k => k * 2) + 2\n  x\n}\n",
		// The inner arm's `k` shadows the outer one, whose value it matches.
		"shadowed": "main: (): i32 {\n  n: i32 = 40\n  x: i32 = (n ? 0 => 1 | k => (k ? 0 => 2 | k => k + 1)) + 1\n  x\n}\n",
		// A call scrutinee is evaluated once, into a temporary.
		"call scrutinee": "twice: (v: i32): i32 = v * 2\n\npick: (n: i32): i32 = twice(n) ? 0 => 1 | k => k + 2\n\nmain: (): i32 = pick(20)\n",
		// A sum-type scrutinee: the binding has the sum type.
		"sum type": "Shape: type = Dot | Line: i32\n\nlength: (s: Shape): i32 = s ? .Dot => 0 | .Line(n) => n\n\nmeasure: (s: Shape): i32 = s ? .Dot => 1 | other => length(other) + 2\n\nmain: (): i32 = measure(.Line(40))\n",
		// Statement position, inside a loop.
		"statement": "main: (): i32 {\n  total: i32 = 0\n  i: i32 = 0\n  while i < 3 {\n    i ? 0 => { total = total + 10 } | k => { total = total + k * 11 }\n    i = i + 1\n  }\n  total - 1\n}\n",
		// A self tail call in the binding arm still lowers to a loop.
		"tail call": "count: (n: i32, acc: i32): i32 = n ? 0 => acc | k => count(k - 1, acc + 1)\n\nmain: (): i32 = count(42, 0)\n",
	}
	for name, src := range cases {
		t.Run(name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, "catchall", src); abnormal || code != 42 {
				t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
			}
		})
	}
}

// TestMatchCatchAllBindingThatCannotInline checks the one form the C
// backend cannot lower exactly: inside a larger expression, a binding whose
// scrutinee reads a global that a call in the arm writes. Reading the
// scrutinee again would see the write, so the build stops with an error
// that names the fix instead of emitting wrong C.
func TestMatchCatchAllBindingThatCannotInline(t *testing.T) {
	src := "COUNTER: i32 = 40\n\nbump: (): i32 {\n  COUNTER = COUNTER + 1\n  COUNTER\n}\n\nmain: (): i32 {\n  x: i32 = (COUNTER ? 0 => 1 | k => bump() + k) * 2\n  x\n}\n"
	_, err := New().WithSource("global.oak", src).EmitC().Get()
	if err == nil || !strings.Contains(err.Error(), "bind the match to a local on its own line first") {
		t.Fatalf("EmitC = %v, want the catch-all refusal", err)
	}
	var diagnostics *DiagnosticError
	if errors.As(err, &diagnostics) {
		t.Fatalf("the refusal is the backend's, not a checker diagnostic: %v", err)
	}
}
