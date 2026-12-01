package asm

import (
	"strings"
	"testing"
)

// A store a callee makes into a local it declared is allowed under a
// short-circuit guard (calleeLocalPlace): the store reaches past the
// guarded operand only through the call's value. The register-file laws
// of the instruction-set model take this shape (a copy of the state, one
// element written at a register number), and #845 had left them open.
// The guard still conditions everything: a law that holds only under its
// guard is proven, the same law without the guard, or with a wrong value,
// is refuted, an index past the array traps exactly where the guard lets
// it through, and a store into a callee's parameter stays outside.
func TestGuardedStoreIntoACalleeLocal(t *testing.T) {
	const source = `
State: type = struct { x: [4]u8 }

xr: (s: State, n: u32): u8 = n >= u32(3) ? { u8(0) } | { s.x[n] }
xw: (s: State, n: u32, value: u8): State {
  out: State = s
  n < u32(3) ? { out.x[n] = value }
  out
}
wx: (s: State, n: u32, value: u8): State {
  out: State = s
  out.x[n] = value
  out
}
wp: (s: State, n: u32, value: u8): State {
  n < u32(4) ? { s.x[n] = value }
  s
}

read_write_same: theorem (s: State, n: u32, v: u8) { n >= u32(3) || xr(xw(s, n, v), n) == v }
read_write_other: theorem (s: State, n: u32, m: u32, v: u8) { m == n || xr(xw(s, n, v), m) == xr(s, m) }
wrong_value: theorem (s: State, n: u32, v: u8) { n >= u32(3) || xr(xw(s, n, v), n) == v ^ u8(1) }
guard_dropped: theorem (s: State, n: u32, v: u8) { n < u32(3) || xr(xw(s, n, v), n) == v }
in_bounds_under_guard: theorem (s: State, n: u32, v: u8) { n >= u32(4) || wx(s, n, v).x[n] == v }
past_the_guard: theorem (s: State, n: u32, v: u8) { n >= u32(5) || wx(s, n, v).x[u32(0)] == wx(s, n, v).x[u32(0)] }
into_a_parameter: theorem (s: State, n: u32, v: u8) { n >= u32(4) || wp(s, n, v).x[n] == v }
`
	functions, decls := zeroBoundFixture(t, source)
	for name, want := range map[string]DecisionKind{
		"read_write_same":       DecisionProven,
		"read_write_other":      DecisionProven,
		"wrong_value":           DecisionRefuted,
		"guard_dropped":         DecisionRefuted,
		"in_bounds_under_guard": DecisionProven,
		"past_the_guard":        DecisionRefuted,
		"into_a_parameter":      DecisionUndecided,
	} {
		t.Run(name, func(t *testing.T) {
			got := DecideTheoremWith(functions[name], functions, nil, decls)
			if got.Kind != want {
				t.Fatalf("%v (%s), want %v", got.Kind, got.Message, want)
			}
			if name == "past_the_guard" && !strings.Contains(got.Message, "n=4") {
				t.Fatalf("the index trap is reached at n=4, where the guard lets the call through: %s", got.Message)
			}
			if name == "into_a_parameter" && !strings.Contains(got.Message, "short-circuit guard") {
				t.Fatalf("a store into a callee's parameter stays refused under the guard: %s", got.Message)
			}
		})
	}
}
