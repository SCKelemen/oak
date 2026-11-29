package borrowchecker

import (
	"maps"
	"testing"
)

// A name in a function body is a global owner only where no binding of the
// body is in scope under that spelling (docs/spec/50-borrowing.md section 2;
// docs/spec/83-modules.md section 7, "Scope is per package"). Inside one
// package the no-shadowing rule keeps a parameter and a local from being
// spelled like a global, so these fixtures use binders it does not cover:
// a match arm's, a quantifier's and a function literal's. The compiler's
// tests cover parameters and locals, across packages and in a generic
// function (compiler/e2e_global_binding_effects_test.go).
const globalBindingFixture = `Found: type = Missing | At: u8
store: [4]u8
other: [4]u8
arm: (found: Found): u8 { found ? | .At(store) => store | .Missing => u8(0) }
arm_then_global: (found: Found): u8 {
  x: u8 = found ? | .At(store) => store | .Missing => u8(0)
  store[1] = x
  x
}
other_arm: (found: Found): u8 { found ? | .At(store) => store | .Missing => other[0] }
sibling_arm: (found: Found): u8 { found ? | .At(x) => x | .Missing => store[0] }
arm_stores: (found: Found): u8 {
  found ? | .At(store) => {
    other[0] = store
    store
  } | .Missing => u8(0)
}
whole: (seed: u8): u8 { seed ? | store => store }
quantified: (): Bool = forall (store: u8) { u32(store) < u32(256) }
quantified_then_global: (): Bool {
  small: Bool = forall (store: u8) { u32(store) < u32(256) }
  store[0] = u8(1)
  small
}
literal: (): (u8) -> u8 = fn(store: u8): u8 = store + u8(1)
literal_then_global: (): (u8) -> u8 {
  store[0] = other[0]
  next: (u8) -> u8 = fn(store: u8): u8 = store + u8(1)
  next
}
block: (found: Found): u8 {
  found ? | .At(x) => {
    y: u8 = x
    y
  } | .Missing => u8(0)
}
bump: (x: u8): u8 = x + u8(1)
relay: (visit: (u8) -> u8): u8 = visit(u8(1))
countdown: (n: u8): u8 = n == u8(0) ? u8(0) | countdown(n - u8(1))
measure: (len: u8, values: []u8): u32 = len(values)
root_of: (sqrt: (f64) -> f64, x: f64): f64 = sqrt(x)
`

func TestGlobalSummariesResolveNamesLexically(t *testing.T) {
	bc := checkAtomicFixture(t, globalBindingFixture)
	for name, want := range map[string]map[string]bool{
		"arm":                    {},
		"arm_then_global":        {"store": true},
		"other_arm":              {"other": false},
		"sibling_arm":            {"store": false},
		"arm_stores":             {"other": true},
		"whole":                  {},
		"quantified":             {},
		"quantified_then_global": {"store": true},
		"literal":                {},
		"literal_then_global":    {"store": true, "other": false},
		"block":                  {},
		// A call through a function value may reach every global. A
		// function's call of itself is not one, though the type checker
		// resolves the name in the function's own scope.
		"relay":     {"store": true, "other": true},
		"countdown": {},
		// The spelling of a builtin is the builtin under a binding of that
		// name, except that a binding shadows a floating-point intrinsic
		// (docs/spec/20-types.md section 11.3.5).
		"measure": {},
		"root_of": {"store": true, "other": true},
	} {
		got, summarized := bc.globalAccesses[name]
		if !summarized {
			t.Fatalf("%s has no summary", name)
		}
		if !maps.Equal(got, want) {
			t.Errorf("%s: got %v, want %v (false reads, true writes)", name, got, want)
		}
	}
	if len(bc.Diagnostics()) != 0 {
		t.Fatalf("no loan is live in the fixture, got:\n%s", diagText(bc))
	}
}

// A caller that has lent the global is held to the callee's summary: the
// binder forms above are accepted, and a use of the global after the
// binder's scope has ended is still a conflict.
func TestGlobalNamedLikeCalleeBinder(t *testing.T) {
	for _, fixture := range []struct {
		name string
		call string
		want string
	}{
		{"arm binder", "arm(.At(u8(1)))", ""},
		{"catch-all binder", "whole(u8(1))", ""},
		{"quantifier binder", "quantified()", ""},
		{"function literal parameter", "literal()", ""},
		{"recursion", "countdown(u8(2))", ""},
		{"global after the arm", "arm_then_global(.At(u8(1)))", string(CodeOwnerUsedDuringSpan)},
		{"global in a sibling arm", "sibling_arm(.Missing)", string(CodeOwnerUsedDuringSpan)},
		{"global after the quantifier", "quantified_then_global()", string(CodeOwnerUsedDuringSpan)},
		{"global beside the literal", "literal_then_global()", string(CodeOwnerUsedDuringSpan)},
		{"call through a function value", "relay(bump)", string(CodeOwnerUsedDuringSpan)},
	} {
		t.Run(fixture.name, func(t *testing.T) {
			source := globalBindingFixture + "f: (): u8 {\ns: [*]u8 = span(&store)\n_ = " + fixture.call + "\ns[0]\n}"
			bc := checkAtomicFixture(t, source)
			if fixture.want == "" {
				if len(bc.Diagnostics()) != 0 {
					t.Fatalf("want the program accepted, got:\n%s", diagText(bc))
				}
				return
			}
			if got := countDiagnosticsWithCode(bc, fixture.want); got != 1 || len(bc.Diagnostics()) != 1 {
				t.Fatalf("want one %s, got:\n%s", fixture.want, diagText(bc))
			}
		})
	}
}
