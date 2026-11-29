package compiler

import (
	"fmt"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

func TestQuantifierBinderListScopes(t *testing.T) {
	for _, quantifier := range []string{"exists", "forall"} {
		t.Run(quantifier, func(t *testing.T) {
			source := fmt.Sprintf("f: (): Bool = %s (x: u8, x: Bool) { x }", quantifier)
			_, err := New().WithSource("quantifier_duplicate.oak", source).Check().Get()
			expectCode(t, quantifier, err, typechecker.CodeRedeclared)
		})
	}
	const source = `
Color: type = Red | Blue
check: (): Bool = exists (Color: Bool, c: Color) { c == .Blue }
main: (): i32 = check() ? 42 | 0
`
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("quantifier domains returned %d", got)
	}
}

func TestQuantifierRefinementFacts(t *testing.T) {
	cases := []struct {
		name, body string
		guarded    int
	}{
		{"same name", "x < 8 ? exists (x: u8) { Small(x) == u8(0) } | false", 1},
		{"remembered condition", "{ ok := x < 8; exists (ok: Bool) { ok ? Small(x) == u8(2) | true } }", 1},
		{"binder assignment preserves outer", "x < 8 ? { _ = exists (x: u8) { x = u8(3); x == u8(3) }; Small(x) == u8(2) } | false", 0},
		{"outer write after guard", "x < 8 ? forall (b: Bool) { current := Small(x); x = replacement; u8(current) < u8(8) } | false", 1},
		{"outer write through nested quantifier", "x < 8 ? forall (b: Bool) { current := Small(x); _ = exists (q: Bool) { x = replacement; true }; u8(current) < u8(8) } | false", 1},
		{"outer write through aggregate", "x < 8 ? forall (b: Bool) { current := Small(x); item := Item { n: (true ? { x = replacement; x } | x) }; u8(current) < u8(8) && item.n == x } | false", 1},
		{"read-only body preserves outer", "x < 8 ? forall (b: Bool) { Small(x) == u8(2) } | false", 0},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			source := fmt.Sprintf("Small: type = u8 where value < u8(8)\nItem: type = struct { n: u8 }\nf: (x: u8, replacement: u8): Bool = %s\nmain: (): i32 = f(u8(2),u8(3)) ? 42 | 0", tc.body)
			model, err := New().WithSource("quantifier_scopes.oak", source).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			guarded, proven := model.TypeChecker.RefinementConstructions()
			if guarded != tc.guarded || guarded+proven != 1 {
				t.Fatalf("got %d guarded/%d proven, want %d guarded", guarded, proven, tc.guarded)
			}
			if got := interpretChecked(t, source); got != 42 {
				t.Fatalf("body returned %d", got)
			}
		})
	}
}

func BenchmarkQuantifierFrontend(b *testing.B) {
	for _, tc := range []struct{ name, body string }{
		{"read_only", "x < 8 ? forall (b: Bool) { Small(x) == u8(2) } | false"},
		{"binder_shadow", "x < 8 ? forall (x: u8) { Small(x) == u8(2) } | false"},
		{"outer_write", "x < 8 ? forall (b: Bool) { current := Small(x); x = v; u8(current) == u8(2) } | false"},
	} {
		source := fmt.Sprintf("Small: type = u8 where value < u8(8)\nf: (x: u8, v: u8): Bool = %s", tc.body)
		b.Run(tc.name, func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, err := New().WithSource("quantifier.oak", source).Check().Get(); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}
