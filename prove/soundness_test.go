package prove

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// proveWithObligations proves src with the generated obligations, as
// `oak prove` does.
func proveWithObligations(t *testing.T, src string) map[string]Result {
	t.Helper()
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatalf("prove: %v", err)
	}
	byName := map[string]Result{}
	for _, r := range results {
		byName[r.Name] = r
	}
	return byName
}

// TestInvariantRowsComeOnlyFromGeneratedObligations checks that a theorem is
// reported as an invariant only when it is one: the rows of user theorems
// named `p__base` and `p__step` used to be folded into `p`, so a false `p`
// read as decided (docs/spec/125-verification.md, protocol invariants).
func TestInvariantRowsComeOnlyFromGeneratedObligations(t *testing.T) {
	got := proveWithObligations(t, "p: theorem (x: u8) { x == u8(0) }\n\np__base: theorem () { true }\n\np__step: theorem () { true }\n\nmain: (): i32 = 0\n")
	if r := got["p"]; r.Status != Refuted || strings.Contains(r.Detail, "invariant") {
		t.Fatalf("p = %s (%s), want refuted on its own statement", r.Status, r.Detail)
	}
}

// TestObligationNameTakenByAUserTheoremIsAnError checks the other half: a
// user declaration that takes a generated obligation's name stops the run
// instead of standing in for the obligation.
func TestObligationNameTakenByAUserTheoremIsAnError(t *testing.T) {
	src := "Door: protocol = {\n  initial Shut\n  open: Shut -> Open\n  close: Open -> Shut\n}\n\nsane: theorem (s: DoorState) { true }\n\nsane__base: theorem () { true }\n\nmain: (): i32 = 0\n"
	_, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource("theorems.oak", src).Check().Get()
	if err == nil {
		t.Fatal("a user theorem named like a generated obligation must not check")
	}
}

// TestShiftCountTrapsAtTheOperandWidth checks the exhaustive rung against
// the compiled semantics of shifts: a u8 shift by 8 traps when compiled
// (docs/spec/10-syntax.md section 3b), so a theorem that reaches it is not
// decided. The interpreter used to trap only at 64.
func TestShiftCountTrapsAtTheOperandWidth(t *testing.T) {
	got := proveWithObligations(t, "sh: theorem (x: u8, s: u8) { s != u8(8) || (x << s) == u8(0) }\n\nok: theorem (x: u8, s: u8) { s >= u8(8) || (x << s) >> s <= x }\n\nmain: (): i32 = 0\n")
	if r := got["sh"]; r.Status == Decided {
		t.Fatalf("sh = decided (%s); a u8 shift by 8 traps", r.Detail)
	}
	if r := got["ok"]; r.Status != Decided {
		t.Fatalf("ok = %s (%s), want decided: no shift reaches the width", r.Status, r.Detail)
	}
}

// TestProjectionRequiresTotalityCoversViewsAndCallbacks checks that
// projectionRequiresTotality catches all totalized operations from
// prove-engine F3 as well as trapping callbacks passed to higher-order
// helpers (which codegen/lean specializes), while keeping pure callbacks total.
func TestProjectionRequiresTotalityCoversViewsAndCallbacks(t *testing.T) {
	model := check(t, `
div0: (x: u8): u8 = x / u8(0)
add1: (x: u8): u8 = x + u8(1)
apply_cb: (f: (u8) -> u8, x: u8): u8 = f(x)
forward_cb: (g: (u8) -> u8, x: u8): u8 = apply_cb(g, x)

idx_only: theorem (xs: []u8) { xs[u32(0)] == xs[u32(0)] }
idx_div: theorem (xs: []u8, d: u8) { xs[u32(0)] / d <= xs[u32(0)] }
shift_view: theorem (xs: []u8, n: u8) { (xs[u32(0)] >> n) <= xs[u32(0)] }
len_div: theorem (xs: []u8) { u32(1000) / len(xs) <= u32(1000) }
cb_div: theorem (xs: []u8, x: u8) { apply_cb(div0, x) == u8(0) }
cb_fwd_div: theorem (xs: []u8, x: u8) { forward_cb(div0, x) == u8(0) }
cb_pure: theorem (xs: []u8, x: u8) { apply_cb(add1, x) == x + u8(1) }
cb_fwd_pure: theorem (xs: []u8, x: u8) { forward_cb(add1, x) == x + u8(1) }

main: (): i32 = 0
`)
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]string{
		"idx_only":    "array or view indexing",
		"idx_div":     "division or remainder",
		"shift_view":  "a shift count",
		"len_div":     "division or remainder",
		"cb_div":      "division or remainder",
		"cb_fwd_div":  "division or remainder",
		"cb_pure":     "",
		"cb_fwd_pure": "",
	}
	for name, expected := range want {
		got := projectionRequiresTotality(functions[name], functions, model)
		if got != expected {
			t.Errorf("projectionRequiresTotality(%s) = %q, want %q", name, got, expected)
		}
	}
}
