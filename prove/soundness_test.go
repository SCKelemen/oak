package prove

import (
	"errors"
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

// rejectedByTheFrontEnd holds a file that declares names spelled like
// generated obligations to the front end's rejection: such a name contains
// `__`, which no source may write, in a file that compiles alone as in a
// package (docs/spec/83-modules.md section 7). Every name is refused where
// the file declares it and nothing else is reported, so the prover is
// handed no model of the file.
func rejectedByTheFrontEnd(t *testing.T, comp compiler.Compilation, names ...string) {
	t.Helper()
	_, err := comp.Check().Get()
	var rejected *compiler.DiagnosticError
	if !errors.As(err, &rejected) {
		t.Fatalf("check: %v, want the front end to reject the file", err)
	}
	for _, d := range rejected.Diagnostics {
		if d.Code != compiler.CodeReservedIdentifier {
			t.Errorf("rejected with %s (%s), want only %s", d.Code, d.Message, compiler.CodeReservedIdentifier)
		}
	}
	for _, name := range names {
		named := false
		for _, d := range rejected.Diagnostics {
			named = named || strings.Contains(d.Message, `"`+name+`"`)
		}
		if !named {
			t.Errorf("no diagnostic names %s: %v", name, err)
		}
	}
}

// TestInvariantRowsComeOnlyFromGeneratedObligations checks that a theorem is
// reported as an invariant only when it is one: the rows of user theorems
// named `p__base` and `p__step` used to be folded into `p`, so a false `p`
// read as decided (docs/spec/125-verification.md, protocol invariants).
//
// A file cannot declare those names any more: the front end refuses them
// and the test holds that. What it no longer reaches is the prover's own
// requirement, which is unchanged: a row is folded into an invariant only
// for a declaration the generator made (ast.ProtocolProofOrigin), whatever
// it is named. That is to be held from below the loader.
func TestInvariantRowsComeOnlyFromGeneratedObligations(t *testing.T) {
	const src = "p: theorem (x: u8) { x == u8(0) }\n\np__base: theorem () { true }\n\np__step: theorem () { true }\n\nmain: (): i32 = 0\n"
	rejectedByTheFrontEnd(t, compiler.New().WithSyntaxRewrite(Obligations).WithSource("theorems.oak", src), "p__base", "p__step")
}

// TestObligationNameTakenByAUserTheoremIsAnError checks the other half: a
// user declaration that takes a generated obligation's name stops the run
// instead of standing in for the obligation.
//
// The run stops at the front end now, which refuses the name before the
// obligations are generated. What the test no longer reaches is the
// generator's own error for a name that is taken (appendGeneratedTheorems),
// which is unchanged and is to be held from below the loader.
func TestObligationNameTakenByAUserTheoremIsAnError(t *testing.T) {
	const src = "Door: protocol = {\n  initial Shut\n  open: Shut -> Open\n  close: Open -> Shut\n}\n\nsane: invariant (s: DoorState) { true }\n\nsane__base: theorem () { true }\n\nmain: (): i32 = 0\n"
	rejectedByTheFrontEnd(t, compiler.New().WithSyntaxRewrite(Obligations).WithSource("theorems.oak", src), "sane__base")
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
