package prove

import (
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
)

// holdGoRefutation opens a refutation only where the interpreter evaluates
// the claim to true at the decision's input; any other evaluation, a
// decision with no input, or a row that is not a refutation stands.
func TestHoldGoRefutationOpensWhereTheClaimHolds(t *testing.T) {
	refuted := Result{Name: "t", Status: Refuted, Detail: "counterexample x=6"}
	decision := asm.Decision{Kind: asm.DecisionRefuted, Message: "counterexample x=6", Witness: map[string]uint64{"x": 6}}
	holds := func(map[string]uint64) (Result, bool) { return Result{Status: Decided}, true }
	fails := func(map[string]uint64) (Result, bool) { return Result{Status: Refuted}, true }
	unknown := func(map[string]uint64) (Result, bool) { return Result{}, false }
	nanOpen := func(map[string]uint64) (Result, bool) { return Result{Status: Open}, true }

	got := holdGoRefutation(refuted, decision, holds)
	if got.Status != Open || got.Detail != "the Go interpreter disagrees with the Go decider: the Go lowering gives counterexample x=6, and the interpreter finds the claim true there" {
		t.Fatalf("held where the claim holds: %+v", got)
	}
	for name, eval := range map[string]func(map[string]uint64) (Result, bool){"false there": fails, "not evaluated": unknown, "open there": nanOpen, "no evaluator": nil} {
		if got := holdGoRefutation(refuted, decision, eval); !reflect.DeepEqual(got, refuted) {
			t.Errorf("%s: %+v", name, got)
		}
	}
	if got := holdGoRefutation(refuted, asm.Decision{Kind: asm.DecisionRefuted, Message: "counterexample x=6"}, holds); !reflect.DeepEqual(got, refuted) {
		t.Errorf("a decision with no input: %+v", got)
	}
	decided := Result{Name: "t", Status: Decided, Detail: "at the bit level"}
	if got := holdGoRefutation(decided, decision, holds); !reflect.DeepEqual(got, decided) {
		t.Errorf("a decided row: %+v", got)
	}
	closed := asm.Decision{Kind: asm.DecisionRefuted, Message: "counterexample ", Witness: map[string]uint64{}}
	if got := holdGoRefutation(Result{Name: "t", Status: Refuted, Detail: "counterexample "}, closed, holds); !strings.Contains(got.Detail, "gives counterexample (no parameters), and") {
		t.Errorf("a closed theorem's reading: %q", got.Detail)
	}
}

// The deciders' refutations name their input (asm.Decision.Witness) for the
// interpreter: the bit-level decider's every parameter, the u128 decider's
// every parameter of at most 64 bits, a closed theorem's none.
func TestGoRefutationsCarryTheirInput(t *testing.T) {
	const source = `wide: theorem (x: u32, y: u32) { x + y != u32(9) || x < u32(5) }
mixed: theorem (x: u64, y: u128) { u128(x) + y != u128(7) || y > u128(7) }
closed: theorem () { u128(3) + u128(4) == u128(8) }

main: (): i32 = 0
`
	model, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource("carry.oak", source).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	checks := NewCrossCheck(model)
	inputs := func(name string) (asm.Decision, asm.Decision) {
		t.Helper()
		stated, callees, guards, decls, reason, err := checks.inputs(name)
		if err != nil || reason != "" {
			t.Fatalf("%s: %v %q", name, err, reason)
		}
		bits := asm.DecideWithOrder(stated, callees, guards, decls, "interleaved")
		u128, _ := decideU128Theorem(stated, callees, guards, decls)
		return bits, u128
	}
	bits, _ := inputs("wide")
	if bits.Kind != asm.DecisionRefuted || len(bits.Witness) != 2 || uint32(bits.Witness["x"]+bits.Witness["y"]) != 9 || bits.Witness["x"] < 5 {
		t.Errorf("wide: %+v", bits)
	}
	_, u128 := inputs("mixed")
	if u128.Kind != asm.DecisionRefuted {
		t.Fatalf("mixed: %+v", u128)
	}
	if _, wide := u128.Witness["y"]; wide || len(u128.Witness) != 1 {
		t.Errorf("mixed: the input names %v, want x alone", u128.Witness)
	}
	_, u128 = inputs("closed")
	if u128.Kind != asm.DecisionRefuted || u128.Witness == nil || len(u128.Witness) != 0 {
		t.Errorf("closed: %+v", u128)
	}
}

// Beside a refinement declared as u128 over u8, a callee's parameter
// annotated u128 is the builtin (docs/spec/20-types.md section 11.0c), and
// take(300) holds. Where the Go lowering restated the callee by the
// annotation's spelling, the u128 decider refuted the closed theorem with
// no input, and the default mode printed it: it is returned at the
// bit-level rung, not pending, so neither the Oak side nor --cross go saw
// it. Held to the interpreter, the refutation of a true claim does not
// stand, in the deferred ladder or the default mode's fallback to the Go
// decider (HeldDecision); a refutation at a real counterexample does. (The
// false narrow(300), which that restatement decided by word-level
// normalization, is sam/prove-go-refinement-by-binding's: a decided
// verdict is not held.)
func TestGoRefutationHeldBesideARefinementNamedU128(t *testing.T) {
	const source = `u128: type = u8 where value > 5
pub take: (k: u128): Bool = k == 300
pub narrow: (k: u128): Bool = k == 44
row: (): Bool {
  take(300)
}
kept: theorem () { row() }
direct: theorem () { take(300) }
wrapped: theorem () { narrow(300) }
bad: theorem (x: u32) { x != u32(77) }

main: (): i32 = 0
`
	model, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource("held.oak", source).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	results, err := TheoremsWith(model, 0, true)
	if err != nil {
		t.Fatal(err)
	}
	got := map[string]Result{}
	for _, r := range results {
		got[r.Name] = r
	}
	checks := NewCrossCheck(model)
	for _, name := range []string{"kept", "direct"} {
		if got[name].Status == Refuted {
			t.Errorf("deferred ladder: the true %s is refuted: %s", name, got[name].Detail)
		}
		if r, ok := checks.HeldDecision(name); ok && r.Status == Refuted {
			t.Errorf("HeldDecision: the true %s is refuted: %s", name, r.Detail)
		}
	}
	if r, ok := checks.HeldDecision("bad"); !ok || r.Status != Refuted || !strings.Contains(r.Detail, "x=77") {
		t.Errorf("HeldDecision: bad is %v %+v", ok, r)
	}
}
