package prove

import (
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/object"

	"strings"
	"testing"
)

// Guard exclusivity (docs/spec/112-protocols.md section 1): for every
// step whose lines from one state all carry guards, the prover decides
// whether the guards are pairwise disjoint — then Oak's first-line reading
// and the model checker's every-line reading coincide — and reports one
// advisory row per group, never deciding the exit status by it.
func TestGuardExclusivity(t *testing.T) {
	src := `
Quantum: protocol = {
  data { budget: u32 }
  init { budget: u32(2) }
  initial Running
  tick: Running -> Running when data.budget > u32(1) then { data.budget = data.budget - u32(1) }
  tick: Running -> Yielded when data.budget <= u32(1) then { data.budget = u32(2) }
  resume: Yielded -> Running
}
Lax: protocol = {
  data { level: u8 }
  init { level: u8(0) }
  initial Idle
  pump(amount: u8): Idle -> Busy when data.level < u8(200)
  pump(amount: u8): Idle -> Idle when amount > u8(3)
}
main: (): i32 = 0
`
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatal(err)
	}
	got := map[string]Result{}
	for _, r := range results {
		got[r.Name] = r
		if strings.Contains(r.Name, "__exclusive__") {
			t.Errorf("pair theorem %s not folded into its group", r.Name)
		}
	}
	if r := got["Quantum: guards of tick from Running"]; r.Status != Decided || !r.Advisory || !strings.Contains(r.Detail, "coincide") {
		t.Errorf("Quantum: %+v", r)
	}
	if r := got["Lax: guards of pump from Idle"]; r.Status != Refuted || !r.Advisory || !strings.Contains(r.Detail, "amount = 4") {
		t.Errorf("Lax: %+v", r)
	}
}

// A consumer can supply a checked model directly without the obligation
// rewrite. Matching names in that source do not establish an invariant.
//
// A file cannot declare the matching names any more: without the rewrite
// too, the front end refuses them (rejectedByTheFrontEnd), and the test
// holds that. What it no longer reaches is the prover's own requirement,
// which is unchanged: Theorems reads an obligation's origin
// (ast.ProtocolProofOrigin), which only the generator sets, and never its
// name. That is to be held from below the loader, on a model a consumer
// builds.
func TestProtocolObligationsRequireGeneratorOrigin(t *testing.T) {
	src := `
Gate: protocol = { initial Closed; stay: Closed -> Closed }
false_claim: invariant (s: GateState) = false
false_claim__base: theorem () = true
false_claim__step: theorem () = true
main: (): i32 = 0
`
	rejectedByTheFrontEnd(t, compiler.New().WithSource("user-obligations.oak", src), "false_claim__base", "false_claim__step")
}

func TestEncodeCanonicalKeyOrderIndependenceAndInjectivity(t *testing.T) {
	var namesBuf []string
	enc := func(v object.Object) string {
		return string(encodeCanonicalKey(nil, v, &namesBuf))
	}
	r1 := &object.Record{
		Fields: map[string]object.Object{
			"a": &object.Integer{Value: 1},
			"b": &object.Boolean{Value: true},
		},
		Order: []string{"a", "b"},
	}
	r2 := &object.Record{
		Fields: map[string]object.Object{
			"b": &object.Boolean{Value: true},
			"a": &object.Integer{Value: 1},
		},
		Order: []string{"b", "a"},
	}
	r3 := &object.Record{
		Fields: map[string]object.Object{
			"a": &object.Integer{Value: 1},
			"b": &object.Boolean{Value: false},
		},
		Order: []string{"a", "b"},
	}
	if enc(r1) != enc(r2) {
		t.Fatalf("equal records with different field order produced distinct keys")
	}
	if enc(r1) == enc(r3) {
		t.Fatalf("distinct records collided on canonical key")
	}
	// Distinguish unit variant vs payload variant and distinct lengths.
	vUnit := &object.ADTValue{TypeName: "S", Variant: "A"}
	vPayload := &object.ADTValue{TypeName: "S", Variant: "A", Value: &object.Integer{Value: 0}}
	if enc(vUnit) == enc(vPayload) {
		t.Fatalf("unit variant collided with payload variant")
	}
}
