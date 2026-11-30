package prove

import (
	"strings"
	"testing"
)

// Declared operator laws are theorems (docs/spec/10-syntax.md section 14a):
// over a record of Bool fields the ladder decides each exhaustively, and a
// false law is refuted with a counterexample rather than trusted.
func TestOperatorLawsAreDecided(t *testing.T) {
	src := `
Flag: type = struct { on: Bool }
flag_off: (): Flag = Flag { on: false }
operator(+) either: (a: Flag, b: Flag): Flag laws { associative, commutative, identity(flag_off()), idempotent } = Flag { on: a.on || b.on }
operator(*) differ: (a: Flag, b: Flag): Flag laws { commutative, idempotent } = Flag { on: a.on != b.on }
main: (): i32 = 0
`
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatal(err)
	}
	status := map[string]Result{}
	for _, r := range results {
		status[r.Name] = r
	}
	for _, name := range []string{"law_either_associative", "law_either_commutative", "law_either_identity_left", "law_either_identity_right", "law_either_idempotent", "law_differ_commutative"} {
		r, ok := status[name]
		if !ok || r.Status != Decided {
			t.Fatalf("%s: %+v", name, r)
		}
	}
	// differ is not idempotent: a != a is false, so differ(a, a) is off.
	if r := status["law_differ_idempotent"]; r.Status != Refuted || !strings.Contains(r.Detail, "counterexample") {
		t.Fatalf("law_differ_idempotent: %+v", r)
	}
	if fn, ok := IsLawObligation("law_either_identity_left"); !ok || fn != "either" {
		t.Fatalf("IsLawObligation = %q %v", fn, ok)
	}
}

// types-as-proofs F4: `oak prove` must also state and check declared laws on
// plain scalar functions (u8..u64, i8..i64, Bool), deciding valid laws and
// refuting false ones instead of silently emitting zero theorems.
func TestScalarFunctionLawsAreDecidedAndRefuted(t *testing.T) {
	src := `
join: (a: u32, b: u32): u32 laws { associative, commutative, idempotent, identity(u32(0)) } = a | b
minus: (a: u32, b: u32): u32 laws { associative, commutative, identity(u32(0)) } = a - b
plus: (a: f32, b: f32): f32 laws { associative, commutative, identity(0.0) } = a + b
main: (): i32 = 0
`
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatal(err)
	}
	status := map[string]Result{}
	for _, r := range results {
		status[r.Name] = r
		// A float law is the permission to regroup, not a fact: unstated.
		if strings.HasPrefix(r.Name, "law_plus_") {
			t.Errorf("%s: a float law was stated (%s %s)", r.Name, r.Status, r.Detail)
		}
	}
	for _, name := range []string{
		"law_join_associative",
		"law_join_commutative",
		"law_join_idempotent",
		"law_join_identity_left",
		"law_join_identity_right",
		"law_minus_identity_right",
	} {
		if r, ok := status[name]; !ok || r.Status != Decided {
			t.Fatalf("%s: got %+v, want decided", name, r)
		}
	}
	for _, name := range []string{
		"law_minus_associative",
		"law_minus_commutative",
		"law_minus_identity_left",
	} {
		if r, ok := status[name]; !ok || r.Status != Refuted {
			t.Fatalf("%s: got %+v, want refuted", name, r)
		}
	}
}
