package compiler

import (
	"errors"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/unitplaces"
)

// A value of type `()` where a compiled lane would need storage for it
// (library request D78, docs/spec/90-backend.md section 5b).
//
// A binding of type `()` was refused where the program is checked
// (OAK-C0302), and three other places that need the same storage were
// not: a parameter, the value a match inspects, and an argument that only
// statements can make. `oak vet` accepted each and every build stopped in
// the C compiler. The tests here hold the programs of
// internal/unitplaces, the table that counted them, to what each says in
// process: the check `oak vet` makes and the check a build makes say one
// thing, what they accept the C backend emits, each place that needs
// storage is refused with the code at the place it is written, and the
// interpreter goes on running what the compiled lanes refuse.

// unitNeedsStorage are the positions of the table where a name is bound
// to the value, or the value is held: every maker is refused there.
var unitNeedsStorage = map[string]bool{
	"parameter-first": true, "parameter-last": true, "parameter-only": true,
	"parameter-of-a-method": true, "parameter-of-a-literal": true,
	"function-value-parameter": true, "element-of-an-array": true,
	"parameter-of-a-kernel": true, "parameter-of-a-theorem": true,
	"scrutinee": true, "local-typed": true, "local-inferred": true, "global": true,
	"element-of-a-view": true, "element-of-a-span": true,
}

// unitIsEvaluated are the positions where the value is evaluated and not
// stored: a maker that is an expression is built there, and one that only
// statements can make is refused.
var unitIsEvaluated = map[string]bool{
	"payload-only": true, "payload-of-several": true, "payload-of-an-indexed-instance": true,
}

// unitBuilds are the positions that need no storage for any maker but a
// variable, which is a binding.
var unitBuilds = map[string]bool{
	"arm": true, "result": true, "function-value-result": true, "parameter-of-a-test": true,
}

// unitVerdict is what a command says of a program: its phase and the codes
// of its errors, or "accepted". err is what `oak vet` gets (the check
// with the compiled lanes' restrictions) or what a build gets (the C it
// emits).
func unitVerdict(t *testing.T, err error) (verdict string, codes map[string]bool) {
	t.Helper()
	if err == nil {
		return "accepted", nil
	}
	var refusal *DiagnosticError
	if !errors.As(err, &refusal) {
		return "stopped without a diagnostic: " + err.Error(), nil
	}
	codes = map[string]bool{}
	var listed []string
	for _, d := range refusal.Diagnostics {
		if d != nil && !codes[d.Code] {
			codes[d.Code] = true
			listed = append(listed, d.Code)
		}
	}
	return refusal.Phase + ": " + strings.Join(listed, " "), codes
}

// TestAValueOfTypeUnitWhereStorageIsDue holds every row of the table.
func TestAValueOfTypeUnitWhereStorageIsDue(t *testing.T) {
	counts := map[string]int{}
	for _, p := range unitplaces.Programs() {
		_, vetErr := New().WithSource(p.Name+".oak", p.Unit).WithCodegenChecks().Check().Get()
		vet, vetCodes := unitVerdict(t, vetErr)
		// What `oak vet` accepts a build emits, and what it refuses a
		// build refuses with the same codes.
		_, buildErr := New().WithSource(p.Name+".oak", p.Unit).EmitC().Get()
		if build, _ := unitVerdict(t, buildErr); vet != build {
			t.Errorf("%s: oak vet says %q and a build says %q", p.Name, vet, build)
		}
		storage := vetCodes["OAK-C0302"]
		statements := p.Maker == "block" || p.Maker == "match"
		switch {
		case unitNeedsStorage[p.Position], p.Maker == "variable" && (unitIsEvaluated[p.Position] || unitBuilds[p.Position]),
			unitIsEvaluated[p.Position] && statements:
			if !storage {
				t.Errorf("%s: want OAK-C0302, got %s", p.Name, vet)
			}
			counts["OAK-C0302"]++
		case unitIsEvaluated[p.Position], unitBuilds[p.Position]:
			if vet != "accepted" {
				t.Errorf("%s: a position that needs no storage is refused: %s", p.Name, vet)
			}
			counts["accepted"]++
		default:
			// A position another rule refuses: the layout of a record or
			// of an instance, a generic function at `()`, `==`, and what
			// the grammar does not take.
			if vet == "accepted" {
				t.Errorf("%s: accepted, and the table has it refused", p.Name)
			}
			counts["another rule"]++
		}
		// The twin is the same program with a u8: it is accepted wherever
		// a u8 can stand.
		_, twinErr := New().WithSource(p.Name+".twin.oak", p.Twin).WithCodegenChecks().Check().Get()
		if twin, _ := unitVerdict(t, twinErr); twin != "accepted" && p.Position != "parameter-of-an-extern" {
			t.Errorf("%s: the twin with u8 is refused: %s", p.Name, twin)
		}
	}
	t.Logf("verdicts: %v", counts)
}

// TestTheInterpreterHoldsAUnitValueWhereNoLaneStoresIt runs, in the
// interpreter, a program of each place the compiled lanes refuse: the
// restriction is theirs, and the value has a meaning.
func TestTheInterpreterHoldsAUnitValueWhereNoLaneStoresIt(t *testing.T) {
	ran := 0
	for _, p := range unitplaces.Programs() {
		switch p.Name {
		case "parameter-first.call", "parameter-of-a-method.arm", "parameter-of-a-literal.block", "function-value-parameter.call",
			"element-of-an-array.call", "scrutinee.call", "payload-only.block", "payload-only.match", "local-typed.call":
			if got := interpretChecked(t, p.Unit); got != int64(p.Value) {
				t.Errorf("%s: the interpreter gives %d, want %d", p.Name, got, p.Value)
			}
			ran++
		}
	}
	if ran != 9 {
		t.Errorf("%d of the nine programs are in the table", ran)
	}
}
