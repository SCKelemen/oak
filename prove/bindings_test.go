package prove

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

func TestProofUsesCheckedConstructorAndCallableBindings(t *testing.T) {
	const src = `
One: type = Shared | Other
Two: type = Shared | Other
same: theorem () { v: Two = .Shared; v == Two.Shared }
never_shared: theorem (x: Two) = x != .Shared
Color: type = Red | Blue
lexical: theorem () = exists (c: Color, Color: Bool) { Color && c == .Blue }
false_claim: theorem () = false
fn (s: Two) false_claim(): Bool = true
fn (s: One) chosen(b: Bool): Bool = false
fn (s: Two) chosen(b: Bool): Bool = (s == .Shared) && b
method_receiver: theorem () = Two.Shared.chosen(true) && !One.Shared.chosen(true)
method_arg: theorem () = Two.Other.chosen(true)
main: (): i32 = 0
`
	model := check(t, src)
	for range 32 {
		rows, err := Theorems(model, 256)
		if err != nil || len(rows) != 6 {
			t.Fatal(rows, err)
		}
		want := []Status{Decided, Refuted, Decided, Refuted, Decided, Refuted}
		for i, row := range rows {
			if row.Status != want[i] {
				t.Fatalf("%s: %s (%s), expected %s", row.Name, row.Status, row.Detail, want[i])
			}
		}
	}
}

func TestProofRejectsDuplicateFreeDeclarations(t *testing.T) {
	src := "duplicate: theorem () = false\nduplicate: theorem () = true\nmain: (): i32 = 0\n"
	model, err := compiler.New().WithSource("duplicate.oak", src).Check().Get()
	// The frontend may diagnose this before a caller obtains a model.
	if err == nil {
		if rows, err := Theorems(model, 1); err == nil || len(rows) != 0 {
			t.Fatalf("ambiguous theorem rows %+v: %v", rows, err)
		}
	}
	_, err = compiler.New().WithSyntaxRewrite(Obligations).WithSource("duplicate.oak", src).Check().Get()
	if err == nil || !strings.Contains(err.Error(), "duplicate") {
		t.Fatal(err)
	}
}
