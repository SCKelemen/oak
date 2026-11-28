package prove

import "testing"

const sampleProjection = `namespace Oak.Theorems

def a (x : UInt32) (fuel : Nat) : Option (Bool) := do
  pure (x == x)
set_option linter.unusedSimpArgs false in
theorem a_holds (x : UInt32) (fuel : Nat) : a x fuel = some true := by
  unfold a
  first | rfl | decide

def b (x : UInt32) (fuel : Nat) : Option (Bool) := do
  pure (x + (1 : UInt32) > x)
set_option linter.unusedSimpArgs false in
theorem b_holds (x : UInt32) (fuel : Nat) : b x fuel = some true := by
  unfold b
  first | rfl | decide

end Oak.Theorems
`

func TestLeanStatementLocations(t *testing.T) {
	got := projectionStatements(sampleProjection)
	want := []leanStatement{{name: "a_holds", qualified: "Oak.Theorems.a_holds", start: 6, end: 9}, {name: "b_holds", qualified: "Oak.Theorems.b_holds", start: 13, end: 16}}
	if len(got) != len(want) {
		t.Fatalf("statements: %v", got)
	}
	for i := range got {
		if got[i] != want[i] {
			t.Errorf("statement %d = %+v, want %+v", i, got[i], want[i])
		}
	}
}
