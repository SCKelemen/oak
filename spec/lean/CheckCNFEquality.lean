import Oak.CNFEquality
open Oak.CNFEmission Oak.CNFEqualityExtracted Oak.CNFEquality

private def a : Bits := ⟨#[0, 4, 0xffffffff, 7]⟩
private def b : Bits := ⟨#[1, 4, 0xffffffff, 7]⟩
private def m : Array UInt32 := #[1, 0, 88, 1, 0]

example : cnf_equality_width a b 4 5 = some 1 := by decide +kernel
example : cnf_equality_width a a 4 5 = some 0 := by decide +kernel
example : cnf_equality_width a b 0 1 = some 0 := by decide +kernel
example : cnf_equality_width a a 4 4 = none := by decide +kernel
example : bit_equality default m 0 a b 4 5 = some (0,m) := by decide +kernel
example : bit_equality default m 1 a b 4 5 = some (1,m) := by decide +kernel
example : full_bit_equality default m 1 a b 4 8 = some (1,m) := by decide +kernel
private def spent := m.setIfInBounds 1 1
example : bit_equality default spent 1 a b 4 5 = some (1,spent) := by decide +kernel

#print axioms Oak.CNFEquality.cursor
#print axioms Oak.CNFEquality.lane_address
#print axioms Oak.CNFEquality.same_lane
#print axioms Oak.CNFEquality.skip
#print axioms Oak.CNFEquality.execution
#print axioms Oak.CNFEquality.exhausted
#print axioms Oak.CNFEquality.other_mode
