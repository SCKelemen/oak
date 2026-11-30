import Oak.SATBacktrack
import Oak.SolverAllocation

/-! Recover the physical premises of backtracking from the actual Oak allocator.
The two extraction roots share the source layout constructor. Its total-word
projection agrees by reduction across their Lean namespaces. -/

namespace Oak.SATPropagation.Backtrack

/-- The independent allocation proof and the propagation extraction compute
the same total from the production layout constructor, for every input. -/
theorem same_total (vars clauses store record : UInt32) (fuel : Nat) :
    (sat_layout vars clauses store record fuel).map SatLayout.total =
      (Oak.CNFEmission.sat_layout vars clauses store record fuel).map Oak.CNFEmission.SatLayout.total := rfl

/-- Region separation and the exact end of the state block in a budgeted allocation. -/
theorem regions {vars clauses store record : UInt32} {fuel : Nat} {l : SatLayout}
    (budget : Oak.SolverAllocation.satWords vars clauses store record ≤ 1073741823)
    (made : sat_layout vars clauses store record fuel = some l) :
    Layout l ∧ l.state_at.toNat + 40 = l.total.toNat := by
  simp only [sat_layout, Option.pure_def, Option.some.injEq] at made
  subst l
  unfold Oak.SolverAllocation.satWords at budget
  constructor
  · constructor
    · constructor
      all_goals simp (disch := omega) only [heapCountAt, UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat, Nat.reducePow, Nat.mod_eq_of_lt]
      all_goals omega
    all_goals simp (disch := omega) only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat, Nat.reducePow, Nat.mod_eq_of_lt]
    all_goals omega
  · simp (disch := omega) only [ST_WORDS, UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat, Nat.reducePow, Nat.mod_eq_of_lt]

/-- An admitted production layout has every separated, nonwrapping region
required by backtracking. A buffer of at least its reported word count contains
the heap-length state cell. The contents of such a buffer are unrestricted. -/
theorem allocated {vars clauses store record : UInt32} {fuel : Nat} {l : SatLayout} (m : Array UInt32)
    (ok : Oak.CNFEmission.sat_allocation_fits vars clauses store record fuel = some true)
    (made : sat_layout vars clauses store record fuel = some l) (size : l.total.toNat ≤ m.size) :
    Layout l ∧ heapCountAt l < m.size := by
  have budget := (Oak.SolverAllocation.sat_admitted vars clauses store record fuel).mp ok
  obtain ⟨layout, stateEnd⟩ := regions budget made
  exact ⟨layout, by unfold heapCountAt; omega⟩

/-- Equivalently the caller may size its backing arena using the verified
natural allocation footprint. -/
theorem allocated_footprint {vars clauses store record : UInt32} {fuel : Nat} {l : SatLayout} (m : Array UInt32)
    (ok : Oak.CNFEmission.sat_allocation_fits vars clauses store record fuel = some true)
    (made : sat_layout vars clauses store record fuel = some l)
    (size : Oak.SolverAllocation.satWords vars clauses store record ≤ m.size) :
    Layout l ∧ heapCountAt l < m.size := by
  obtain ⟨other, run⟩ : ∃ other, Oak.CNFEmission.sat_layout vars clauses store record fuel = some other := ⟨_,rfl⟩
  have count := same_total vars clauses store record fuel
  rw [made,run] at count
  have same : l.total = other.total := Option.some.inj count
  apply allocated m ok made
  rwa [same, Oak.SolverAllocation.sat_layout_total vars clauses store record fuel other ok run]

end Oak.SATPropagation.Backtrack
