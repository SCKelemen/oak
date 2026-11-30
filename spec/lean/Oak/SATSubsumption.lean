import Oak.SATPropagationExtracted

/-! The short exit in the Oak subsumption scan, at the first mismatching
word where even one flipped literal cannot complete the source clause. -/
namespace Oak.SATPropagation.Subsumption

theorem shortfall_iff {hits width index needed : UInt32} {fuel : Nat}
    (counted : hits.toNat ≤ index.toNat) (inside : index.toNat < width.toNat) :
    sat_subsumption_shortfall hits width index needed fuel = some true ↔
      hits.toNat + (width.toNat - index.toNat) < needed.toNat := by
  have limit := width.toNat_lt
  have ordered : index ≤ width := UInt32.le_iff_toNat_le.mpr (by omega)
  have bounded : hits.toNat + (width.toNat - index.toNat) < 2^32 := by omega
  simp only [sat_subsumption_shortfall,Option.pure_def,Option.some.injEq,decide_eq_true_eq,
    UInt32.lt_iff_toNat_lt,UInt32.toNat_add,UInt32.toNat_sub_of_le _ _ ordered,Nat.mod_eq_of_lt bounded]

/-- Resuming the scan after the current miss can add at most one hit per
remaining word. Both candidate actions still fail with any such suffix. -/
theorem no_action {hits width index needed : UInt32} {fuel extra : Nat}
    (counted : hits.toNat ≤ index.toNat) (inside : index.toNat < width.toNat)
    (stop : sat_subsumption_shortfall hits width index needed fuel = some true)
    (remaining : extra ≤ width.toNat - (index.toNat + 1)) :
    let final := hits + extra.toUInt32
    final ≠ needed ∧ final + 1 ≠ needed := by
  have limit := width.toNat_lt
  have fail := (shortfall_iff counted inside).mp stop
  have small : extra < 2^32 := by omega
  have total : hits.toNat + extra < 2^32 := by omega
  have plus : hits.toNat + extra + 1 < 2^32 := by omega
  have h : (hits + extra.toUInt32).toNat = hits.toNat + extra := by
    simp [UInt32.toNat_add,Nat.toUInt32,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total]
  dsimp only
  constructor
  · intro eq
    have := congrArg UInt32.toNat eq
    rw [h] at this
    omega
  · intro eq
    have := congrArg UInt32.toNat eq
    rw [UInt32.toNat_add,h,show (1 : UInt32).toNat = 1 by rfl,Nat.mod_eq_of_lt plus] at this
    omega

end Oak.SATPropagation.Subsumption
