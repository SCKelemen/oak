import Oak.SATSignedLookup
import Oak.SolverAllocation

/-! Physical regions used by signed watch lookups and by the probe scratch
after occurrence analysis finishes. Bounds follow from the checked Oak layout
and its ordinary allocation admission predicate. -/
namespace Oak.SATPropagation.SignedLookup

structure Regions (l : SatLayout) : Prop where
  trailSigned : l.trail_at.toNat + l.vars.toNat ≤ l.literal_state_at.toNat
  blocksSigned : l.watch_block_at.toNat + 2*l.clause_cap.toNat ≤ l.literal_state_at.toNat
  scratchSigned : l.learnt_at.toNat + l.vars.toNat+1 ≤ l.literal_state_at.toNat
  signedHints : l.literal_state_at.toNat + 2*l.vars.toNat ≤ l.hints_at.toNat
  hintsRemap : l.hints_at.toNat + l.hints_cap.toNat ≤ l.remap_at.toNat
  remapState : l.remap_at.toNat + l.clause_cap.toNat ≤ l.state_at.toNat
  signedProbe : l.literal_state_at.toNat + 2*l.vars.toNat ≤ l.occ_count_at.toNat
  probeRoom : l.occ_count_at.toNat + 3*(l.vars.toNat+1) ≤ l.occ_list_at.toNat
  probeBound : l.occ_list_at.toNat ≤ l.state_at.toNat

set_option maxHeartbeats 1800000 in
theorem allocated {v c s r : UInt32} {f : Nat} {l : SatLayout}
    (ok : CNFEmission.sat_allocation_fits v c s r f = some true)
    (made : sat_layout v c s r f = some l) : Regions l := by
  have budget := (SolverAllocation.sat_admitted v c s r f).mp ok
  unfold SolverAllocation.satWords at budget
  simp only [sat_layout, Option.pure_def, Option.some.injEq] at made
  subst l
  constructor <;> simp (disch := omega) only [UInt32.toNat_add,UInt32.toNat_mul,UInt32.toNat_ofNat,
    Nat.reducePow,Nat.mod_eq_of_lt] <;> omega

theorem Regions.signedRemap {l} (h : Regions l) :
    l.literal_state_at.toNat + 2*l.vars.toNat ≤ l.remap_at.toNat := by
  have := h.signedHints; have := h.hintsRemap; omega

theorem Regions.signedState {l} (h : Regions l) :
    l.literal_state_at.toNat + 2*l.vars.toNat ≤ l.state_at.toNat := by
  have := h.signedRemap; have := h.remapState; omega

/-- All three probe slices retain their natural offsets in UInt32 arithmetic.
The upper bound is exclusive, including the last index of the third slice. -/
theorem Regions.probeAddress {l : SatLayout} (r : Regions l) (lane i : UInt32)
    (three : lane.toNat < 3) (inside : i.toNat < l.vars.toNat+1) :
    (l.occ_count_at + lane*(l.vars+1) + i).toNat =
      l.occ_count_at.toNat + lane.toNat*(l.vars.toNat+1) + i.toNat ∧
    l.literal_state_at.toNat + 2*l.vars.toNat ≤ (l.occ_count_at + lane*(l.vars+1) + i).toNat ∧
    (l.occ_count_at + lane*(l.vars+1) + i).toNat < l.occ_list_at.toNat := by
  have room := r.probeRoom
  have low := r.signedProbe
  have top := l.occ_list_at.toNat_lt
  have used : lane.toNat*(l.vars.toNat+1) ≤ 2*(l.vars.toNat+1) :=
    Nat.mul_le_mul_right _ (by omega)
  have eq : (l.occ_count_at + lane*(l.vars+1) + i).toNat =
      l.occ_count_at.toNat + lane.toNat*(l.vars.toNat+1) + i.toNat := by
    simp (disch := omega) only [UInt32.toNat_add,UInt32.toNat_mul,UInt32.toNat_one,
      Nat.reducePow,Nat.mod_eq_of_lt]
  exact ⟨eq,by rw [eq]; omega,by rw [eq]; omega⟩

/-- The first, second and third probes occupy disjoint slices even with
zero declared variables, where each slice still has a sentinel word. -/
theorem Regions.probeDistinct {l : SatLayout} (r : Regions l) (a b i j : UInt32)
    (order : a.toNat < b.toNat) (three : b.toNat < 3)
    (hi : i.toNat < l.vars.toNat+1) (hj : j.toNat < l.vars.toNat+1) :
    (l.occ_count_at + a*(l.vars+1) + i).toNat < (l.occ_count_at + b*(l.vars+1) + j).toNat := by
  rw [(r.probeAddress a i (by omega) hi).1,(r.probeAddress b j three hj).1]
  have bound := Nat.mul_le_mul_right (l.vars.toNat+1) (Nat.succ_le_of_lt order)
  rw [Nat.succ_mul] at bound
  omega

end Oak.SATPropagation.SignedLookup
