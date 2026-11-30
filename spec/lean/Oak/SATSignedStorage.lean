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

end Oak.SATPropagation.SignedLookup
