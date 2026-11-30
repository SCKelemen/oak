import Oak.SATLoadState

/-! The insertion contract is independent of values assigned to variables
outside the allocated formula. -/
namespace Oak.SATPropagation.WatchLoad

open Oak WatchVisit.Semantics WatchReachability

/-- An active row and the partial assignment inspect only allocated variable
indices. Total Boolean valuations that agree there have identical completion
semantics, including when variables outside the allocation differ. -/
theorem completes_on_variables {l m} (bounded : BoundedWords l m) {a b : RupCheck.Assignment}
    (agree : ∀ v, v < l.vars.toNat → a v = b v) :
    ActiveDB.Completes l m a ↔ ActiveDB.Completes l m b := by
  have ext : Extends l m a ↔ Extends l m b := forall_congr' (fun v => forall_congr' (fun hv => by rw [agree v hv]))
  have clauses (c : UInt32) (hc : c.toNat < ActiveDB.count l m) :
      RupCheck.SatisfiesClause a (clauseAt l m c) ↔ RupCheck.SatisfiesClause b (clauseAt l m c) := by
    have inside (lit) (member : lit ∈ clauseAt l m c) : lit.index < l.vars.toNat := by
      obtain ⟨word,slot,rfl⟩ := List.mem_map.mp member
      obtain ⟨i,idx,rfl⟩ := List.mem_map.mp slot
      have ok := bounded c hc i (List.mem_range.mp idx)
      unfold SATModel.literal
      rw [UInt32.toNat_div]
      exact ok
    exact exists_congr (fun lit => and_congr_right (fun member => by
      unfold RupCheck.Holds; rw [agree _ (inside lit member)]))
  exact and_congr ext (forall_congr' (fun c => forall_congr' (fun hc => clauses c hc)))

/-- For extensional comparison it suffices that the two total valuations
agree on the allocated variables. In particular one may extend a finite
Boolean assignment with arbitrary values beyond the allocation. -/
theorem LoaderState.insert_completes_on_variables {l m n id fuel added out} (s : LoaderState l m)
    (validSize : n.toNat≤l.vars.toNat)
    (validWords : ∀ i, i<n.toNat → SATEnqueue.varIndex (get l m .scratch i)<l.vars.toNat)
    (run : sat_add_learnt l m n id fuel = some (added,out)) (real : added≠SAT_NONE)
    {a b : RupCheck.Assignment} (agree : ∀ v, v<l.vars.toNat → a v=b v) :
    ActiveDB.Completes l out a ↔ ActiveDB.Completes l m b ∧ RupCheck.SatisfiesClause b (scratchClause l m n) := by
  have state := (s.insert validSize validWords run real).1
  exact (completes_on_variables state.world.installed.bounded agree).trans
    ((s.insert_semantics validSize validWords run real).completes b)

end Oak.SATPropagation.WatchLoad
