import Oak.SATLoadedPropagation
import Oak.SATReductionHandoff

/-! Adjacent clause descriptors are in physical order after accepted loading
and after any returning propagation. The search-time binary deletion handoff
therefore needs no extra hypothesis about the order of the loaded clauses. -/
namespace Oak.SATPropagation.WatchReachability

open Oak WatchLoad

/-- Every mutating propagation visit preserves the active descriptor headers,
including the two positions whose literal words are exchanged by relocation.
The public counter writes preserve the same headers. -/
theorem propagation_headers {l m out conflict fuel} (world : World l m)
    (run : sat_propagate l m fuel = some (conflict,out)) :
    ActiveDB.Headers l m out ∧ out.size=m.size := by
  obtain ⟨final,rfl,_,admitted,checked,_⟩ := WatchTraversal.run_before_publish world run
  have inner := checked.steps.headers world.layout world.installed.db
  have finalHeader := (WatchTraversal.publish admitted).headers
  refine ⟨⟨finalHeader.count_eq.trans inner.count_eq,fun c hc =>
    (finalHeader.starts _ (inner.count_eq ▸ hc)).trans (inner.starts _ hc),fun c hc =>
    (finalHeader.widths _ (inner.count_eq ▸ hc)).trans (inner.widths _ hc)⟩,?_⟩
  simpa only [Queue.publish,Array.size_setIfInBounds] using
    (world.trail.steps world.layout world.storage world.installed.db checked.steps).2

private theorem loadedRoom {vars clauses store record allocationFuel l m}
    (made : sat_layout vars clauses store record allocationFuel=some l) (layout : WatchLoad.Layout l m) :
    l.total.toNat ≤ m.size := by
  have total : l.total=l.state_at+ST_WORDS := by
    simp only [sat_layout,Option.pure_def,Option.some.injEq] at made; subst l; rfl
  have lim := layout.limits .state
  change l.state_at.toNat+40 ≤ m.size ∧ l.state_at.toNat+40 < 2^32 at lim
  rw [total,Backtrack.addAddr _ _ lim.2]; exact lim.1

/-- The mark/record/compact/remap/rebuild sequence on the binary deletion
path is valid immediately after a successful formula load. The input buffer
may contain arbitrary initial words. -/
theorem reduce_after_loading {vars clauses store record allocationFuel l initial words budget quiet loadFuel m fuel}
    (admit : CNFEmission.sat_allocation_fits vars clauses store record allocationFuel = some true)
    (made : sat_layout vars clauses store record allocationFuel = some l) (room : l.total.toNat ≤ initial.size)
    (load : sat_load_formula_pass l initial words budget quiet loadFuel = some (true,m))
    (binary : DeleteTrace.printFlag l m ≠ 1)
    (fuelStore : ActiveDB.count l m+l.store_cap.toNat < fuel) (fuelHeads : WatchRebuild.headCount l < fuel) :
    ∃ marked recorded compacted remapped out, ReductionCalls l m marked recorded compacted remapped out fuel ∧
      out.size=m.size ∧ World l out := by
  have s := loaded admit made room load
  exact allocated_reduction s.world admit made (loadedRoom made s.layout) s.ordered.adjacent binary fuelStore fuelHeads

/-- Loading followed by a returning propagation also supplies the ordered
row spans for binary reduction, even when the watch walk moved literals
inside individual rows or enqueued new trail entries. -/
theorem reduce_after_loaded_propagation {vars clauses store record allocationFuel l initial words budget quiet
    loadFuel m propFuel conflict a fuel}
    (admit : CNFEmission.sat_allocation_fits vars clauses store record allocationFuel = some true)
    (made : sat_layout vars clauses store record allocationFuel = some l) (room : l.total.toNat ≤ initial.size)
    (load : sat_load_formula_pass l initial words budget quiet loadFuel = some (true,m))
    (run : sat_propagate l m propFuel = some (conflict,a)) (binary : DeleteTrace.printFlag l a ≠ 1)
    (fuelStore : ActiveDB.count l a+l.store_cap.toNat < fuel) (fuelHeads : WatchRebuild.headCount l < fuel) :
    ∃ marked recorded compacted remapped out, ReductionCalls l a marked recorded compacted remapped out fuel ∧
      out.size=a.size ∧ World l out := by
  have s := loaded admit made room load
  obtain ⟨headers,size⟩ := propagation_headers s.world run
  exact allocated_reduction (WatchTraversal.propagate s.world run).1 admit made (size ▸ loadedRoom made s.layout)
    (s.ordered.headers headers).adjacent binary fuelStore fuelHeads

end Oak.SATPropagation.WatchReachability
