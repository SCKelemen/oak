import Oak.SATLoadRows
import Oak.SATLoadInitialization
import Oak.SATWatchTotality

/-! Handoff from the framed input path to the native watched-literal propagator.
The loading projection ends at the preprocessing guard in `sat_init`. -/
namespace Oak.SATPropagation.WatchReachability
open Oak WatchLoad WatchVisit.Semantics

/-- Every accepted formula load begins with an admitted allocation and establishes
the whole watch forest, coherent trail, packed rows and initialized cursors.
The incoming arena may contain arbitrary words. -/
theorem loaded {vars clauses store record : UInt32} {allocationFuel : Nat}
    {l initial words budget quiet fuel out}
    (admitted : CNFEmission.sat_allocation_fits vars clauses store record allocationFuel = some true)
    (made : sat_layout vars clauses store record allocationFuel = some l) (room : l.total.toNat ≤ initial.size)
    (run : sat_load_formula_pass l initial words budget quiet fuel = some (true,out)) : LoaderState l out := by
  obtain ⟨_,m,c,_,seed,rows⟩ := LoadInitialization.accepted_state admitted made room run
  have done := FormulaLoad.accepted rows (by simp)
    (fun a _ _ => LoaderState l a) seed (fun _ _ _ _ _ state _ _ _ row =>
      FormulaLoad.consume_preserves state row)
  exact done.2.2

/-- Propagation starting with the actual output of an accepted load preserves
the completions of the loaded database. A reported clause is live and is false
under every assignment extending the returned trail. -/
theorem propagate_after_loading {vars clauses store record : UInt32} {allocationFuel : Nat}
    {l initial words budget quiet loadFuel m fuel conflict out}
    (admitted : CNFEmission.sat_allocation_fits vars clauses store record allocationFuel = some true)
    (made : sat_layout vars clauses store record allocationFuel = some l) (room : l.total.toNat ≤ initial.size)
    (load : sat_load_formula_pass l initial words budget quiet loadFuel = some (true,m))
    (run : sat_propagate l m fuel = some (conflict,out)) :
    World l out ∧ Queue.Extends l m out ∧
      (∀ a, ActiveDB.Completes l out a ↔ ActiveDB.Completes l m a) ∧
      (conflict ≠ SAT_NONE → conflict.toNat < ActiveDB.count l out ∧
        ∀ a, Extends l out a → ¬ RupCheck.SatisfiesClause a (clauseAt l out conflict)) :=
  WatchTraversal.propagate (loaded admitted made room load).world run

private theorem loaded_head {l m} (state : LoaderState l m) : (Queue.initial l m).head=0 := by
  have head := address state.layout .state (i:=ST_QHEAD) (by change (4:Nat)<40; decide)
  change (l.state_at+ST_QHEAD).toNat = _ at head
  change m.getD (l.state_at+ST_QHEAD).toNat 0=0
  rw [head]; exact state.qhead

/-- The loader starts the queue at zero. On a returning conflict-free call all
queued entries, including those enqueued during propagation, have been processed. -/
theorem drains_after_loading {vars clauses store record : UInt32} {allocationFuel : Nat}
    {l initial words budget quiet loadFuel m fuel out}
    (admitted : CNFEmission.sat_allocation_fits vars clauses store record allocationFuel = some true)
    (made : sat_layout vars clauses store record allocationFuel = some l) (room : l.total.toNat ≤ initial.size)
    (load : sat_load_formula_pass l initial words budget quiet loadFuel = some (true,m))
    (run : sat_propagate l m fuel = some (SAT_NONE,out)) :
    Queue.word l out ST_QHEAD = Queue.word l out ST_TRAIL_LEN := by
  have state := loaded admitted made room load
  exact WatchTraversal.drains state.world (by rw [loaded_head state]; exact UInt32.zero_le) run
    (state.layout.fits .state 37 (by simp [cap])).1

/-- With the arena-derived recursion bound, an accepted load always has a
returning propagation execution. A conflict-free result drains the queue. A
conflict rules out every completion of the assignments in the loaded arena. -/
theorem loaded_outcome {vars clauses store record : UInt32} {allocationFuel : Nat}
    {l initial words budget quiet loadFuel m fuel}
    (admitted : CNFEmission.sat_allocation_fits vars clauses store record allocationFuel = some true)
    (made : sat_layout vars clauses store record allocationFuel = some l) (room : l.total.toNat ≤ initial.size)
    (load : sat_load_formula_pass l initial words budget quiet loadFuel = some (true,m))
    (enough : WatchTotality.fuelBound l 0 ≤ fuel) :
    ∃ conflict out, sat_propagate l m fuel = some (conflict,out) ∧
      World l out ∧ Queue.Extends l m out ∧
      (∀ a, ActiveDB.Completes l out a ↔ ActiveDB.Completes l m a) ∧
      ((conflict = SAT_NONE ∧ Queue.word l out ST_QHEAD = Queue.word l out ST_TRAIL_LEN) ∨
       (conflict ≠ SAT_NONE ∧ conflict.toNat < ActiveDB.count l out ∧
        (∀ a, Extends l out a → ¬ RupCheck.SatisfiesClause a (clauseAt l out conflict)) ∧
        ¬ ∃ a, ActiveDB.Completes l m a)) := by
  have state := loaded admitted made room load
  obtain ⟨c,out,run⟩ := WatchTotality.propagate state.world (loaded_head state ▸ enough)
  obtain ⟨world,trail,same,bad⟩ := WatchTraversal.propagate state.world run
  refine ⟨c,out,run,world,trail,same,?_⟩
  by_cases clear : c=SAT_NONE
  · subst c; exact Or.inl ⟨rfl,drains_after_loading admitted made room load run⟩
  · have rejected := bad clear
    exact Or.inr ⟨clear,rejected.1,rejected.2,WatchTraversal.unsatisfiable_of_conflict state.world run clear⟩

end Oak.SATPropagation.WatchReachability
