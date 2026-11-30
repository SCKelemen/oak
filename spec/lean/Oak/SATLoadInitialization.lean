import Oak.SATLoadSeed
import Oak.SATLoadState

namespace Oak.SATPropagation.LoadInitialization

open Oak Backtrack

/-- The empty active prefix gives the complete initial row, watch, cache,
cursor and trail invariants. Its physical forest is empty because the actual
head words were cleared, even if every next and blocker cell contains junk. -/
theorem Seed.loaderState {l initial m words} (seed : Seed l initial m words)
    (layout : ActiveDB.Layout l m) (storage : PropagationTrail.Storage l m.size)
    (loadLayout : WatchLoad.Layout l m) : WatchLoad.LoaderState l m := by
  have clauses : ActiveDB.count l m = 0 := by
    have zero := seed.zeroState 0 (by decide)
    simpa only [ActiveDB.count,Queue.word,ST_CLAUSES,UInt32.add_zero,Nat.add_zero,UInt32.toNat_zero] using congrArg UInt32.toNat zero
  have noRow (c : UInt32) : ¬ c.toNat < ActiveDB.count l m := by rw [clauses]; omega
  have noNode (n : UInt32) : ¬ WatchCache.Watched l m n := fun hw => noRow _ hw.1
  have db : ActiveDB.RepresentedDB l m :=
    ⟨by rw [clauses]; omega,fun c hc => (noRow c hc).elim,fun c _ hc => (noRow c hc).elim⟩
  have heads : WatchInstallLists.State l m (fun _ => False) (fun _ => []) :=
    WatchInstallLists.State.empty (fun f h => seed.heads f.toNat h)
  have forest := heads.congr (installed' := WatchCache.Watched l m)
    (fun n => ⟨False.elim, noNode n⟩) (lists' := fun _ => []) (fun _ _ => rfl)
  have rows : WatchReachability.Rows l m :=
    ⟨db,fun c hc => (noRow c hc).elim,fun c hc => (noRow c hc).elim⟩
  have installed : WatchReachability.Installed l m :=
    ⟨rows,⟨_,forest⟩,fun n w => (noNode n w).elim,fun c hc => (noRow c hc).elim⟩
  have trail : SATEnqueue.trailCount l m = 0 := seed.zeroState 3 (by decide)
  have used : WatchLoad.used l m = 0 := seed.zeroState 1 (by decide)
  exact ⟨⟨layout,storage,PropagationTrail.Coherent.empty trail,installed,seed.signed⟩,loadLayout,
    fun c hc => (noRow c hc).elim,by rw [used]; exact Nat.zero_le _,
    fun v hv => by change (m.getD (l.assign_at.toNat+v) 0).toNat ≤ 2; rw [seed.assign v hv]; decide,
    fun c hc => (noRow c hc).elim,seed.zeroState 4 (by decide),fun _ d _ hc => (noRow d hc).elim⟩

/-- The public loader constructor and its own allocation-word budget supply
all static premises of the physical row loop reached by an accepted call. -/
theorem accepted_state {vars clauses store record : UInt32} {allocationFuel : Nat} {l initial words budget quiet fuel out}
    (admitted : CNFEmission.sat_allocation_fits vars clauses store record allocationFuel = some true)
    (made : sat_layout vars clauses store record allocationFuel = some l) (room : l.total.toNat ≤ initial.size)
    (ran : sat_load_formula_pass l initial words budget quiet fuel = some (true,out)) :
    valid l words = true ∧ ∃ m c, Seed l initial m words ∧ WatchLoad.LoaderState l m ∧
      sat_load_formula_pass.loop8 l m words true (words.getD 2 0) LRAT_HEADER_WORDS (length words) 0 fuel =
        some (out,true,length words,c) := by
  obtain ⟨ok,m,c,seed,rows⟩ := accepted (allocated admitted made room) ran
  have fits : l.total.toNat ≤ m.size := seed.size ▸ room
  exact ⟨ok,m,c,seed,seed.loaderState (ActiveDB.allocated _ admitted made fits)
    (PropagationTrail.allocated _ admitted made fits) (WatchLoad.allocated _ admitted made fits),rows⟩

end Oak.SATPropagation.LoadInitialization
