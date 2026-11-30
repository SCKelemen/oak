import Oak.SATWatchTraversal

/-! Totality of the extracted Oak propagation loops on a represented arena.
The fuel counts nested evaluation depth. Separate queue visits start fresh
watch walks, and successive watches start fresh replacement scans. -/
namespace Oak.SATPropagation.WatchTotality

open Oak WatchReachability WatchSearch.Relocation WatchTraversal WatchInstallLists

/-- Each bucket is a duplicate-free subset of the finite physical node range,
regardless of the order in which the current watches were installed or moved. -/
theorem bucket_length {l m nodes lists f} (db : ActiveDB.RepresentedDB l m)
    (forest : State l m nodes lists) (valid : (Pointer.head f).valid l) :
    (lists f).length ≤ 2*l.clause_cap.toNat := by
  have distinct : ((lists f).map UInt32.toNat).Nodup :=
    (forest.nodup f valid).map UInt32.toNat (fun _ _ ne eq => ne (UInt32.toNat_inj.mp eq))
  have subset : (lists f).map UInt32.toNat ⊆ List.range (2*l.clause_cap.toNat) := by
    intro i hi
    obtain ⟨q,member,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (WatchCache.boundedNode db
      (forest.active q ((forest.membership f valid q).mp member).1))
  simpa only [List.length_map,List.length_range] using distinct.length_le_of_subset subset

theorem watch_list {l s circ fuel} (world : World l s.mem)
    (running : s.conflict=SAT_NONE) (pending : s.head<Queue.length l s)
    (enough : 2*l.clause_cap.toNat+l.store_cap.toNat<fuel) :
    ∃ result, Queue.watchList l circ s fuel=some result := by
  let f := Queue.literal l s ^^^ 1
  obtain ⟨lists,forest⟩ := world.installed.forest
  have valid : (Pointer.head f).valid l := (world.trail.dequeued world.storage pending).2.2
  have rep := forest.physical f valid
  have cur : Cursor l s circ f [] (lists f) := ⟨running,pending,rfl,rep,by simp⟩
  have bound := bucket_length world.installed.db forest valid
  have high := (heads_fit world.layout).2
  have hf : f.toNat < 2*(l.vars.toNat+1) := valid
  have addr : (l.watch_head_at+f).toNat = l.watch_head_at.toNat+f.toNat := Backtrack.addAddr _ _ (by omega)
  have first : s.mem.getD (l.watch_head_at+f).toNat 0 = (lists f).headD SAT_NONE := by rw [addr]; exact rep.1
  obtain ⟨result,ran⟩ := list_total (count:=s.visits) (hits:=s.hits) world cur (by omega : (lists f).length+l.store_cap.toNat<fuel)
  refine ⟨result,?_⟩
  change sat_propagate.loop2 l s.mem s.conflict _ _ circ f SAT_NONE (s.mem.getD (l.watch_head_at+f).toNat 0) fuel = _
  simpa only [running,first,List.getLastD_nil] using ran

/-- An admitted trail contains at most vars distinct variables. Subtracting
the current queue head still allows every as-yet-unassigned variable to be
enqueued by a later unit visit. All arithmetic in this bound is unbounded. -/
def fuelBound (l : SatLayout) (head : UInt32) : Nat :=
  (l.vars.toNat-head.toNat) + 2*l.clause_cap.toNat + l.store_cap.toNat + 1

private theorem queue_total {l s circ fuel} (world : World l s.mem) (enough : fuelBound l s.head ≤ fuel) :
    ∃ entries final, Queue.Trace l circ fuel s entries final := by
  induction fuel generalizing s with
  | zero => simp [fuelBound] at enough
  | succ fuel ih =>
    by_cases active : s.conflict=SAT_NONE ∧ s.head<Queue.length l s
    · have countAddr : (l.state_at+ST_TRAIL_LEN).toNat = SATEnqueue.countSlot l := by
        have noWrap := world.storage.stateNoWrap
        change l.state_at.toNat+37 < 2^32 at noWrap
        exact Backtrack.addAddr _ _ (by change l.state_at.toNat+3<2^32; omega)
      have inside : s.head.toNat < (SATEnqueue.trailCount l s.mem).toNat := by
        simpa only [Queue.length,Queue.word,countAddr] using UInt32.lt_iff_toNat_lt.mp active.2
      have fits := world.trail.fits
      have inc := Backtrack.addAddr s.head 1 (by have top := l.vars.toNat_lt; change s.head.toNat+1<2^32; omega)
      simp only [UInt32.toNat_one] at inc
      unfold fuelBound at enough
      obtain ⟨⟨m,conf,v,h,p,n⟩,ran⟩ := watch_list (circ:=circ) world active.1 active.2
        (show 2*l.clause_cap.toNat+l.store_cap.toNat<fuel by omega)
      have after := (watchList world active.1 active.2 ran).1
      let next : Queue.State := ⟨m,conf,s.head+1,v,h⟩
      have left : fuelBound l next.head ≤ fuel := by change (_ - (s.head+1).toNat)+_+_+1≤fuel; rw [inc]; omega
      obtain ⟨es,final,rest⟩ := ih (s:=next) after left
      exact ⟨_,final,.visit active.1 active.2 ran rest⟩
    · by_cases run : s.conflict=SAT_NONE
      · exact ⟨[],s,.stop (.inr (UInt32.not_lt.mp (fun h => active ⟨run,h⟩)))⟩
      · exact ⟨[],s,.stop (.inl run)⟩

/-- At or above this arena-derived bound the real fuelled propagator returns.
The result can be passed directly to the propagation, conflict, or queue-drain
theorems. An already exhausted queue needs no validity assumption on its head. -/
theorem propagate {l m fuel} (world : World l m) (enough : fuelBound l (Queue.initial l m).head ≤ fuel) :
    ∃ conflict out, sat_propagate l m fuel=some (conflict,out) := by
  obtain ⟨es,final,trace⟩ := queue_total (circ:=Queue.word l m ST_WIDE_INPUT != 0) (s:=Queue.initial l m) world enough
  exact ⟨_,_,(Queue.propagation_iff _ _ _ _ _).2 ⟨es,final,trace,rfl,rfl⟩⟩

end Oak.SATPropagation.WatchTotality
