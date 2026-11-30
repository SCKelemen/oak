import Oak.SATActivePropagation
import Oak.SATReduceLocks

/-! The active trail during watch propagation. Each entry names a distinct,
assigned variable and carries either the decision sentinel or a live clause. -/
namespace Oak.SATPropagation.PropagationTrail

open Oak SATEnqueue WatchVisit WatchVisit.Semantics FirstWatchMiss

abbrev variables (l : SatLayout) (m : Array UInt32) := (trail l m).map varIndex
abbrev reason (l : SatLayout) (m : Array UInt32) (w : UInt32) := m.getD (reasonSlot l w) 0

structure Coherent (l : SatLayout) (m : Array UInt32) : Prop where
  distinct : (variables l m).Nodup
  bounded : ∀ w ∈ trail l m, varIndex w < l.vars.toNat
  assigned : ∀ w ∈ trail l m, value l m (varIndex w) = assignedValue w
  live : ∀ w ∈ trail l m, reason l m w ≠ SAT_NONE → (reason l m w).toNat < ActiveDB.count l m

theorem Coherent.empty {l m} (empty : trailCount l m = 0) : Coherent l m := by
  constructor <;> simp [variables, trail, empty]

private theorem absent {l m w} (h : Coherent l m) (free : value l m (varIndex w) = 0) :
    varIndex w ∉ variables l m := by
  intro mem
  obtain ⟨word, hw, same⟩ := List.mem_map.mp mem
  have hit := h.assigned word hw
  rw [same, free] at hit
  unfold assignedValue at hit
  split at hit <;> contradiction

private theorem bounded_variables {l m} (h : Coherent l m) : variables l m ⊆ List.range l.vars.toNat := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  exact List.mem_range.mpr (h.bounded w hw)

theorem Coherent.fits {l m} (h : Coherent l m) : (trailCount l m).toNat ≤ l.vars.toNat := by
  simpa [variables,trail] using h.distinct.length_le_of_subset (bounded_variables h)

/-- A fresh in-range variable and all variables already on the trail fit
in the same finite range. One slot must therefore remain for the append. -/
theorem Coherent.room {l m w} (h : Coherent l m) (valid : varIndex w < l.vars.toNat)
    (free : value l m (varIndex w) = 0) : (trailCount l m).toNat < l.vars.toNat := by
  have unique := List.nodup_cons.mpr ⟨absent h free,h.distinct⟩
  have subset : varIndex w :: variables l m ⊆ List.range l.vars.toNat := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | tail
    · exact List.mem_range.mpr valid
    · exact bounded_variables h tail
  have bound := unique.length_le_of_subset subset
  simpa [variables, trail, Nat.succ_le_iff] using bound

/-- The four enqueue regions, the decision-level cell, and nonwrapping
addresses through the final watch-counter write. -/
structure Storage (l : SatLayout) (size : Nat) : Prop where
  assignLevel : l.assign_at.toNat + l.vars.toNat ≤ l.level_at.toNat
  levelReason : l.level_at.toNat + l.vars.toNat ≤ l.reason_at.toNat
  reasonTrail : l.reason_at.toNat + l.vars.toNat ≤ l.trail_at.toNat
  trailState : l.trail_at.toNat + l.vars.toNat ≤ l.state_at.toNat
  levelFits : decisionSlot l < size
  stateNoWrap : l.state_at.toNat + ST_BLOCK_HITS.toNat < 2^32
  trailSigned : l.trail_at.toNat + l.vars.toNat ≤ l.literal_state_at.toNat
  signedState : l.literal_state_at.toNat + 2*l.vars.toNat ≤ l.state_at.toNat

theorem allocated {vars clauses store record : UInt32} {fuel : Nat} {l : SatLayout} (m : Array UInt32)
    (ok : CNFEmission.sat_allocation_fits vars clauses store record fuel = some true)
    (made : sat_layout vars clauses store record fuel = some l) (size : l.total.toNat ≤ m.size) :
    Storage l m.size := by
  have signed := SignedLookup.allocated ok made
  have budget := (SolverAllocation.sat_admitted vars clauses store record fuel).mp ok
  obtain ⟨back,stateEnd⟩ := Backtrack.regions budget made
  have before := back.trailLimit
  have afterLimit := back.limitStarts
  have starts := back.startsLengths
  have lengths := back.lengthsStore
  have last := back.storeState
  have top := l.total.toNat_lt
  have heap := back.phaseHeap
  have pos := back.heapBeforePos
  have trailPos := back.posBeforeTrail
  have reasonPhase := back.reasonPhase
  have bounds : l.assign_at.toNat+l.vars.toNat ≤ l.level_at.toNat ∧
      l.level_at.toNat+l.vars.toNat ≤ l.reason_at.toNat := by
    unfold SolverAllocation.satWords at budget
    simp only [sat_layout, Option.pure_def, Option.some.injEq] at made
    subst l
    simp (disch := omega) only [UInt32.toNat_add, UInt32.toNat_ofNat,
      Nat.reducePow, Nat.mod_eq_of_lt]
    omega
  exact ⟨bounds.1,bounds.2,by omega,by omega,by change l.state_at.toNat + 5 < _; omega,
    by change l.state_at.toNat + 37 < _; omega,signed.trailSigned,signed.signedState⟩

theorem Coherent.ready {l m w} (h : Coherent l m) (storage : Storage l m.size)
    (valid : varIndex w < l.vars.toNat) (free : value l m (varIndex w) = 0) : Ready l m w :=
  ⟨valid,h.room valid free,storage.assignLevel,storage.levelReason,storage.reasonTrail,
    storage.trailState,storage.levelFits,by
      have noWrap := storage.stateNoWrap
      change l.state_at.toNat + 37 < _ at noWrap
      change l.state_at.toNat + 5 < _
      omega,storage.trailSigned,storage.signedState⟩

private theorem prior_reason {l m out w c} (ready : Ready l m w) (step : Enqueued l m out w c)
    (old : UInt32) (valid : varIndex old < l.vars.toNat) (other : varIndex old ≠ varIndex w) :
    reason l out old = reason l m old := by
  have cache := ready.trailBeforeSigned
  obtain ⟨vw,_,al,lr,rt,ts,_,_,_,_⟩ := ready
  have frame := step.frame (reasonSlot l old)
    (by dsimp [reasonSlot,assignSlot]; omega) (by dsimp [reasonSlot,levelSlot]; omega)
    (by dsimp [reasonSlot]; omega) (by dsimp [reasonSlot,trailSlot]; omega)
    (by change l.reason_at.toNat + varIndex old ≠ l.state_at.toNat + 3; omega)
    (by dsimp [reasonSlot,signedSlot]; omega) (by dsimp [reasonSlot,signedSlot]; omega)
  simp only [reason, Array.getD_eq_getD_getElem?, frame]

/-- The extracted append preserves all older reason words and assignments;
a new decision or live unit reason keeps the entire trail coherent. -/
theorem Coherent.enqueue {l m out w c} (h : Coherent l m) (ready : Ready l m w)
    (free : value l m (varIndex w) = 0) (step : Enqueued l m out w c)
    (clauseCount : ActiveDB.count l out = ActiveDB.count l m)
    (live : c ≠ SAT_NONE → c.toNat < ActiveDB.count l m) : Coherent l out := by
  have fresh := absent h free
  have diff (old : UInt32) (hw : old ∈ trail l m) : varIndex old ≠ varIndex w :=
    fun eq => fresh (List.mem_map.mpr ⟨old,hw,eq⟩)
  have entry (word : UInt32) (hw : word ∈ trail l out) : word ∈ trail l m ∨ word = w := by
    simpa [trail_append step] using hw
  refine ⟨distinct_variables step h.distinct fresh,?_,?_,?_⟩
  · intro word hw
    rcases entry word hw with old | rfl
    · exact h.bounded word old
    · exact ready.variableValid
  · intro word hw
    rcases entry word hw with old | rfl
    · rw [assignment_unchanged ready step _ (h.bounded _ old) (diff _ old)]
      exact h.assigned word old
    · exact step.assignment
  · intro word hw
    rw [clauseCount]
    rcases entry word hw with old | rfl
    · rw [prior_reason ready step _ (h.bounded _ old) (diff _ old)]
      exact h.live word old
    · simpa only [reason, step.reasonWord] using live

/-- A fresh unit at a reached miss is guaranteed to fit. The extracted
enqueue succeeds and the real watch loop continues on a coherent arena. -/
theorem unit_visit {l s circ ns n w fuel} (node : Reached l s circ ns n w)
    (layout : ActiveDB.Layout l s.mem) (storage : Storage l s.mem.size)
    (db : ActiveDB.RepresentedDB l s.mem) (h : Coherent l s.mem)
    (live : w.clause.toNat < ActiveDB.count l s.mem)
    (seen : NoMove l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) n w fuel)
    (free : w.value = 0) :
    ∃ out, sat_enqueue l s.mem w.other w.clause fuel = some ((),out) ∧ Coherent l out ∧
      (∀ a, ActiveDB.Completes l out a ↔ ActiveDB.Completes l s.mem a) ∧
      Queue.watchList l circ s (fuel+1+ns.length) =
        sat_propagate.loop2 l out SAT_NONE (s.visits+ns.length.toUInt32+1) (s.hits+ns.length.toUInt32)
          circ (Queue.literal l s ^^^ 1) n w.next fuel := by
  obtain ⟨closed,_⟩ := scan_exhausted node.policy seen
  obtain ⟨read,valid,_⟩ := other_value node.physical node.read node.clause closed
  have zero := read.symm.trans free
  have room := h.ready storage valid zero
  obtain ⟨out,ran,step⟩ := SATEnqueue.enqueue _ _ _ _ fuel room
  obtain ⟨head,completes,continued⟩ := ActiveDB.unit node layout db live seen free room ran
  exact ⟨out,ran,h.enqueue room zero step head.count_eq (fun _ => live),completes,continued⟩

/-- A dequeue inside the live prefix reads the assigned trail literal. Its
negation is false and fits the head table used by the real watch loop. -/
theorem Coherent.dequeued {l s} (h : Coherent l s.mem) (storage : Storage l s.mem.size)
    (pending : s.head < Queue.length l s) :
    value l s.mem (varIndex (Queue.literal l s)) = assignedValue (Queue.literal l s) ∧
      AssignedFalse l s.mem (Queue.literal l s ^^^ 1) ∧
      (Queue.literal l s ^^^ 1).toNat < 2 * (l.vars.toNat + 1) := by
  have stateRoom := storage.stateNoWrap
  change l.state_at.toNat + 37 < _ at stateRoom
  have countAddr : (l.state_at + ST_TRAIL_LEN).toNat = countSlot l :=
    Backtrack.addAddr _ _ (by change l.state_at.toNat + 3 < _; omega)
  have inside : s.head.toNat < (trailCount l s.mem).toNat := by
    simpa only [Queue.length,Queue.word,countAddr] using UInt32.lt_iff_toNat_lt.mp pending
  have fits := h.fits
  have ts := storage.trailState
  have addr := Backtrack.addAddr l.trail_at s.head (by omega)
  have member : Queue.literal l s ∈ trail l s.mem :=
    List.mem_map.mpr ⟨s.head.toNat,List.mem_range.mpr inside,by simp only [Queue.literal,addr,trailSlot]⟩
  have assigned := h.assigned _ member
  have varBound := h.bounded _ member
  rw [← varIndex_negated] at varBound
  exact ⟨assigned,opposite_false assigned,by unfold varIndex at varBound; omega⟩

/-- A mutation disjoint from assignments, reasons and trail entries preserves
coherence when it also leaves the two relevant state counters unchanged. -/
theorem Coherent.frame {l m out} (h : Coherent l m) (layout : ActiveDB.Layout l m)
    (storage : Storage l m.size) (countEq : ActiveDB.count l out = ActiveDB.count l m)
    (lenEq : trailCount l out = trailCount l m)
    (low : ∀ q, q < l.store_at.toNat → out.getD q 0 = m.getD q 0) : Coherent l out := by
  have fits := h.fits
  have ts := layout.trailStarts
  have st := layout.starts
  have assign := layout.assignments
  have rt := storage.reasonTrail
  have same : trail l out = trail l m := by
    unfold trail
    rw [lenEq]
    apply List.map_congr_left
    intro i hi
    exact low _ (by have := List.mem_range.mp hi; unfold trailSlot; omega)
  refine ⟨by simpa only [variables,same] using h.distinct,by simpa only [same] using h.bounded,?_,?_⟩
  · rw [same]
    intro w hw
    have valid := h.bounded w hw
    exact (low _ (by change l.assign_at.toNat + varIndex w < _; omega)).trans (h.assigned w hw)
  · rw [same,countEq]
    intro w hw
    have valid := h.bounded w hw
    have eq : reason l out w = reason l m w := low _ (by unfold reasonSlot; omega)
    rw [eq]
    exact h.live w hw

/-- Any interleaving of observed watch moves and enqueues preserves the
whole trail, including every earlier live reason. -/
theorem Coherent.steps {l m out} (h : Coherent l m) (layout : ActiveDB.Layout l m)
    (storage : Storage l m.size) (db : ActiveDB.RepresentedDB l m) (steps : ActiveDB.Steps l m out) :
    Coherent l out ∧ out.size = m.size := by
  induction steps with
  | nil => exact ⟨h,rfl⟩
  | snoc previous step ih =>
    obtain ⟨layout',db',_⟩ := previous.preserves layout db
    obtain ⟨h',size⟩ := ih
    have storage' : Storage l _ := size.symm ▸ storage
    cases step with
    | replacement node live ran =>
      obtain ⟨old,frame⟩ := ActiveDB.replacement_with_frame node layout' db' live ran
      refine ⟨h'.frame layout' storage' old.1.count_eq (frame _ (Or.inr (by unfold countSlot; omega)))
        (fun q hq => frame q (Or.inl hq)),?_⟩
      obtain ⟨_,_,_,arena,_,_⟩ := WatchSearch.moved_result ran
      rw [Array.size_setIfInBounds,arena]
      unfold WatchSearch.relocate
      split <;> simp [size]
    | unit node live seen free room ran =>
      obtain ⟨closed,_⟩ := scan_exhausted node.policy seen
      obtain ⟨read,_,_⟩ := other_value node.physical node.read node.clause closed
      have enq := SATEnqueue.of_run room ran
      have head := (ActiveDB.enqueue_frame layout' db' room ran).1
      exact ⟨h'.enqueue room (read.symm.trans free) enq head.count_eq (fun _ => live),enq.size.trans size⟩

/-- Publishing the queue head and its two performance counters leaves every
trail assignment and every live reason available to the next solver phase. -/
theorem Coherent.published {l s} (h : Coherent l s.mem) (layout : ActiveDB.Layout l s.mem)
    (storage : Storage l s.mem.size) : Coherent l (Queue.publish l s) := by
  have bound := storage.stateNoWrap
  change l.state_at.toNat + 37 < _ at bound
  have address (k : UInt32) (hk : k.toNat ≤ 37) :
      (l.state_at+k).toNat = l.state_at.toNat + k.toNat := Backtrack.addAddr _ _ (by omega)
  have stable (q : Nat) (hq : q ≤ l.state_at.toNat + 3) :
      (Queue.publish l s).getD q 0 = s.mem.getD q 0 := by
    have keep := Queue.publish_frame l s q
      (by rw [address ST_QHEAD (by decide)]; change q ≠ l.state_at.toNat + 4; omega)
      (by rw [address ST_WATCH_VISITS (by decide)]; change q ≠ l.state_at.toNat + 36; omega)
      (by rw [address ST_BLOCK_HITS (by decide)]; change q ≠ l.state_at.toNat + 37; omega)
    simp only [Array.getD_eq_getD_getElem?,keep]
  apply h.frame layout storage
  · simp only [ActiveDB.count,Queue.word,ST_CLAUSES,UInt32.add_zero,stable l.state_at.toNat (by omega)]
  · exact stable _ (Nat.le_refl _)
  · intro q hq
    have := layout.regions.store
    have := layout.regions.heads
    have := layout.regions.links
    have := layout.regions.blocks
    have := layout.scratch
    have := layout.state
    exact stable q (by omega)

/-- The next reduction can lock every reason on the trail. Its dynamic
preconditions follow from the database and coherence at the end of propagation. -/
theorem Coherent.reduceReady {l m} (h : Coherent l m) (physical : ReduceLocks.Physical l m.size)
    (capacity : ActiveDB.count l m ≤ l.clause_cap.toNat) : ReduceLocks.Ready l m := by
  have member (i : Nat) (hi : i < (trailCount l m).toNat) : Backtrack.entry l m i ∈ trail l m :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have idx (w : UInt32) : (Backtrack.varOf w).toNat = varIndex w := by rw [Backtrack.varOf,UInt32.toNat_div]; rfl
  have ne (i j : Nat) (hi : i < (trailCount l m).toNat) (hj : j < (trailCount l m).toNat) (lt : i < j) :
      varIndex (Backtrack.entry l m i) ≠ varIndex (Backtrack.entry l m j) := by
    have distinct := List.pairwise_iff_getElem.mp h.distinct i j
      (by simpa [variables,trail] using hi) (by simpa [variables,trail] using hj) lt
    simpa [variables,trail,Backtrack.entry] using distinct
  refine ⟨physical,capacity,⟨h.fits,fun i hi => (idx _).symm ▸ h.bounded _ (member i hi),?_⟩,?_⟩
  · intro i j hi hj eq
    have same := congrArg UInt32.toNat eq
    rw [idx,idx] at same
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact False.elim (ne i j hi hj lt same)
    · exact eq
    · exact False.elim (ne j i hj hi gt same.symm)
  · intro i hi
    simpa only [ReduceLocks.reason,ReasonRemap.reason,ReasonRemap.slot,idx,reason,reasonSlot,
      ActiveDB.count,Queue.word,ReduceLocks.clauses] using h.live _ (member i hi)

end Oak.SATPropagation.PropagationTrail
