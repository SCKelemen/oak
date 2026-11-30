import Oak.SATCompactionReachability

/-! The compaction, reason remapping and watch rebuilding phases operate on
the same mutable Oak arena. Connect their extracted executions in source order. -/
namespace Oak.SATPropagation.WatchReachability

open Oak SATEnqueue PropagationTrail WatchVisit.Semantics

private theorem remapReady {l m compacted n} (r : Compaction.Ready l m n) (done : Compaction.Compacted l m compacted n)
    (pre : ReduceLocks.Ready l m)
    (link : ReasonRemap.KeptReasons l m compacted (trailCount l m)) :
    ReasonRemap.Ready l compacted (trailCount l m) := by
  obtain ⟨sl,li,is,sr,rl,lc,cs⟩ := r.physical.ordered
  have tr := pre.physical.layout.trailLimit
  have ls := pre.physical.layout.limitStarts
  refine ⟨⟨pre.physical.layout,by omega,by omega,done.size ▸ r.physical.room⟩,
    ⟨pre.trail.fits,?_,?_⟩,?_⟩
  · intro i hi; rw [link.words i hi]; exact pre.trail.boundedVar i hi
  · intro i j hi hj same; rw [link.words i hi,link.words j hj] at same
    exact pre.trail.unique i j hi hj same
  · intro i hi live; rw [link.reasons i hi] at live ⊢
    exact Nat.lt_of_lt_of_le (pre.liveID i hi live) pre.capacity

private theorem afterReasons {l m a b n} (h : Coherent l m)
    (packed : Compaction.Compacted l m a n)
    (layout : Backtrack.Layout l) (link : ReasonRemap.KeptReasons l m a (trailCount l m))
    (r : ReasonRemap.Ready l a (trailCount l m)) (remap : ReasonRemap.Remapped l a b (trailCount l m))
    (locked : ∀ i, i < (trailCount l m).toNat → ReasonRemap.reason l m i ≠ SAT_NONE →
      (ReasonRemap.reason l m i).toNat < n.toNat ∧ Compaction.keptAt l m (ReasonRemap.reason l m i).toNat) :
    Coherent l b := by
  have ar := layout.assignReason
  have rp := layout.reasonPhase
  have ph := layout.phaseHeap
  have hp := layout.heapBeforePos
  have pt := layout.posBeforeTrail
  have tl := layout.trailLimit
  have ls := layout.limitStarts
  have ts := layout.trailBeforeState
  have original : trail l a = trail l m := by
    unfold trail
    rw [link.currentCount]
    exact List.map_congr_left (fun i hi => link.words i (List.mem_range.mp hi))
  have same := (ReasonRemap.trail_unchanged r remap).trans original
  have entryEq (i : Nat) (hi : i < (trailCount l m).toNat) : Backtrack.entry l b i = Backtrack.entry l m i :=
    (ReasonRemap.upper r remap _ (by unfold trailSlot; omega)).trans (link.words i hi)
  have indexEq (w : UInt32) : (Backtrack.varOf w).toNat = varIndex w := by rw [Backtrack.varOf,UInt32.toNat_div]; rfl
  refine ⟨by simpa only [variables,same] using h.distinct,by simpa only [same] using h.bounded,?_,?_⟩
  · rw [same]
    intro w hw
    have bound := h.bounded w hw
    have eq := remap.frame (l.assign_at.toNat+varIndex w) (fun i _ => by unfold ReasonRemap.slot; omega)
    unfold value
    rw [eq,packed.below _ (by omega)]
    exact h.assigned w hw
  · rw [same]
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    have inside := List.mem_range.mp hi
    have why := ReasonRemap.live_reason r remap i inside
    rw [link.reasons i inside] at why
    have old := entryEq i inside
    change b.getD (l.reason_at.toNat+(Backtrack.varOf (Backtrack.entry l b i)).toNat) 0 = _ at why
    rw [old,indexEq] at why
    change reason l b (Backtrack.entry l m i) ≠ SAT_NONE → _
    rw [show reason l b (Backtrack.entry l m i) = _ from why]
    intro nonempty
    have oldLive : ReasonRemap.reason l m i ≠ SAT_NONE := by
      intro was
      exact nonempty (by simp only [was,ReasonRemap.mapped,if_true])
    obtain ⟨live,kept⟩ := locked i inside oldLive
    have rank := packed.live_rank live kept
    have eq := ReasonRemap.upper r remap l.state_at.toNat ts
    simpa only [ActiveDB.count,Queue.word,ST_CLAUSES,UInt32.add_zero,eq,Compaction.state,Nat.add_zero] using rank

/-- Every bounded variable assignment and both signed lookup words are identical
in the two arenas. This describes the writes independently of the input codes. -/
structure LookupFrame (l : SatLayout) (m out : Array UInt32) : Prop where
  assignments : ∀ v, v<l.vars.toNat → out.getD (l.assign_at.toNat+v) 0=m.getD (l.assign_at.toNat+v) 0
  signs : ∀ i, i<2*l.vars.toNat → out.getD (l.literal_state_at.toNat+i) 0=m.getD (l.literal_state_at.toNat+i) 0

theorem LookupFrame.trans {l m a out} (ab : LookupFrame l m a) (bc : LookupFrame l a out) :
    LookupFrame l m out :=
  ⟨fun v hv => (bc.assignments v hv).trans (ab.assignments v hv),
    fun i hi => (bc.signs i hi).trans (ab.signs i hi)⟩

theorem LookupFrame.coherent {l m out} (fr : LookupFrame l m out) (lay : ActiveDB.Layout l m)
    (old : SignedLookup.Coherent l m) : SignedLookup.Coherent l out := by
  intro w hw
  have signed := lay.signedRemap
  have top := l.remap_at.toNat_lt
  have addr := SignedLookup.address hw (by omega)
  have i : w.toNat<2*l.vars.toNat := by unfold varIndex at hw; omega
  have before := old w hw
  simpa only [SignedLookup.read,addr,signedSlot,fr.signs _ i,fr.assignments _ hw] using before

/-- From an admitted pre-compaction arena and its retained live reasons,
the three actual Oak passes produce a coherent trail and exact watched
lists indexed by the new clause IDs. Both assignment representations are framed.
Old cursor, next, head, and blocker contents are unrestricted. -/
theorem compact_remap_rebuild_framed {l m fuel}
    (lay : ActiveDB.Layout l m) (storage : Storage l m.size)
    (physical : ReduceLocks.Physical l m.size) (r : Compaction.Ready l m (Queue.word l m ST_CLAUSES))
    (trail : Coherent l m) (bounded : BoundedWords l m) (codes : ActiveCodes l m)
    (kept : ∀ i, i < (trailCount l m).toNat → ReasonRemap.reason l m i ≠ SAT_NONE →
      Compaction.keptAt l m (ReasonRemap.reason l m i).toNat)
    (fuelStore : ActiveDB.count l m + l.store_cap.toNat < fuel)
    (fuelHeads : WatchRebuild.headCount l < fuel) :
    ∃ a b out, sat_compact_clauses_pass l m (Queue.word l m ST_CLAUSES) fuel = some ((),a) ∧
      sat_remap_reasons_pass l a (trailCount l m) fuel = some ((),b) ∧
      sat_rebuild_watches_pass l b (Queue.word l a ST_CLAUSES) fuel = some ((),out) ∧
      out.size = m.size ∧ Installed l out ∧ Coherent l out ∧ LookupFrame l m out := by
  obtain ⟨a,runA,packed⟩ := Compaction.compact r fuel fuelStore
  have pre := trail.reduceReady physical r.count
  have locks := fun i hi h => And.intro (pre.liveID i hi h) (kept i hi h)
  have link := Compaction.kept_reasons r packed physical.layout rfl pre.trail locks
  have remapR := remapReady r packed pre link
  have tr := trail.fits
  change 2*(l.vars.toNat+1) < fuel at fuelHeads
  obtain ⟨b,runB,remap⟩ := ReasonRemap.completes remapR fuel (by omega)
  have coherent := afterReasons trail packed physical.layout link remapR remap locks
  have layoutA := lay.of_size packed.size
  have layoutB := layoutA.of_size remap.size
  have before (i : Nat) (hi : i < ActiveDB.count l m) (_ : Compaction.keptAt l m i) (j : Nat)
      (hj : j < Compaction.width l m i) :
      let x := Compaction.read l m .literals (Compaction.start l m i+j)
      varIndex x < l.vars.toNat ∧ (value l m (varIndex x)).toNat ≤ 2 := by
    let c := UInt32.ofNat i
    have cNat : c.toNat = i := Nat.mod_eq_of_lt (by have cap := r.count; have lim := l.clause_cap.toNat_lt; change i < (Queue.word l m ST_CLAUSES).toNat at hi; omega)
    have live : c.toNat < ActiveDB.count l m := cNat ▸ hi
    have width : j < ActiveDB.width l m c := by change j < Compaction.width l m c.toNat; rwa [cNat]
    have same : word l m c j = Compaction.read l m .literals (Compaction.start l m i+j) := by
      simp only [word,ActiveDB.start,Compaction.read,Compaction.addr,Compaction.base,Compaction.start,cNat,Nat.add_assoc]
    rw [← same]
    exact ⟨bounded c live j width,codes c live j width⟩
  have sep : l.assign_at.toNat + l.vars.toNat ≤ l.starts_at.toNat := by
    have := storage.assignLevel; have := storage.levelReason; have := storage.reasonTrail; have := lay.trailStarts; omega
  have rows := (compacted_rows r packed sep before).remap remapR remap
  have cEq : Queue.word l b ST_CLAUSES = Queue.word l a ST_CLAUSES := by
    simp only [Queue.word,ST_CLAUSES,UInt32.add_zero]
    exact ReasonRemap.upper remapR remap _ physical.layout.trailBeforeState
  have countA : (Queue.word l a ST_CLAUSES).toNat = (Compaction.state l a 0).toNat := by
    simp only [Queue.word,ST_CLAUSES,UInt32.add_zero,Compaction.state,Nat.add_zero]
  have countFuel : (Queue.word l a ST_CLAUSES).toNat < fuel := by
    rw [countA,packed.count_nat]
    have bound := Compaction.rank_le l m (ActiveDB.count l m)
    change Compaction.rank l m (ActiveDB.count l m) < fuel
    omega
  obtain ⟨out,runOut,frame,installed⟩ := rows.rebuilt layoutB (congrArg UInt32.toNat cEq.symm) fuelHeads countFuel
  have size := remap.size.trans packed.size
  have store := layoutB.regions.store
  have h := frame.headers layoutB rows.db
  refine ⟨a,b,out,runA,runB,runOut,frame.size.trans size,installed,coherent.frame layoutB (size.symm ▸ storage)
    h.count_eq (frame.read _ (.inr (by unfold countSlot; omega))) (fun q hq => frame.read q (.inl (by omega))),?_,?_⟩
  · intro v hv
    have scope := lay.assignments
    have reasons := physical.layout.assignReason
    exact (frame.read _ (.inl (by omega))).trans
      ((remap.frame _ (fun i _ => by unfold ReasonRemap.slot;omega)).trans (packed.below _ (by omega)))
  · intro i hi
    have block := lay.blocksSigned
    have end_ := lay.signedRemap
    have store' := physical.layout.storeSigned
    have trail_ := physical.layout.trailLimit
    have starts := physical.layout.limitStarts
    have widths := physical.layout.startsLengths
    have literal := physical.layout.lengthsStore
    exact (frame.gap _ (by omega) (by omega)).trans
      ((ReasonRemap.upper remapR remap _ (by omega)).trans (packed.gap _ (by omega) (by omega)))

/-- The original installed-watch and coherent-trail handoff follows from
the stronger physical lookup frame. -/
theorem compact_remap_rebuild {l m fuel}
    (lay : ActiveDB.Layout l m) (storage : Storage l m.size)
    (physical : ReduceLocks.Physical l m.size) (r : Compaction.Ready l m (Queue.word l m ST_CLAUSES))
    (trail : Coherent l m) (bounded : BoundedWords l m) (codes : ActiveCodes l m)
    (kept : ∀ i, i < (trailCount l m).toNat → ReasonRemap.reason l m i ≠ SAT_NONE →
      Compaction.keptAt l m (ReasonRemap.reason l m i).toNat)
    (fuelStore : ActiveDB.count l m + l.store_cap.toNat < fuel)
    (fuelHeads : WatchRebuild.headCount l < fuel) :
    ∃ a b out, sat_compact_clauses_pass l m (Queue.word l m ST_CLAUSES) fuel = some ((),a) ∧
      sat_remap_reasons_pass l a (trailCount l m) fuel = some ((),b) ∧
      sat_rebuild_watches_pass l b (Queue.word l a ST_CLAUSES) fuel = some ((),out) ∧
      out.size = m.size ∧ Installed l out ∧ Coherent l out := by
  obtain ⟨a,b,out,compact,remap,rebuild,size,installed,coherent,_⟩ :=
    compact_remap_rebuild_framed lay storage physical r trail bounded codes kept fuelStore fuelHeads
  exact ⟨a,b,out,compact,remap,rebuild,size,installed,coherent⟩

end Oak.SATPropagation.WatchReachability
