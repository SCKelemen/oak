import Oak.SATWatchReachability

/-! Ordinary descriptors and literal words across the contiguous compaction
and reason-remap phases, before the old watch lists are discarded. -/
namespace Oak.SATPropagation.WatchReachability

open Oak WatchVisit.Semantics

structure Rows (l : SatLayout) (m : Array UInt32) : Prop where
  db : ActiveDB.RepresentedDB l m
  bounded : BoundedWords l m
  codes : ActiveCodes l m

private theorem count_eq (l : SatLayout) (m : Array UInt32) :
    ActiveDB.count l m = (Compaction.state l m 0).toNat := by
  simp only [ActiveDB.count,Queue.word,ST_CLAUSES,UInt32.add_zero,Compaction.state,Nat.add_zero]

/-- Recover all live rows from before the move. Only surviving literals need
carry valid variables and assignment codes, even when deleted rows do not. -/
theorem compacted_rows {l m out} (r : Compaction.Ready l m (Queue.word l m ST_CLAUSES))
    (done : Compaction.Compacted l m out (Queue.word l m ST_CLAUSES))
    (separated : l.assign_at.toNat + l.vars.toNat ≤ l.starts_at.toNat)
    (old : ∀ i, i < ActiveDB.count l m → Compaction.keptAt l m i → ∀ j, j < Compaction.width l m i →
      let x := Compaction.read l m .literals (Compaction.start l m i+j)
      SATEnqueue.varIndex x < l.vars.toNat ∧ (value l m (SATEnqueue.varIndex x)).toNat ≤ 2) :
    Rows l out := by
  have current : Queue.word l out ST_CLAUSES = Compaction.state l out 0 := by
    simp only [Queue.word,ST_CLAUSES,UInt32.add_zero,Compaction.state,Nat.add_zero]
  have ready := done.ready r
  rw [← current] at ready
  have each (c : UInt32) (hc : c.toNat < ActiveDB.count l out) (j : Nat) (hj : j < ActiveDB.width l out c) :
      SATEnqueue.varIndex (word l out c j) < l.vars.toNat ∧
        (value l out (SATEnqueue.varIndex (word l out c j))).toNat ≤ 2 := by
    obtain ⟨i,hi,kept,_,_,width,words⟩ := done.row_origin r c.toNat (by rwa [← count_eq])
    have hw := words j hj
    have before := old i hi kept j (by rwa [← width])
    have same : word l out c j = Compaction.read l m .literals (Compaction.start l m i+j) := by
      simpa only [word,ActiveDB.start,Compaction.read,Compaction.addr,Compaction.base,Compaction.start,Nat.add_assoc] using hw
    rw [same]
    refine ⟨before.1,?_⟩
    have framed := done.below (l.assign_at.toNat + SATEnqueue.varIndex
      (Compaction.read l m .literals (Compaction.start l m i+j))) (by have := before.1; omega)
    unfold value
    rw [framed]
    exact before.2
  exact ⟨ActiveDB.of_compaction_ready ready,fun c hc i hi => (each c hc i hi).1,
    fun c hc i hi => (each c hc i hi).2⟩

/-- A reason remap cannot change which descriptors are active, their spans,
their literals or the corresponding assignments. -/
theorem Rows.remap {l m out n} (rows : Rows l m) (r : ReasonRemap.Ready l m n)
    (done : ReasonRemap.Remapped l m out n) : Rows l out := by
  have lay := r.physical.layout
  have tr := lay.trailLimit
  have st := lay.limitStarts
  have len := lay.startsLengths
  have store := lay.lengthsStore
  have state := lay.storeState
  have hdr : ActiveDB.Headers l m out := by
    refine ⟨?_,fun c _ => congrArg UInt32.toNat (ReasonRemap.upper r done _ (by omega)),
      fun c _ => congrArg UInt32.toNat (ReasonRemap.upper r done _ (by omega))⟩
    simp only [ActiveDB.count,Queue.word,ST_CLAUSES,UInt32.add_zero]
    exact congrArg UInt32.toNat (ReasonRemap.upper r done _ (by omega))
  have each (c : UInt32) (hc : c.toNat < ActiveDB.count l out) (j : Nat) (hj : j < ActiveDB.width l out c) :
      SATEnqueue.varIndex (word l out c j) < l.vars.toNat ∧ (value l out (SATEnqueue.varIndex (word l out c j))).toNat ≤ 2 := by
    rw [hdr.count_eq] at hc
    rw [hdr.widths _ hc] at hj
    have wordEq : word l out c j = word l m c j := by
      unfold word
      rw [hdr.starts _ hc]
      exact ReasonRemap.upper r done _ (by omega)
    rw [wordEq]
    have valid := rows.bounded c hc j hj
    have low := lay.assignReason
    have eq := done.frame (l.assign_at.toNat+SATEnqueue.varIndex (word l m c j)) (fun i _ => by
      unfold ReasonRemap.slot; omega)
    exact ⟨valid,by unfold value; rw [eq]; exact rows.codes c hc j hj⟩
  exact ⟨hdr.transport rows.db,fun c hc i hi => (each c hc i hi).1,fun c hc i hi => (each c hc i hi).2⟩

end Oak.SATPropagation.WatchReachability
