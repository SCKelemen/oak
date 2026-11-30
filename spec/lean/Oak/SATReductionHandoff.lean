import Oak.SATDeleteTrace
import Oak.SATWatchWorld

/-! The production reduction marking, binary deletion recording, stable row
compaction, reason remap and watch rebuild, in source order. This models the
call path that enters deletion; the mark projection stops at its guard. -/
namespace Oak.SATPropagation.WatchReachability

open Oak SATEnqueue WatchVisit.Semantics PropagationTrail

/-- The extracted deletion routine saves its original clause and trail counts
before recording and uses those same values for compaction and reason remap. -/
structure ReductionCalls (l : SatLayout) (m marked recorded compacted remapped out : Array UInt32) (fuel : Nat) : Prop where
  mark : sat_reduce_marks l m fuel = some ((),marked)
  record : sat_delete_binary_trace l marked fuel = some (false,recorded)
  compact : sat_compact_clauses_pass l recorded (Queue.word l marked ST_CLAUSES) fuel = some ((),compacted)
  remap : sat_remap_reasons_pass l compacted (trailCount l marked) fuel = some ((),remapped)
  rebuild : sat_rebuild_watches_pass l remapped (Queue.word l compacted ST_CLAUSES) fuel = some ((),out)

theorem ReductionCalls.unique {l m a b c d e a' b' c' d' e' fuel}
    (one : ReductionCalls l m a b c d e fuel) (two : ReductionCalls l m a' b' c' d' e' fuel) : e = e' := by
  have eq := congrArg Prod.snd (Option.some.inj (one.mark.symm.trans two.mark))
  change a=a' at eq; subst a'
  have eq := congrArg Prod.snd (Option.some.inj (one.record.symm.trans two.record))
  change b=b' at eq; subst b'
  have eq := congrArg Prod.snd (Option.some.inj (one.compact.symm.trans two.compact))
  change c=c' at eq; subst c'
  have eq := congrArg Prod.snd (Option.some.inj (one.remap.symm.trans two.remap))
  change d=d' at eq; subst d'
  exact congrArg Prod.snd (Option.some.inj (one.rebuild.symm.trans two.rebuild))

private theorem physSize {l a b} (p : DeleteTrace.Physical l a) (sz : b.size=a.size) :
    DeleteTrace.Physical l b :=
  ⟨⟨p.ordered,sz ▸ p.room,p.noWrap⟩,p.activityRecord,p.recordState⟩

/-- Transfer pre-mark facts through the actual lock and record footprints.
In particular, it is the live reason in the *recorded* arena whose lock the
compactor tests. A record overflow may have happened during the handoff. -/
private theorem readyAfter {l m marked recorded} (world : World l m) (physical : ReduceLocks.Physical l m.size)
    (r : Compaction.Ready l m (Queue.word l m ST_CLAUSES)) (rec : DeleteTrace.Physical l marked)
    (mark : ReduceLocks.Protected l m marked) (write : DeleteTrace.Frame l marked recorded) :
    Queue.word l recorded ST_CLAUSES = Queue.word l marked ST_CLAUSES ∧
    Queue.word l recorded ST_CLAUSES = Queue.word l m ST_CLAUSES ∧
    trailCount l recorded = trailCount l marked ∧
    Compaction.Ready l recorded (Queue.word l recorded ST_CLAUSES) ∧ Coherent l recorded ∧
    BoundedWords l recorded ∧ ActiveCodes l recorded ∧ LookupFrame l m recorded ∧
    ∀ i, i < (trailCount l recorded).toNat → ReasonRemap.reason l recorded i ≠ SAT_NONE →
      Compaction.keptAt l recorded (ReasonRemap.reason l recorded i).toNat := by
  have locks := world.trail.reduceReady physical r.count
  obtain ⟨st,len,ids,store,rm,lc,cs⟩ := r.physical.ordered
  have tr := physical.trailLock
  have cap : ActiveDB.count l m ≤ l.clause_cap.toNat := r.count
  have recordState := rec.recordState
  have size := write.size.trans mark.size
  have recordedCount : Queue.word l recorded ST_CLAUSES = Queue.word l marked ST_CLAUSES := by
    simp only [Queue.word,ST_CLAUSES,UInt32.add_zero]
    exact write.read _ (by unfold DeleteTrace.Writable RecordCopy.usedAt RecordCopy.onAt RecordCopy.overflowAt; omega)
  have nEq : Queue.word l recorded ST_CLAUSES = Queue.word l m ST_CLAUSES := recordedCount.trans (by
    simp only [Queue.word,ST_CLAUSES,UInt32.add_zero]
    apply mark.read _ (.inr ?_)
    change l.lock_at.toNat+ActiveDB.count l m ≤ l.state_at.toNat; omega)
  have traceFr := write.compaction rec
  have countEq : trailCount l recorded = trailCount l m := traceFr.count.trans (mark.read _ (.inr (by
    change l.lock_at.toNat + ActiveDB.count l m ≤ l.state_at.toNat+3; omega)))
  have low (q : Nat) (hq : q < l.lock_at.toNat) : recorded.getD q 0 = m.getD q 0 :=
    (traceFr.low _ (by omega)).trans (mark.read _ (.inl hq))
  have spanEq (i : Nat) (hi : i < ActiveDB.count l m) :
      Compaction.start l recorded i = Compaction.start l m i ∧ Compaction.width l recorded i = Compaction.width l m i :=
    ⟨congrArg UInt32.toNat (low _ (by change l.starts_at.toNat+i < _; omega)),
      congrArg UInt32.toNat (low _ (by change l.lengths_at.toNat+i < _; omega))⟩
  have counts : ActiveDB.count l recorded = ActiveDB.count l m := congrArg UInt32.toNat nEq
  have r' : Compaction.Ready l recorded (Queue.word l recorded ST_CLAUSES) := by
    rw [nEq]
    refine ⟨⟨r.physical.ordered,size ▸ r.physical.room,r.physical.noWrap⟩,r.count,?_,?_⟩
    · intro i hi; rw [(spanEq i hi).1,(spanEq i hi).2]; exact r.spans i hi
    · intro i hi; change i+1<ActiveDB.count l m at hi; have prev : i<ActiveDB.count l m := by omega
      rw [(spanEq i prev).1,(spanEq i prev).2,(spanEq (i+1) hi).1]; exact r.sorted i hi
  have rows (c : UInt32) (hc : c.toNat < ActiveDB.count l recorded) (i : Nat) (hi : i < ActiveDB.width l recorded c) :
      varIndex (word l recorded c i) < l.vars.toNat ∧ (value l recorded (varIndex (word l recorded c i))).toNat ≤ 2 := by
    rw [counts] at hc
    have hs : ActiveDB.start l recorded c = ActiveDB.start l m c := (spanEq _ hc).1
    have hw : ActiveDB.width l recorded c = ActiveDB.width l m c := (spanEq _ hc).2
    rw [hw] at hi
    have same : word l recorded c i = word l m c i := by
      unfold word; rw [hs]; have fit := world.installed.db.store c hc; exact low _ (by omega)
    rw [same]; have valid := world.installed.bounded c hc i hi
    refine ⟨valid,?_⟩
    unfold value
    rw [low _ (by have a := world.layout.assignments; omega)]
    exact world.installed.codes c hc i hi
  refine ⟨recordedCount,nEq,traceFr.count,r',world.trail.frame world.layout world.storage counts countEq
    (fun q hq => low _ (by omega)),fun c hc i hi => (rows c hc i hi).1,fun c hc i hi => (rows c hc i hi).2,
    ⟨fun v hv => low _ (by have := world.layout.assignments;omega),
      fun i hi => low _ (by have := world.layout.signedRemap;omega)⟩,?_⟩
  intro i hi why
  rw [countEq] at hi
  have entry : Backtrack.entry l recorded i = Backtrack.entry l m i :=
    low _ (by have bound := world.trail.fits; unfold trailSlot; omega)
  have reasonEq : ReasonRemap.reason l recorded i = ReasonRemap.reason l m i := by
    have bound := locks.trail.boundedVar i hi; have rp := physical.layout.reasonPhase
    have ph := physical.layout.phaseHeap; have hp := physical.layout.heapBeforePos; have pt := physical.layout.posBeforeTrail
    change recorded.getD (l.reason_at.toNat+(Backtrack.varOf (Backtrack.entry l recorded i)).toNat) 0 = _
    rw [entry]; exact low _ (by omega)
  rw [reasonEq] at why ⊢
  have whyLive := locks.liveID i hi why
  have survives :=  (ReduceLocks.live_reason locks mark i hi why).2.2
  change recorded.getD (l.lock_at.toNat+(ReasonRemap.reason l m i).toNat) 0 ≠ 2
  rw [traceFr.low _ (by change (ReasonRemap.reason l m i).toNat < ActiveDB.count l m at whyLive; omega)]
  exact survives

/-- Given ordered input rows and a live coherent arena, the deletion branch
of search-time reduction produces a new propagation world. The predicate
for kept live reasons follows from the actual mark policy on the input.
The input's old locks, recording enable word and recording cursor are free. -/
theorem reduce_delete_rebuild_framed {l m fuel} (world : World l m)
    (physical : ReduceLocks.Physical l m.size) (rec : DeleteTrace.Physical l m)
    (r : Compaction.Ready l m (Queue.word l m ST_CLAUSES)) (printOff : DeleteTrace.printFlag l m ≠ 1)
    (fuelStore : ActiveDB.count l m + l.store_cap.toNat < fuel) (fuelHeads : WatchRebuild.headCount l < fuel) :
    ∃ marked recorded compacted remapped out, ReductionCalls l m marked recorded compacted remapped out fuel ∧
      out.size=m.size ∧ World l out ∧ LookupFrame l m out := by
  have tr := world.trail.fits
  change 2*(l.vars.toNat+1) < fuel at fuelHeads
  have time : max (ReduceLocks.clauses l m).toNat (trailCount l m).toNat < fuel := by
    change max (ActiveDB.count l m) _ < fuel; omega
  obtain ⟨marked,marks,policy⟩ := ReduceLocks.completes (world.trail.reduceReady physical r.count) fuel time
  have before : ReduceLocks.clauses l marked=ReduceLocks.clauses l m := by
    simp only [ReduceLocks.clauses,ST_CLAUSES,UInt32.add_zero]
    apply policy.read _ (.inr ?_)
    have cap : ActiveDB.count l m ≤ l.clause_cap.toNat := r.count; have a := physical.lockActivity; have b := physical.activityState
    change l.lock_at.toNat+ActiveDB.count l m ≤ l.state_at.toNat; omega
  have off : DeleteTrace.printFlag l marked ≠ 1 := by
    have top := r.physical.noWrap; unfold Backtrack.heapCountAt at top
    have addr := Backtrack.addAddr l.state_at ST_PRINT (by change l.state_at.toNat+29 < 2^32; omega)
    have eq : DeleteTrace.printFlag l marked = DeleteTrace.printFlag l m := by
      unfold DeleteTrace.printFlag; rw [addr]; apply policy.read _ (.inr ?_)
      have cap : ActiveDB.count l m ≤ l.clause_cap.toNat := r.count; have a := physical.lockActivity; have b := physical.activityState
      change l.lock_at.toNat+ActiveDB.count l m ≤ l.state_at.toNat+29; omega
    rwa [eq]
  have rec' := physSize rec policy.size
  obtain ⟨recorded,trace,frame⟩ := DeleteTrace.completes rec' fuel (by rw [before]; omega)
  rw [beq_eq_false_iff_ne.mpr off] at trace
  obtain ⟨cn,nEq,len,ready,coherent,bounded,codes,recordFrame,kept⟩ := readyAfter world physical r rec' policy frame
  have size := frame.size.trans policy.size
  obtain ⟨a,b,out,compact,remap,rebuild,last,installed,trail,lookup⟩ :=
    compact_remap_rebuild_framed (world.layout.of_size size) (size ▸ world.storage) (size ▸ physical) ready
      coherent bounded codes kept (by change (Queue.word l recorded ST_CLAUSES).toNat+_ < _; rwa [nEq]) fuelHeads
  rw [cn] at compact; rw [len] at remap
  have finalSize := last.trans size
  have totalFrame := recordFrame.trans lookup
  exact ⟨marked,recorded,a,b,out,⟨marks,trace,compact,remap,rebuild⟩,finalSize,
    ⟨world.layout.of_size finalSize,finalSize ▸ world.storage,trail,installed,totalFrame.coherent world.layout world.signed⟩,
    totalFrame⟩

/-- The original propagation-world handoff follows from the physical reduction frame. -/
theorem reduce_delete_rebuild {l m fuel} (world : World l m)
    (physical : ReduceLocks.Physical l m.size) (rec : DeleteTrace.Physical l m)
    (r : Compaction.Ready l m (Queue.word l m ST_CLAUSES)) (printOff : DeleteTrace.printFlag l m ≠ 1)
    (fuelStore : ActiveDB.count l m + l.store_cap.toNat < fuel) (fuelHeads : WatchRebuild.headCount l < fuel) :
    ∃ marked recorded compacted remapped out, ReductionCalls l m marked recorded compacted remapped out fuel ∧
      out.size=m.size ∧ World l out := by
  obtain ⟨marked,recorded,a,b,out,calls,size,worldOut,_⟩ :=
    reduce_delete_rebuild_framed world physical rec r printOff fuelStore fuelHeads
  exact ⟨marked,recorded,a,b,out,calls,size,worldOut⟩

/-- On an actual solver allocation, row order is the additional arena
requirement for sliding compaction. Capacity and each row's store bound
already follow from the incoming propagation world. -/
theorem allocated_reduction {l m fuel vars clauses store record allocationFuel} (world : World l m)
    (budget : CNFEmission.sat_allocation_fits vars clauses store record allocationFuel = some true)
    (made : sat_layout vars clauses store record allocationFuel = some l) (room : l.total.toNat ≤ m.size)
    (ordered : ∀ i, i+1<ActiveDB.count l m → Compaction.start l m i+Compaction.width l m i ≤ Compaction.start l m (i+1))
    (binary : DeleteTrace.printFlag l m ≠ 1)
    (fuelStore : ActiveDB.count l m+l.store_cap.toNat < fuel) (fuelHeads : WatchRebuild.headCount l < fuel) :
    ∃ marked recorded compacted remapped out, ReductionCalls l m marked recorded compacted remapped out fuel ∧
      out.size=m.size ∧ World l out := by
  have recorder := DeleteTrace.allocated m budget made room
  apply reduce_delete_rebuild world (ReduceLocks.allocated m budget made room) recorder _ binary fuelStore fuelHeads
  refine ⟨recorder.toPhysical,world.installed.db.bounded,?_,ordered⟩
  intro i hi
  have cap := world.installed.db.bounded; have top := l.clause_cap.toNat_lt
  change i < ActiveDB.count l m at hi
  let c := UInt32.ofNat i
  have cn : c.toNat=i := Nat.mod_eq_of_lt (by omega)
  have span := world.installed.db.store c (cn ▸ hi)
  change Compaction.start l m c.toNat+Compaction.width l m c.toNat ≤ _ at span
  rwa [cn] at span

end Oak.SATPropagation.WatchReachability
