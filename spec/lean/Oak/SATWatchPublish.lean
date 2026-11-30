import Oak.SATWatchWorld

/-! The last three stores of sat_propagate publish the queue position and
counters. They preserve the physical watch forest, active CNF and trail. -/
namespace Oak.SATPropagation.WatchTraversal

open Oak WatchSearch.Relocation WatchVisit.Semantics WatchCache WatchInstallLists WatchReachability

structure Published (l : SatLayout) (s : Queue.State) : Prop where
  world : World l (Queue.publish l s)
  headers : ActiveDB.Headers l s.mem (Queue.publish l s)
  clauses : ∀ c, c.toNat < ActiveDB.count l s.mem → clauseAt l (Queue.publish l s) c = clauseAt l s.mem c
  assignments : ∀ a, Extends l (Queue.publish l s) a ↔ Extends l s.mem a
  completes : ∀ a, ActiveDB.Completes l (Queue.publish l s) a ↔ ActiveDB.Completes l s.mem a
  trailLength : Queue.word l (Queue.publish l s) ST_TRAIL_LEN = Queue.word l s.mem ST_TRAIL_LEN
  extendsTrail : Queue.Extends l s.mem (Queue.publish l s)

theorem Published.count {l s} (p : Published l s) : ActiveDB.count l (Queue.publish l s) = ActiveDB.count l s.mem :=
  p.headers.count_eq

theorem publish {l s} (world : World l s.mem) : Published l s := by
  let out := Queue.publish l s
  have size : out.size = s.mem.size := by simp [out,Queue.publish]
  have cap := world.installed.db.bounded
  have starts := world.layout.starts; have lens := world.layout.lengths
  have store := world.layout.regions.store; have heads := world.layout.regions.heads
  have links := world.layout.regions.links; have blocks := world.layout.regions.blocks
  have scratch := world.layout.scratch; have state := world.layout.state
  have ass := world.layout.assignments; have ts := world.layout.trailStarts
  have noWrap := world.storage.stateNoWrap
  change l.state_at.toNat+37 < 2^32 at noWrap
  have addr (k : UInt32) (h : k.toNat ≤ 37) := Backtrack.addAddr l.state_at k (by omega)
  have low (q : Nat) (h : q ≤ l.state_at.toNat+3) : out.getD q 0 = s.mem.getD q 0 := by
    have frame := Queue.publish_frame l s q
      (by rw [addr ST_QHEAD (by decide)]; change q ≠ l.state_at.toNat+4; omega)
      (by rw [addr ST_WATCH_VISITS (by decide)]; change q ≠ l.state_at.toNat+36; omega)
      (by rw [addr ST_BLOCK_HITS (by decide)]; change q ≠ l.state_at.toNat+37; omega)
    simp only [out,Array.getD_eq_getD_getElem?,frame]
  have hdr : ActiveDB.Headers l s.mem out := by
    refine ⟨?_,fun c hc => congrArg UInt32.toNat (low _ (by omega)),fun c hc => congrArg UInt32.toNat (low _ (by omega))⟩
    simp only [ActiveDB.count,Queue.word,ST_CLAUSES,UInt32.add_zero]; exact congrArg UInt32.toNat (low _ (by omega))
  have literalWord (c : UInt32) (hc : c.toNat < ActiveDB.count l s.mem) (i : Nat) (hi : i < ActiveDB.width l s.mem c) :
      word l out c i = word l s.mem c i := by
    have fit := world.installed.db.store c hc
    unfold word; rw [hdr.starts c hc]; exact low _ (by omega)
  have assignment (v : Nat) (ok : v < l.vars.toNat) : value l out v = value l s.mem v := low _ (by omega)
  have ext (a) : Extends l out a ↔ Extends l s.mem a :=
    forall_congr' (fun v => forall_congr' (fun hv => by rw [assignment v hv]))
  have clauses (c : UInt32) (hc : c.toNat < ActiveDB.count l s.mem) : clauseAt l out c = clauseAt l s.mem c := by
    change (SATModel.rawClause out (l.store_at.toNat+ActiveDB.start l out c) (ActiveDB.width l out c)).map _ = _
    rw [hdr.widths _ hc]
    apply congrArg (List.map SATModel.literal)
    unfold SATModel.rawClause
    exact List.map_congr_left (fun i hi => literalWord c hc i (List.mem_range.mp hi))
  have live (q : UInt32) : Watched l out q ↔ Watched l s.mem q := by
    unfold Watched; rw [hdr.count_eq]
    exact and_congr_right (fun h => by rw [hdr.widths _ h])
  have oppositeWord (q : UInt32) (active : Watched l s.mem q) : opposite l out q = opposite l s.mem q := by
    apply literalWord _ active.1
    rw [otherIndex]; have := active.2; omega
  have signed : SignedLookup.Coherent l out := by
    intro lit valid
    have gap := world.layout.signedRemap
    have st := world.layout.state
    have top := l.state_at.toNat_lt
    have a := SignedLookup.address valid (by omega)
    have x : lit.toNat < 2*l.vars.toNat := by unfold SATEnqueue.varIndex at valid; omega
    have assign := world.storage.assignLevel; have level := world.storage.levelReason
    have reason := world.storage.reasonTrail; have trail := world.storage.trailState
    change out.getD (l.literal_state_at+lit).toNat 0 = SignedLookup.encode (out.getD (l.assign_at.toNat+SATEnqueue.varIndex lit) 0) lit
    rw [a,low _ (by unfold SATEnqueue.signedSlot;omega),low _ (by omega)]
    simpa only [SignedLookup.read,a] using world.signed lit valid
  have full : World l out := by
    refine ⟨world.layout.of_size size,size ▸ world.storage,world.trail.published world.layout world.storage,?_,signed⟩
    refine ⟨⟨hdr.transport world.installed.db,?_,?_⟩,?_,?_,?_⟩
    · intro c hc i hi
      rw [hdr.count_eq] at hc; rw [hdr.widths _ hc] at hi
      rw [literalWord c hc i hi]; exact world.installed.bounded _ hc _ hi
    · intro c hc i hi
      rw [hdr.count_eq] at hc; rw [hdr.widths _ hc] at hi
      rw [literalWord c hc i hi,assignment _ (world.installed.bounded _ hc _ hi)]
      exact world.installed.codes _ hc _ hi
    · obtain ⟨lists,forest⟩ := world.installed.forest
      refine ⟨lists, (forest.frame (fun q h => (live q).2 h) ?_ ?_).congr (fun n => (live n).symm) (fun _ _ => rfl)⟩
      · intro q active
        apply oppositeWord
        unfold Watched; rw [sibling_owner]; exact active
      · intro p valid; apply low
        cases p <;> simp only [Pointer.addr,Pointer.valid] at * <;> omega
    · intro q active
      have old := (live q).1 active
      rw [oppositeWord _ old,← world.installed.cache _ old]
      unfold cached
      have bounded := boundedNode world.installed.db old; have top := l.learnt_at.toNat_lt
      rw [Backtrack.addAddr _ _ (by omega)]
      apply low; omega
    · intro c hc hcWidth
      rw [hdr.count_eq] at hc; rw [hdr.widths _ hc] at hcWidth ⊢
      change 2 ≤ out.getD _ 0 ∧ _ < _
      rw [low _ (by omega)]
      exact world.installed.cursors c hc hcWidth
  have trailCount : Queue.word l out ST_TRAIL_LEN = Queue.word l s.mem ST_TRAIL_LEN := by
    unfold Queue.word; rw [addr ST_TRAIL_LEN (by decide)]; exact low _ (Nat.le_refl _)
  refine ⟨full,hdr,clauses,ext,?_,trailCount,UInt32.le_of_eq trailCount.symm,?_⟩
  · intro a
    unfold ActiveDB.Completes ActiveDB.Models
    rw [ext,hdr.count_eq]
    exact and_congr_right (fun _ => forall_congr' (fun c => forall_congr' (fun hc => by rw [clauses c hc])))
  · intro i hi
    have bound := world.trail.fits
    have cur : Queue.word l s.mem ST_TRAIL_LEN = SATEnqueue.trailCount l s.mem := by
      simp only [Queue.word,addr ST_TRAIL_LEN (by decide),SATEnqueue.trailCount,SATEnqueue.countSlot]
    rw [cur,UInt32.lt_iff_toNat_lt] at hi
    have top := l.state_at.toNat_lt
    rw [Backtrack.addAddr _ _ (by omega)]
    exact low _ (by omega)

end Oak.SATPropagation.WatchTraversal
