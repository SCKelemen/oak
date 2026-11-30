import Oak.SATWatchReplacement
import Oak.SATCompaction
import Oak.SATSignedStorage

/-! Satisfying completions of the active clause database during propagation. -/
namespace Oak.SATPropagation.ActiveDB

open Oak WatchSearch WatchSearch.Relocation WatchVisit WatchVisit.Semantics FirstWatchMiss

/-- The active database is the prefix published in the physical state, which
may be shorter than the allocated descriptor tables. -/
abbrev count (l : SatLayout) (m : Array UInt32) := (Queue.word l m ST_CLAUSES).toNat
abbrev start (l : SatLayout) (m : Array UInt32) (c : UInt32) :=
  (m.getD (l.starts_at.toNat + c.toNat) 0).toNat
abbrev width (l : SatLayout) (m : Array UInt32) (c : UInt32) :=
  (m.getD (l.lengths_at.toNat + c.toNat) 0).toNat

def Models (l : SatLayout) (m : Array UInt32) (a : RupCheck.Assignment) : Prop :=
  ∀ c : UInt32, c.toNat < count l m → RupCheck.SatisfiesClause a (clauseAt l m c)

def Completes (l : SatLayout) (m : Array UInt32) (a : RupCheck.Assignment) : Prop :=
  Extends l m a ∧ Models l m a

/-- In addition to watch relocation's bounds, the enqueue footprint must end
before both descriptors, assignments before the store, and cursors before state. -/
structure Layout (l : SatLayout) (m : Array UInt32) : Prop extends WatchReplacement.Layout l m where
  assignments : l.assign_at.toNat + l.vars.toNat ≤ l.store_at.toNat
  trailStarts : l.trail_at.toNat + l.vars.toNat ≤ l.starts_at.toNat
  trailLengths : l.trail_at.toNat + l.vars.toNat ≤ l.lengths_at.toNat
  state : l.remap_at.toNat + l.clause_cap.toNat ≤ l.state_at.toNat
  allocated : l.state_at.toNat < m.size
  blocksSigned : l.watch_block_at.toNat + 2*l.clause_cap.toNat ≤ l.literal_state_at.toNat
  signedRemap : l.literal_state_at.toNat + 2*l.vars.toNat ≤ l.remap_at.toNat

/-- The extracted production allocator supplies all static separation and
address bounds once its word budget and returned allocation size are met. -/
theorem allocated {vars clauses store record : UInt32} {fuel : Nat} {l : SatLayout} (m : Array UInt32)
    (ok : Oak.CNFEmission.sat_allocation_fits vars clauses store record fuel = some true)
    (made : sat_layout vars clauses store record fuel = some l) (size : l.total.toNat ≤ m.size) :
    Layout l m := by
  have signed := SignedLookup.allocated ok made
  have memSize := (Backtrack.allocated m ok made size).2
  unfold Backtrack.heapCountAt at memSize
  have fields :
      l.store_at.toNat+l.store_cap.toNat ≤ l.watch_head_at.toNat ∧
      l.watch_head_at.toNat+2*(l.vars.toNat+1) ≤ l.watch_next_at.toNat ∧
      l.watch_next_at.toNat+2*l.clause_cap.toNat ≤ l.watch_block_at.toNat ∧
      l.watch_block_at.toNat+2*l.clause_cap.toNat ≤ l.learnt_at.toNat ∧
      l.learnt_at.toNat ≤ l.remap_at.toNat ∧ l.remap_at.toNat+l.clause_cap.toNat ≤ l.state_at.toNat ∧
      l.starts_at.toNat+l.clause_cap.toNat ≤ l.store_at.toNat ∧
      l.lengths_at.toNat+l.clause_cap.toNat ≤ l.store_at.toNat ∧
      l.assign_at.toNat+l.vars.toNat ≤ l.store_at.toNat ∧ l.trail_at.toNat+l.vars.toNat ≤ l.starts_at.toNat ∧
      l.trail_at.toNat+l.vars.toNat ≤ l.lengths_at.toNat := by
    have budget := (Oak.SolverAllocation.sat_admitted vars clauses store record fuel).mp ok
    unfold Oak.SolverAllocation.satWords at budget
    simp only [sat_layout, Option.pure_def, Option.some.injEq] at made
    subst l
    simp (disch := omega) only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat,
      Nat.reducePow, Nat.mod_eq_of_lt]
    omega
  obtain ⟨store,heads,links,blocks,scratch,state,starts,lengths,assign,ts,tl⟩ := fields
  have word := l.state_at.toNat_lt
  exact ⟨⟨⟨store,heads,links,blocks,by omega⟩,starts,lengths,scratch,⟨by omega,by omega⟩⟩,
    assign,ts,tl,state,by omega,signed.blocksSigned,signed.signedRemap⟩

theorem Layout.of_size {l m out} (layout : Layout l m) (size : out.size = m.size) : Layout l out := by
  obtain ⟨⟨⟨s,h,n,b,allocated⟩,st,len,sc,cur⟩,a,ts,tl,state,room,blocksSigned,signedRemap⟩ := layout
  exact ⟨⟨⟨s,h,n,b,size ▸ allocated⟩,st,len,sc,⟨size ▸ cur.1,cur.2⟩⟩,a,ts,tl,state,size ▸ room,blocksSigned,signedRemap⟩

/-- Active descriptors fit in the tables and their literal spans are pairwise
disjoint. The spans may appear in any order and may have zero length. -/
structure RepresentedDB (l : SatLayout) (m : Array UInt32) : Prop where
  bounded : count l m ≤ l.clause_cap.toNat
  store : ∀ c, c.toNat < count l m → start l m c + width l m c ≤ l.store_cap.toNat
  disjoint : ∀ c d, c.toNat < count l m → d.toNat < count l m → c ≠ d →
    start l m c + width l m c ≤ start l m d ∨ start l m d + width l m d ≤ start l m c

/-- The ordered prefix used by the production compaction proof suffices for
the pairwise bounds above, including when rows contain zero literals. -/
theorem of_compaction_ready {l m} (r : Compaction.Ready l m (Queue.word l m ST_CLAUSES)) :
    RepresentedDB l m := by
  have apart {i j : Nat} (lt : i < j) (live : j < count l m) :
      Compaction.start l m i + Compaction.width l m i ≤ Compaction.start l m j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have row := r.sorted j live
      by_cases same : i = j
      · subst i; exact row
      · have previous := ih (by omega) (by omega)
        omega
  refine ⟨r.count,fun c hc => r.spans c.toNat hc,?_⟩
  intro c d hc hd ne
  have distinct : c.toNat ≠ d.toNat := fun h => ne (UInt32.toNat_inj.mp h)
  rcases Nat.lt_or_gt_of_ne distinct with cd | dc
  · exact Or.inl (apart cd hd)
  · exact Or.inr (apart dc hc)

/-- Sufficient to transport the bounded, disjoint decoding across a step. -/
structure Headers (l : SatLayout) (m out : Array UInt32) : Prop where
  count_eq : count l out = count l m
  starts : ∀ c, c.toNat < count l m → start l out c = start l m c
  widths : ∀ c, c.toNat < count l m → width l out c = width l m c

theorem Headers.transport {l m out} (h : Headers l m out) (db : RepresentedDB l m) :
    RepresentedDB l out := by
  refine ⟨by rw [h.count_eq]; exact db.bounded, ?_, ?_⟩
  · intro c hc
    rw [h.count_eq] at hc
    rw [h.starts _ hc, h.widths _ hc]; exact db.store _ hc
  · intro c d hc hd ne
    rw [h.count_eq] at hc hd
    rw [h.starts _ hc, h.widths _ hc, h.starts _ hd, h.widths _ hd]; exact db.disjoint _ _ hc hd ne

theorem decode_eq {l m out c} (h : Headers l m out) (live : c.toNat < count l m)
    (words : ∀ i, i < width l m c → out.getD (l.store_at.toNat + start l m c + i) 0 =
      m.getD (l.store_at.toNat + start l m c + i) 0) : clauseAt l out c = clauseAt l m c := by
  change (SATModel.rawClause out (l.store_at.toNat + start l out c) (width l out c)).map _ = _
  rw [h.starts _ live,h.widths _ live]
  apply congrArg (List.map SATModel.literal)
  unfold SATModel.rawClause
  exact List.map_congr_left (fun i hi => words i (List.mem_range.mp hi))

theorem models_iff {l m out} (h : Headers l m out) (a : RupCheck.Assignment)
    (each : ∀ c, c.toNat < count l m → (RupCheck.SatisfiesClause a (clauseAt l out c) ↔
      RupCheck.SatisfiesClause a (clauseAt l m c))) : Models l out a ↔ Models l m a := by
  unfold Models
  rw [h.count_eq]
  exact forall_congr' (fun c => forall_congr' (fun hc => each c hc))

/-- A returned production move and the ensuing cursor write leave every other
active clause byte-for-byte unchanged and preserve all satisfying completions. -/
theorem replacement_with_frame {l s circ ns node w fuel out left cursor}
    (atNode : Reached l s circ ns node w) (layout : Layout l s.mem) (db : RepresentedDB l s.mem)
    (live : w.clause.toNat < count l s.mem)
    (ran : sat_propagate.loop3 l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) node w.next false
      w.slot w.start w.width (w.width-2) w.cursor fuel = some (out,true,left,cursor)) :
    let after := out.setIfInBounds (l.remap_at + w.clause).toNat cursor
    (Headers l s.mem after ∧ (∀ c, c.toNat < count l s.mem → c ≠ w.clause → clauseAt l after c = clauseAt l s.mem c) ∧
      (∀ a, Models l after a ↔ Models l s.mem a) ∧ (∀ a, Completes l after a ↔ Completes l s.mem a)) ∧
      ∀ q, q < l.store_at.toNat ∨ l.state_at.toNat ≤ q → after.getD q 0 = s.mem.getD q 0 := by
  intro after
  obtain ⟨⟨slot,t,first,arena,_,_,_,_⟩,sameClause,_⟩ := WatchReplacement.replacement atNode layout.toLayout ran
  have member := List.mem_of_find?_eq_some first
  have bounds : 2 ≤ slot ∧ slot < w.width := by
    rcases atNode.policy with two | ⟨lo,hi⟩
    · simp [two,visits] at member
    · exact visits_inside _ _ _ lo hi _ _ member
  have ok := WatchReplacement.admitted atNode bounds.1 bounds.2
  have slotEq : w.slot = node &&& 1 := atNode.read ▸ rfl
  rw [slotEq] at arena
  have index := db.bounded
  have encoded := WatchReplacement.cursor_addr atNode layout.toLayout
  have store := layout.regions.store
  have heads := layout.regions.heads
  have links := layout.regions.links
  have blocks := layout.regions.blocks
  have scratch := layout.scratch
  have state := layout.state
  have framed (q : Nat) (ne : l.remap_at.toNat + w.clause.toNat ≠ q) : after.getD q 0 = out.getD q 0 := by
    simp only [after,encoded,Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne ne]
  have low (q : Nat) (hq : q < l.store_at.toNat) : after.getD q 0 = s.mem.getD q 0 := by
    rw [framed _ (by omega),arena]
    exact before_store _ _ _ _ _ _ _ _ _ layout.regions ok q hq
  have h : Headers l s.mem after := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [count, Queue.word, ST_CLAUSES, UInt32.add_zero]
      rw [framed _ (by omega),arena,after_blockers layout.regions ok (by omega)]
    · intro c hc
      exact congrArg UInt32.toNat (low _ (by have := layout.starts; omega))
    · intro c hc
      exact congrArg UInt32.toNat (low _ (by have := layout.lengths; omega))
  have other (c : UInt32) (hc : c.toNat < count l s.mem) (ne : c ≠ w.clause) : clauseAt l after c = clauseAt l s.mem c := by
    obtain ⟨hs,hw,_⟩ := watch_words atNode.physical atNode.read
    have dis := db.disjoint c w.clause hc live ne
    rw [show start l s.mem w.clause = w.start.toNat by simp [start,Array.getD_eq_getD_getElem?,hs],
      show width l s.mem w.clause = w.width.toNat by simp [width,Array.getD_eq_getD_getElem?,hw]] at dis
    have fit := db.store c hc
    have inside := ok.inside
    have suffix := ok.suffix
    have watched : (node &&& 1).toNat ≤ 1 := UInt32.le_iff_toNat_le.mp UInt32.and_le_right
    apply decode_eq h hc
    intro i hi
    let offset := start l s.mem c + i
    have word := store_words _ _ _ _ _ w.next _ _ _ layout.regions ok offset (by dsimp [offset]; omega)
    have outside : offset < w.start.toNat ∨ w.start.toNat + w.width.toNat ≤ offset := by
      dsimp [offset]; omega
    simp (disch := omega) only [if_neg] at word
    rw [framed _ (by omega),arena]
    simpa only [offset,Nat.add_assoc] using word
  have models (a) : Models l after a ↔ Models l s.mem a := by
    apply models_iff h
    intro c hc
    by_cases same : c = w.clause
    · subst c; exact sameClause a
    · rw [other c hc same]
  refine ⟨⟨h,other,models,fun a => and_congr ?_ (models a)⟩,?_⟩
  · unfold Extends
    apply forall_congr'; intro v
    apply forall_congr'; intro hv
    rw [show value l after v = value l s.mem v from low _ (by have := layout.assignments; omega)]
  · intro q away
    rcases away with below | above
    · exact low q below
    · rw [framed _ (by omega),arena,after_blockers layout.regions ok (by omega)]

/-- Clause decoding and the satisfying completions after the cursor write. -/
theorem replacement {l s circ ns node w fuel out left cursor}
    (atNode : Reached l s circ ns node w) (layout : Layout l s.mem) (db : RepresentedDB l s.mem)
    (live : w.clause.toNat < count l s.mem)
    (ran : sat_propagate.loop3 l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) node w.next false
      w.slot w.start w.width (w.width-2) w.cursor fuel = some (out,true,left,cursor)) :
    let after := out.setIfInBounds (l.remap_at + w.clause).toNat cursor
    Headers l s.mem after ∧ (∀ c, c.toNat < count l s.mem → c ≠ w.clause → clauseAt l after c = clauseAt l s.mem c) ∧
      (∀ a, Models l after a ↔ Models l s.mem a) ∧ (∀ a, Completes l after a ↔ Completes l s.mem a) :=
  (replacement_with_frame atNode layout db live ran).1

/-- A real enqueue's five writes do not overlap any active clause header or
literal. Descriptors and literals, including the reason, decode identically. -/
theorem enqueue_frame {l m out word reason fuel} (layout : Layout l m) (db : RepresentedDB l m)
    (room : SATEnqueue.Ready l m word) (ran : sat_enqueue l m word reason fuel = some ((),out)) :
    Headers l m out ∧ ∀ c, c.toNat < count l m → clauseAt l out c = clauseAt l m c := by
  have enq := SATEnqueue.of_run room ran
  obtain ⟨varOk,trailRoom,al,lr,rt,_,_,_⟩ := room
  have ts := layout.trailStarts
  have tl := layout.trailLengths
  have starts := layout.starts
  have lengths := layout.lengths
  have store := layout.regions.store
  have heads := layout.regions.heads
  have links := layout.regions.links
  have blocks := layout.regions.blocks
  have scratch := layout.scratch
  have state := layout.state
  have index := db.bounded
  have signedBefore := layout.blocksSigned
  have signedEnd := layout.signedRemap
  have frame (q : Nat) (below : l.trail_at.toNat+l.vars.toNat ≤ q) (above : q ≤ l.state_at.toNat)
      (outside : q < l.literal_state_at.toNat ∨ l.literal_state_at.toNat+2*l.vars.toNat ≤ q) :
      out.getD q 0 = m.getD q 0 := by
    have cache := SignedLookup.protectedCells varOk outside
    have words := enq.frame q (by dsimp [SATEnqueue.assignSlot]; omega) (by dsimp [SATEnqueue.levelSlot]; omega)
      (by dsimp [SATEnqueue.reasonSlot]; omega) (by dsimp [SATEnqueue.trailSlot]; omega)
      (by change q ≠ l.state_at.toNat+3; omega) cache.1 cache.2
    simp only [Array.getD_eq_getD_getElem?,words]
  have h : Headers l m out := by
    refine ⟨?_,?_,?_⟩
    · simp only [count,Queue.word,ST_CLAUSES,UInt32.add_zero,frame _ (by omega) (Nat.le_refl _) (Or.inr (by omega))]
    · intro c hc
      exact congrArg UInt32.toNat (frame _ (by omega) (by omega) (Or.inl (by omega)))
    · intro c hc
      exact congrArg UInt32.toNat (frame _ (by omega) (by omega) (Or.inl (by omega)))
  refine ⟨h, fun c hc => decode_eq h hc (fun i hi => frame _ (by omega) ?_ (Or.inl ?_))⟩
  all_goals have cap := db.store c hc; omega

/-- The actual nonmoving scan enqueues a live reason's only possible literal.
Its new assignment preserves every model of the active CNF that extends the
input assignments, and every such output model also completes the input. -/
theorem unit {l s circ ns n w fuel out} (atNode : Reached l s circ ns n w)
    (layout : Layout l s.mem) (db : RepresentedDB l s.mem) (live : w.clause.toNat < count l s.mem)
    (seen : NoMove l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) n w fuel)
    (free : w.value = 0) (room : SATEnqueue.Ready l s.mem w.other)
    (ran : sat_enqueue l s.mem w.other w.clause fuel = some ((),out)) :
    Headers l s.mem out ∧ (∀ a, Completes l out a ↔ Completes l s.mem a) ∧
      Queue.watchList l circ s (fuel+1+ns.length) =
        sat_propagate.loop2 l out SAT_NONE (s.visits+ns.length.toUInt32+1) (s.hits+ns.length.toUInt32)
          circ (Queue.literal l s ^^^ 1) n w.next fuel := by
  obtain ⟨h,clauses⟩ := enqueue_frame layout db room ran
  obtain ⟨closed,enough⟩ := scan_exhausted atNode.policy seen
  have fresh := (FirstWatchMiss.unit atNode seen free room).1
  refine ⟨h,?_,?_⟩
  · intro a
    have models := models_iff h a (fun c hc => by rw [clauses c hc])
    have extends_ := enqueue_extends fresh room (SATEnqueue.of_run room ran) a
    unfold Completes
    rw [models,extends_]
    constructor
    · exact fun ⟨⟨ext,_⟩,all⟩ => ⟨ext,all⟩
    · rintro ⟨ext,all⟩
      have forces := clause_iff_other atNode.physical atNode.read atNode.clause closed (opposite_false atNode.onTrail) ext
      exact ⟨⟨ext,forces.mp (all w.clause live)⟩,all⟩
  · obtain ⟨running,walked⟩ := arrive atNode (fuel+1)
    exact walked.trans (WatchVisit.unit_of_run _ _ _ _ _ _ _ _ _ running _ atNode.read closed enough free ran)

/-- An observed mutating watch visit. Its premises concern only physical
admission and the results of the extracted code. The represented database
is required at the start of a sequence and transported through all its steps. -/
inductive Step (l : SatLayout) : Array UInt32 → Array UInt32 → Prop where
  | replacement {s circ ns n w fuel out left cursor} (atNode : Reached l s circ ns n w)
      (live : w.clause.toNat < count l s.mem)
      (ran : sat_propagate.loop3 l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) n w.next false
        w.slot w.start w.width (w.width-2) w.cursor fuel = some (out,true,left,cursor)) :
      Step l s.mem (out.setIfInBounds (l.remap_at + w.clause).toNat cursor)
  | unit {s circ ns n w fuel out} (atNode : Reached l s circ ns n w)
      (live : w.clause.toNat < count l s.mem)
      (seen : NoMove l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) n w fuel)
      (free : w.value = 0) (room : SATEnqueue.Ready l s.mem w.other)
      (ran : sat_enqueue l s.mem w.other w.clause fuel = some ((),out)) : Step l s.mem out

theorem Step.preserves {l m out} (step : Step l m out) (layout : Layout l m) (db : RepresentedDB l m) :
    Layout l out ∧ RepresentedDB l out ∧ ∀ a, Completes l out a ↔ Completes l m a := by
  cases step with
  | replacement node live ran =>
    obtain ⟨h,_,_,eqs⟩ := ActiveDB.replacement node layout db live ran
    obtain ⟨_,_,_,arena,_,_⟩ := moved_result ran
    refine ⟨layout.of_size ?_,h.transport db,eqs⟩
    rw [Array.size_setIfInBounds,arena]; unfold relocate; split <;> simp
  | unit node live seen free room ran =>
    obtain ⟨h,eqs,_⟩ := ActiveDB.unit node layout db live seen free room ran
    exact ⟨layout.of_size (SATEnqueue.of_run room ran).size,h.transport db,eqs⟩

inductive Steps (l : SatLayout) (initial : Array UInt32) : Array UInt32 → Prop where
  | nil : Steps l initial initial
  | snoc {m out} : Steps l initial m → Step l m out → Steps l initial out

/-- Arbitrarily many interleaved replacements and unit enqueues preserve
exactly the original satisfying completions. Reachability of each watched
node still has to be established by the execution supplying the steps. -/
theorem Steps.preserves {l m out} (steps : Steps l m out) (layout : Layout l m) (db : RepresentedDB l m) :
    Layout l out ∧ RepresentedDB l out ∧ ∀ a, Completes l out a ↔ Completes l m a := by
  induction steps with
  | nil => exact ⟨layout,db,fun _ => Iff.rfl⟩
  | snoc _ step ih =>
    obtain ⟨layoutOut,dbOut,eqs⟩ := step.preserves ih.1 ih.2.1
    exact ⟨layoutOut,dbOut,fun a => (eqs a).trans (ih.2.2 a)⟩

end Oak.SATPropagation.ActiveDB
