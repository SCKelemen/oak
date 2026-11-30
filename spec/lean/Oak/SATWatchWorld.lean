import Oak.SATWatchHandoff
import Oak.SATWatchForestPropagation

/-! The live arena invariant used at successive visits of the watch loop. -/
namespace Oak.SATPropagation.WatchReachability

open Oak SATEnqueue WatchSearch WatchSearch.Relocation WatchVisit WatchVisit.Semantics FirstWatchMiss

structure World (l : SatLayout) (m : Array UInt32) : Prop where
  layout : ActiveDB.Layout l m
  storage : PropagationTrail.Storage l m.size
  trail : PropagationTrail.Coherent l m
  installed : Installed l m
  signed : SignedLookup.Coherent l m

/-- Select either watched slot of any live clause. Following its literal's
physical head and links reaches its encoded node exactly once. The entire
chain consists precisely of the live slots watching the same literal. -/
theorem World.reachable {l m} (h : World l m) {c k : UInt32}
    (live : c.toNat < ActiveDB.count l m) (wide : 2 ≤ ActiveDB.width l m c) (slot : k ≤ 1) :
    let f := word l m c k.toNat
    ∃ xs, Represents l m f xs ∧ xs.Nodup ∧ 2*c+k ∈ xs ∧
      ∀ q, q ∈ xs ↔ WatchCache.Watched l m q ∧ WatchInstallLists.watched l m q = f := by
  let n := 2*c+k
  obtain ⟨_,owner,side,_,_⟩ := WatchInstallLists.encoded h.layout h.installed.db live slot
  have watched : WatchCache.Watched l m n := by
    unfold WatchCache.Watched n; rw [owner]; exact ⟨live,wide⟩
  have literal : WatchInstallLists.watched l m n = word l m c k.toNat := by
    dsimp only [n]
    rw [WatchInstallLists.watched_at,owner,side]
  obtain ⟨lists,forest⟩ := h.installed.forest
  have valid := forest.bounded n watched
  rw [literal] at valid
  exact ⟨_,forest.physical _ valid,forest.nodup _ valid,
    (forest.membership _ valid n).2 ⟨watched,literal⟩,forest.membership _ valid⟩

private theorem watched_iff {l m out} (hdr : ActiveDB.Headers l m out) (n : UInt32) :
    WatchCache.Watched l m n ↔ WatchCache.Watched l out n := by
  unfold WatchCache.Watched
  rw [hdr.count_eq]
  exact and_congr_right (fun live => by rw [hdr.widths _ live])

/-- The physical enqueue writes are disjoint from every clause, watch, and
cursor. Within the assignments, exactly the new variable can change. -/
theorem World.enqueue {l m out x c fuel} (world : World l m) (room : Ready l m x)
    (free : value l m (varIndex x) = 0) (live : c ≠ SAT_NONE → c.toNat < ActiveDB.count l m)
    (ran : sat_enqueue l m x c fuel = some ((),out)) : World l out := by
  let lay := world.layout
  let old := world.installed
  have enq := of_run room ran
  have hdr := (ActiveDB.enqueue_frame lay old.db room ran).1
  have signedBefore := lay.blocksSigned
  have signedEnd := lay.signedRemap
  have high (q : Nat) (below : l.trail_at.toNat+l.vars.toNat ≤ q) (above : q ≤ l.state_at.toNat)
      (outside : q < l.literal_state_at.toNat ∨ l.literal_state_at.toNat+2*l.vars.toNat ≤ q) :
      out.getD q 0 = m.getD q 0 := by
    obtain ⟨vw,cap,al,lr,rt,ts,_,_⟩ := room
    have cache := SignedLookup.protectedCells vw outside
    have eq := enq.frame q (by unfold assignSlot; omega) (by unfold levelSlot; omega)
      (by unfold reasonSlot; omega) (by unfold trailSlot; omega) (by change q ≠ l.state_at.toNat+3; omega) cache.1 cache.2
    simp only [Array.getD_eq_getD_getElem?,eq]
  have ts := lay.trailStarts; have starts := lay.starts
  have st := lay.regions.store; have h := lay.regions.heads; have n := lay.regions.links
  have b := lay.regions.blocks; have sc := lay.scratch; have state := lay.state
  have each (c : UInt32) (hc : c.toNat < ActiveDB.count l out) (j : Nat) (hj : j < ActiveDB.width l out c) :
      varIndex (word l out c j) < l.vars.toNat ∧ (value l out (varIndex (word l out c j))).toNat ≤ 2 := by
    rw [hdr.count_eq] at hc
    rw [hdr.widths _ hc] at hj
    have fit := old.db.store c hc
    have same : word l out c j = word l m c j := by
      unfold word
      rw [hdr.starts _ hc]
      exact high _ (by omega) (by omega) (Or.inl (by omega))
    rw [same]
    have valid := old.bounded c hc j hj
    refine ⟨valid,?_⟩
    by_cases sameVar : varIndex (word l m c j) = varIndex x
    · rw [sameVar]
      change (out.getD (assignSlot l x) 0).toNat ≤ 2
      rw [enq.assignment]
      unfold assignedValue; split <;> decide
    · rw [assignment_unchanged room enq _ valid sameVar]; exact old.codes c hc j hj
  refine ⟨lay.of_size enq.size,enq.size.symm ▸ world.storage,world.trail.enqueue room free enq hdr.count_eq live,
    ⟨⟨hdr.transport old.db,fun c hc j hj => (each c hc j hj).1,fun c hc j hj => (each c hc j hj).2⟩,?_,
    (WatchCache.enqueue_exact_iff lay old.db room ran).mpr old.cache,?_⟩,SignedLookup.enqueue world.signed room ran⟩
  · obtain ⟨lists,forest⟩ := old.forest
    exact ⟨lists,(WatchForestPropagation.enqueue forest lay old.db room ran).congr (watched_iff hdr) (fun _ _ => rfl)⟩
  · intro c hc wide
    rw [hdr.count_eq] at hc
    rw [hdr.widths _ hc] at wide ⊢
    have cap := old.db.bounded
    change 2 ≤ out.getD _ 0 ∧ (out.getD _ 0).toNat < _
    rw [high (l.remap_at.toNat+c.toNat) (by omega) (by omega) (Or.inr (by omega))]
    exact old.cursors c hc wide

/-- The selected replacement and the old falsified watch are both literals of
the old clause. Swapping them preserves variable bounds and assignment codes
even when the two values also occur in other rows. -/
theorem World.move {l s circ ns n w fuel out left cursor} (world : World l s.mem)
    (atNode : Reached l s circ ns n w) (live : w.clause.toNat < ActiveDB.count l s.mem)
    (ran : sat_propagate.loop3 l s.mem (Queue.literal l s ^^^ 1) (ns.getLastD SAT_NONE) n w.next false
      w.slot w.start w.width (w.width-2) w.cursor fuel = some (out,true,left,cursor)) :
    World l (out.setIfInBounds (l.remap_at+w.clause).toNat cursor) := by
  let after := out.setIfInBounds (l.remap_at+w.clause).toNat cursor
  let lay := world.layout
  let old := world.installed
  have step := ActiveDB.Step.replacement atNode live ran
  obtain ⟨coherent,sz⟩ := world.trail.steps lay world.storage old.db (.snoc .nil step)
  obtain ⟨facts,frame⟩ := ActiveDB.replacement_with_frame atNode lay old.db live ran
  have hdr := facts.1
  obtain ⟨⟨j,t,selected,arena,_,finish,_,written⟩,_,_⟩ := WatchReplacement.replacement atNode lay.toLayout ran
  have bounds : 2 ≤ j ∧ j < w.width := by
    have member := List.mem_of_find?_eq_some selected
    rcases atNode.policy with two | ⟨lo,hi⟩
    · simp [two,visits] at member
    · exact visits_inside _ _ _ lo hi _ _ member
  have ok := WatchReplacement.admitted atNode bounds.1 bounds.2
  have side : w.slot = n &&& 1 := atNode.read ▸ rfl
  rw [side] at arena
  have st := lay.regions.store; have heads := lay.regions.heads; have links := lay.regions.links
  have blocks := lay.regions.blocks; have sc := lay.scratch; have state := lay.state; have assign := lay.assignments
  have encoded := WatchReplacement.cursor_addr atNode lay.toLayout
  have beforeCursor (q : Nat) (ne : l.remap_at.toNat+w.clause.toNat ≠ q) : after.getD q 0 = out.getD q 0 := by
    simp only [after,encoded,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds_ne ne]
  let good := fun (x : UInt32) => varIndex x < l.vars.toNat ∧ (value l s.mem (varIndex x)).toNat ≤ 2
  have oldF : good (Queue.literal l s ^^^ 1) := by
    rw [← atNode.clause.trigger]
    have lo := UInt32.le_iff_toNat_le.mp bounds.1
    change 2 ≤ j.toNat at lo
    have inside := UInt32.lt_iff_toNat_lt.mp bounds.2
    have bit : (n &&& 1).toNat ≤ 1 := UInt32.le_iff_toNat_le.mp UInt32.and_le_right
    exact atNode.clause.active w.slot (UInt32.lt_iff_toNat_lt.mpr (by rw [side]; omega))
  have each (c : UInt32) (hc : c.toNat < ActiveDB.count l after) (i : Nat) (hi : i < ActiveDB.width l after c) :
      varIndex (word l after c i) < l.vars.toNat ∧ (value l after (varIndex (word l after c i))).toNat ≤ 2 := by
    rw [hdr.count_eq] at hc
    rw [hdr.widths c hc] at hi
    let pos := ActiveDB.start l s.mem c+i
    have span := old.db.store c hc
    have inside : pos < l.store_cap.toNat := by dsimp [pos]; omega
    have rwWord := store_words _ _ _ _ _ w.next _ _ _ lay.regions ok pos inside
    have wordOk : good (word l after c i) := by
      unfold word
      rw [hdr.starts c hc,Nat.add_assoc,beforeCursor _ (by omega),arena]
      change good ((relocate _ _ _ _ _ _ _ _ _).getD (l.store_at.toNat+pos) 0)
      rw [rwWord]
      split
      · exact atNode.clause.active j bounds.2
      · split
        · exact oldF
        · simpa only [pos,← Nat.add_assoc] using And.intro (old.bounded c hc i hi) (old.codes c hc i hi)
    have valid := wordOk.1
    have unchanged := frame (l.assign_at.toNat+varIndex (word l after c i)) (.inl (by omega))
    exact ⟨valid,by unfold value; rw [unchanged]; exact wordOk.2⟩
  refine ⟨lay.of_size sz,sz.symm ▸ world.storage,coherent,⟨⟨hdr.transport old.db,
    fun c hc i hi => (each c hc i hi).1,fun c hc i hi => (each c hc i hi).2⟩,?_,
    WatchCache.replacement_preserves atNode lay old.db live old.cache ran,?_⟩,?_⟩
  · obtain ⟨lists,forest⟩ := old.forest
    obtain ⟨_,_,_,_,_,_,_,moved,_⟩ := WatchForestPropagation.replacement forest atNode lay old.db ran
    exact ⟨_,moved.congr (watched_iff hdr) (fun _ _ => rfl)⟩
  · intro c hc wide
    rw [hdr.count_eq] at hc
    rw [hdr.widths _ hc] at wide ⊢
    by_cases eq : c = w.clause
    · subst c
      obtain ⟨_,hw,_⟩ := watch_words atNode.physical atNode.read
      have width : ActiveDB.width l s.mem w.clause = w.width.toNat := by
        simp only [ActiveDB.width,Array.getD_eq_getD_getElem?,hw,Option.getD_some]
      have next := next_inside w.width j bounds.1 bounds.2
      have wrote : after.getD (l.remap_at.toNat+w.clause.toNat) 0 = cursor := by
        change after[l.remap_at.toNat+w.clause.toNat]? = some cursor at written
        simp only [Array.getD_eq_getD_getElem?,written,Option.getD_some]
      change 2 ≤ after.getD _ 0 ∧ (after.getD _ 0).toNat < _
      rw [wrote,finish,width]
      exact ⟨next.1,UInt32.lt_iff_toNat_lt.mp next.2⟩
    · have diff : w.clause.toNat ≠ c.toNat := fun h => eq (UInt32.toNat_inj.mp h).symm
      have stable : after.getD (l.remap_at.toNat+c.toNat) 0 = s.mem.getD (l.remap_at.toNat+c.toNat) 0 := by
        rw [beforeCursor _ (by omega),arena,after_blockers lay.regions ok (by omega)]
      change 2 ≤ after.getD _ 0 ∧ (after.getD _ 0).toNat < _
      rw [stable]; exact old.cursors c hc wide

  · intro lit valid
    have low := lay.blocksSigned; have high := lay.signedRemap; have last := lay.state
    have cap := old.db.bounded
    have total := l.state_at.toNat_lt
    have addr := SignedLookup.address valid (by omega)
    have signedWord : after.getD (signedSlot l lit) 0 = s.mem.getD (signedSlot l lit) 0 := by
      have inside : lit.toNat < 2*l.vars.toNat := by unfold varIndex at valid; omega
      rw [beforeCursor _ (by unfold signedSlot; omega),arena,after_block_table lay.regions ok (by unfold signedSlot;omega)]
    have varWord := frame (l.assign_at.toNat+varIndex lit) (.inl (by omega))
    change after.getD (l.literal_state_at+lit).toNat 0 = SignedLookup.encode (after.getD (l.assign_at.toNat+varIndex lit) 0) lit
    rw [addr,signedWord,varWord]
    simpa only [SignedLookup.read,addr] using world.signed lit valid

theorem World.step {l m out} (world : World l m) (step : ActiveDB.Step l m out) : World l out := by
  cases step with
  | replacement node live ran => exact world.move node live ran
  | unit node live seen free room ran =>
    obtain ⟨closed,_⟩ := scan_exhausted node.policy seen
    have actual := (other_value node.physical node.read node.clause closed).1
    exact world.enqueue room (actual.symm.trans free) (fun _ => live) ran

end Oak.SATPropagation.WatchReachability
